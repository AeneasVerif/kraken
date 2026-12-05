/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.LimbKernel
public import LeanQbe.T.FastInterp.LimbKernelBodyLemmas
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas

public import LeanQbe.T.FastInterp.LimbKernelLoopLemmas
import LeanQbe.T.OpsLemmas

/-!
# End-to-End Equivalence Proofs for Limb Kernels (`LeanQbe.T.FastInterp.LimbKernelLemmas`)

Re-exports bounds/refinement lemmas from `LimbKernelBodyLemmas` and proves:
- `scanArmUntilJmp_exec`, `scanArmToMerge_exec`, `evalLoopBody_exec`: symbolic diamond &
  loop-body soundness relative to `AVM.run`.
- `checkLimbKernelAt_sound` & `limbKernel_n_iter_equiv`: exact `n`-iteration equivalence between
  the bytecode loop (`AVM.run`) and `execLimbKernelAVM` (matching traps, memory, `retCount`,
  `stk`, `pc := fn.entry + exitOff`, and `FrameAgree` on live exit slots).
- `limbKernel_concrete_equiv`: concrete `execLimbKernelFrame` / `ByteArray` refinement theorem.

All theorems are `<= std3` (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved axioms.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native
set_option autoImplicit false

/-! ## 4. Conditional Diamond Merge & Loop Body Execution Soundness -/
/-! ## 5. Header Execution, Validator Unpacking & `n`-Iteration Equivalence -/

private theorem matchHeader?_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns hdr : Nat} {hinfo : HeaderInfo} {s : AVM.State}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hm : matchHeader? fn.entry.toNat slice hdr = some hinfo)
    (hns : s.frame.length = ns) (hsIdx : hinfo.sIdx.toNat < ns) (hsLim : hinfo.sLim.toNat < ns)
    (hcmp : ∀ hc, hinfo.hCmp? = some hc → hc.toNat < ns)
    (hpc : s.pc = fn.entry.toNat + hdr) :
    hdr < slice.size ∧ hinfo.bodyOff < slice.size ∧ hinfo.exitOff < slice.size ∧
      hinfo.sIdx ≠ hinfo.sLim ∧
      ∃ k sHdr, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r sHdr) ∧
        sHdr.pc = fn.entry.toNat +
          (if AVM.frameGet s.frame hinfo.sIdx < AVM.frameGet s.frame hinfo.sLim
           then hinfo.bodyOff else hinfo.exitOff) ∧
        sHdr.mem = s.mem ∧ sHdr.stk = s.stk ∧ sHdr.retCount = s.retCount ∧
        sHdr.frame.length = ns ∧
        (∀ v, v < ns → hinfo.hCmp?.map (·.toNat) ≠ some v →
          sHdr.frame.getD v 0 = s.frame.getD v 0) := by
  unfold matchHeader? at hm
  split at hm
  · rename_i sI sL bPc hget
    split at hm
    · rename_i hle
      dsimp only at hm
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
        simp only [Option.some.injEq] at hm; subst hm
        have hhdr : hdr < slice.size := getElem?_some_lt hget
        refine ⟨hhdr, hc.1.1.2, hc.1.2, hc.1.1.1, 1,
          { s with pc := fn.entry.toNat +
            (if AVM.frameGet s.frame sI < AVM.frameGet s.frame sL
             then bPc.toNat - fn.entry.toNat else hdr + 1) },
          by omega, ?_, rfl, rfl, rfl, rfl, hns, fun _ _ _ => rfl⟩
        intro r
        have hstep : AVM.step P s = .next { s with pc := fn.entry.toNat +
            (if AVM.frameGet s.frame sI < AVM.frameGet s.frame sL
             then bPc.toNat - fn.entry.toNat else hdr + 1) } := by
          unfold AVM.step; rw [hpc, hcode hdr hhdr, hget]; dsimp only [Instr.sem, AVM.dstep]
          by_cases hlt : AVM.frameGet s.frame sI < AVM.frameGet s.frame sL
          · simp [hlt, Nat.add_sub_of_le hle]
          · simp [hlt, hpc, Nat.add_assoc]
        rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep]
      · cases hm
    · cases hm
  · rename_i sI sL ePc hget
    split at hm
    · rename_i hle
      dsimp only at hm
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
        simp only [Option.some.injEq] at hm; subst hm
        have hhdr : hdr < slice.size := getElem?_some_lt hget
        refine ⟨hhdr, hc.1.1.2, hc.1.2, hc.1.1.1, 1,
          { s with pc := fn.entry.toNat +
            (if AVM.frameGet s.frame sI < AVM.frameGet s.frame sL
             then hdr + 1 else ePc.toNat - fn.entry.toNat) },
          by omega, ?_, rfl, rfl, rfl, rfl, hns, fun _ _ _ => rfl⟩
        intro r
        have hstep : AVM.step P s = .next { s with pc := fn.entry.toNat +
            (if AVM.frameGet s.frame sI < AVM.frameGet s.frame sL
             then hdr + 1 else ePc.toNat - fn.entry.toNat) } := by
          unfold AVM.step; rw [hpc, hcode hdr hhdr, hget]; dsimp only [Instr.sem, AVM.dstep]
          by_cases hlt : AVM.frameGet s.frame sI < AVM.frameGet s.frame sL
          · have hge : ¬ (AVM.frameGet s.frame sI ≥ AVM.frameGet s.frame sL) :=
              UInt64.not_le.mpr hlt
            simp [hlt, hge, hpc, Nat.add_assoc]
          · have hge : AVM.frameGet s.frame sI ≥ AVM.frameGet s.frame sL := UInt64.not_lt.mp hlt
            simp [hlt, hge, Nat.add_sub_of_le hle]
        rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep]
      · cases hm
    · cases hm
  · rename_i hCmp sI sL hget1
    split at hm
    · rename_i cSlot bPc hget2
      split at hm
      · rename_i hpre
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hpre
        dsimp only at hm
        split at hm
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
          simp only [Option.some.injEq] at hm; subst hm
          have hhdr1 : hdr + 1 < slice.size := getElem?_some_lt hget2
          have hhdr : hdr < slice.size := by omega
          dsimp only at hsIdx hsLim hcmp
          have hcmpLt : hCmp.toNat < s.frame.length := by rw [hns]; exact hcmp hCmp rfl
          let cval : UInt64 :=
            if AVM.frameGet s.frame sI < AVM.frameGet s.frame sL then 1 else 0
          let s1 : AVM.State :=
            { s with pc := fn.entry.toNat + (hdr + 1), frame := AVM.frameSet s.frame hCmp cval }
          let s2 : AVM.State :=
            { s1 with pc := fn.entry.toNat +
              (if AVM.frameGet s.frame sI < AVM.frameGet s.frame sL
               then bPc.toNat - fn.entry.toNat else hdr + 2) }
          have hstep1 : AVM.step P s = .next s1 := by
            unfold AVM.step; rw [hpc, hcode hdr hhdr, hget1]
            dsimp only [Instr.sem, AVM.dstep]; unfold evalCmp evalCmpBool
            simp [cval, s1, hpc, Nat.add_assoc]
          have hstep2 : AVM.step P s1 = .next s2 := by
            unfold AVM.step; dsimp only [s1]
            rw [hcode (hdr + 1) hhdr1, hget2]
            dsimp only [Instr.sem, AVM.dstep]
            rw [hpre.1.1.1, frameGet_frameSet_same _ _ _ hcmpLt]
            have h1ne : ((1 : UInt64) != 0) = true := rfl
            have h0ne : ((0 : UInt64) != 0) = false := rfl
            by_cases hlt : AVM.frameGet s.frame sI < AVM.frameGet s.frame sL
            · simp only [cval, hlt, ↓reduceIte, h1ne, s2, Nat.add_sub_of_le hpre.2]
              dsimp only [s1, cval]; simp only [hlt, ↓reduceIte]
            · simp only [cval, hlt, ↓reduceIte, h0ne, Bool.false_eq_true, s2]
              dsimp only [s1, cval]; simp only [hlt, ↓reduceIte]
              rw [show fn.entry.toNat + (hdr + 1) + 1 = fn.entry.toNat + (hdr + 2) by omega]
          refine ⟨hhdr, hc.1.1.2, hc.1.2, hc.1.1.1, 2, s2, by omega, ?_, rfl, rfl, rfl, rfl,
            by simp [s2, s1, AVM.frameSet, hns], ?_⟩
          · intro r
            rw [show 2 + r = 1 + (1 + r) by omega, Nat.add_comm 1 (1 + r)]
            dsimp only [AVM.run]; rw [hstep1, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep2]
          · intro v hv hne
            have hneV : hCmp.toNat ≠ v := fun heq => hne (by simp [heq])
            simp only [s2, s1, AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set,
              hneV, ↓reduceIte]
        · cases hm
      · cases hm
    · cases hm
  · cases hm

private structure ValidKernel (ns : Nat) (liveIn : Array (Array Bool))
    (hdr : Nat) (hinfo : HeaderInfo) (stF : SymState) (desc : LimbKernelDesc) : Prop where
  nsPos : 0 < ns
  nsBound : ns ≤ 65536
  arithDoneEq : stF.arithDone = true
  storedEq : stF.stored = true
  opEq : stF.arithOp = some desc.op
  srcAEq : stF.srcA? = some desc.srcA
  srcBEq : stF.srcB? = some desc.srcB
  sOutEq : stF.sOut? = some desc.sOut
  sCarryEq : stF.sCarry? = some desc.sCarry
  sIdxEq : hinfo.sIdx = desc.sIdx
  sLimEq : hinfo.sLim = desc.sLim
  hdrEq : desc.headerOff = hdr
  bodyEq : desc.bodyOff = hinfo.bodyOff
  exitEq : desc.exitOff = hinfo.exitOff
  rotEq : desc.isRotated = false
  sIdxNeCarry : desc.sIdx ≠ desc.sCarry
  sOutLt : desc.sOut.toNat < ns
  sCarryLt : desc.sCarry.toNat < ns
  sIdxLt : desc.sIdx.toNat < ns
  sLimLt : desc.sLim.toNat < ns
  hCmpOk : ∀ hc, hinfo.hCmp? = some hc →
    hc ≠ desc.sIdx ∧ hc ≠ desc.sCarry ∧ hc ≠ desc.sLim ∧ hc.toNat < ns
  hdrLiveSz : (liveIn.getD hdr #[]).size = ns
  exitLiveSz : (liveIn.getD desc.exitOff #[]).size = ns
  writtenSz : stF.written.size = ns
  limUnwritten : stF.written.getD desc.sLim.toNat false = false
  outUnwritten : stF.written.getD desc.sOut.toNat false = false
  srcAInv : limbSrcInvariant desc.srcA stF.written ns = true
  srcBInv : limbSrcInvariant desc.srcB stF.written ns = true
  nextIdxSlot : stF.slots.getD desc.sIdx.toNat .unk = .nextIdx desc.sIdx
  carryHiSlot : stF.slots.getD desc.sCarry.toNat .unk = .carryHi
  loadsOk : loadsMatchSources stF.loadsDone desc.srcA desc.srcB = true
  writtenLiveOk : ∀ v, v < ns →
    stF.written.getD v false = false ∨ v = desc.sIdx.toNat ∨ v = desc.sCarry.toNat ∨
      ((liveIn.getD hdr #[]).getD v false = false ∧
       (liveIn.getD desc.exitOff #[]).getD v false = false)

private theorem if_some_eq_some {α : Type _} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; cases h

private theorem validateLimbResult_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr : Nat} {hinfo : HeaderInfo} {stF : SymState} {desc : LimbKernelDesc}
    (hv : validateLimbResult fn liveIn hdr hinfo stF = some desc) :
    ValidKernel fn.numSlots.toNat liveIn hdr hinfo stF desc := by
  unfold validateLimbResult at hv
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      !stF.arithDone || !stF.stored) = true
  · simp [hpre] at hv
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        !stF.arithDone || !stF.stored) = false := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hv
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', not_or] at hpre
    have hAr : stF.arithDone = true := by cases h : stF.arithDone <;> simp_all
    have hSt : stF.stored = true := by cases h : stF.stored <;> simp_all
    cases hop : stF.arithOp with
    | none => simp [hop] at hv
    | some op =>
      cases hA : stF.srcA? with
      | none => simp [hop, hA] at hv
      | some srcA =>
        cases hB : stF.srcB? with
        | none => simp [hop, hA, hB] at hv
        | some srcB =>
          cases hO : stF.sOut? with
          | none => simp [hop, hA, hB, hO] at hv
          | some sOut =>
            cases hC : stF.sCarry? with
            | none => simp [hop, hA, hB, hO, hC] at hv
            | some sCarry =>
              simp only [hop, hA, hB, hO, hC] at hv
              obtain ⟨hc, hvEq⟩ := if_some_eq_some hv
              subst hvEq
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq,
                Bool.not_eq_true'] at hc
              rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIC, hOLt⟩, hCLt⟩, hILt⟩, hLLt⟩, hCmpB⟩,
                hHL⟩, hEL⟩, hWr⟩, hLimW⟩, hOutW⟩, hAInv⟩, hBInv⟩, hNx⟩, hCH⟩, hLd⟩, hAll⟩
              have hCmpOk' : ∀ hc, hinfo.hCmp? = some hc →
                  hc ≠ hinfo.sIdx ∧ hc ≠ sCarry ∧ hc ≠ hinfo.sLim ∧
                    hc.toNat < fn.numSlots.toNat := by
                intro hc heq; simp only [heq, Bool.and_eq_true, bne_iff_ne,
                  decide_eq_true_eq] at hCmpB
                exact ⟨hCmpB.1.1.1, hCmpB.1.1.2, hCmpB.1.2, hCmpB.2⟩
              have hAll' : ∀ v, v < fn.numSlots.toNat →
                  stF.written.getD v false = false ∨ v = hinfo.sIdx.toNat ∨
                  v = sCarry.toNat ∨ ((liveIn.getD hdr #[]).getD v false = false ∧
                    (liveIn.getD hinfo.exitOff #[]).getD v false = false) := by
                intro v hvL
                have hP := (allBelow_iff fn.numSlots.toNat _).mp hAll v hvL
                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
                  Bool.and_eq_true] at hP
                rcases hP with ((h1 | h2) | h3) | ⟨h4, h5⟩
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (Or.inl h3))
                · exact Or.inr (Or.inr (Or.inr ⟨h4, h5⟩))
              exact ⟨Nat.pos_of_ne_zero hpre.1.1.1, Nat.le_of_not_lt hpre.1.1.2,
                hAr, hSt, hop, hA, hB, hO, hC, rfl, rfl, rfl, rfl, rfl, rfl, hIC, hOLt, hCLt,
                hILt, hLLt, hCmpOk', hHL, hEL, hWr, hLimW, hOutW, hAInv, hBInv,
                symVal_eq_of_beq hNx, symVal_eq_of_beq hCH, hLd, hAll'⟩

private theorem unwritten_frame_eq {ns : Nat} {sIdx : Slot} {f0 : List UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {v : Nat}
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hns : ns ≤ 65536) (hv : v < ns)
    (hwr : st.written.getD v false = false) :
    s.frame.getD v 0 = f0.getD v 0 := by
  have hinit := hrel.static.unwrittenInit v hv hwr
  have hsm := hrel.slotMatch v hv
  rw [hinit] at hsm
  obtain ⟨val, hev, hfg⟩ := hsm
  simp only [evalSymVal, Option.some.injEq] at hev
  rw [← hev] at hfg
  have hcast : (UInt16.ofNat v).toNat = v := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  simpa [AVM.frameGet, hcast] using hfg

private theorem readLimbMem64_congr_srcInv {ns : Nat} {sIdx : Slot} {f0 : List UInt64}
    {m0 : Mem 64} {st : SymState} {s : AVM.State} {src : LimbSrc}
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hns : ns ≤ 65536)
    (hinv : limbSrcInvariant src st.written ns = true) :
    ∀ m i, readLimbMem64 m src s.frame i = readLimbMem64 m src f0 i := by
  intro m i
  cases src with
  | zero => rfl
  | uncond ptr =>
    simp only [limbSrcInvariant, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
    have hp := unwritten_frame_eq hrel hns hinv.1 hinv.2
    simp only [readLimbMem64]; rw [show AVM.frameGet s.frame ptr = AVM.frameGet f0 ptr from hp]
  | cond ptr len =>
    simp only [limbSrcInvariant, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
    have hp := unwritten_frame_eq hrel hns hinv.1.1.1 hinv.1.2
    have hl := unwritten_frame_eq hrel hns hinv.1.1.2 hinv.2
    simp only [readLimbMem64]
    rw [show AVM.frameGet s.frame ptr = AVM.frameGet f0 ptr from hp,
      show AVM.frameGet s.frame len = AVM.frameGet f0 len from hl]

private theorem stepCarryMem64_frame_congr {op : CarryOp} {srcA srcB : LimbSrc} {sOut : Slot}
    {f1 f2 : List UInt64}
    (ho : AVM.frameGet f1 sOut = AVM.frameGet f2 sOut)
    (hA : ∀ m i, readLimbMem64 m srcA f1 i = readLimbMem64 m srcA f2 i)
    (hB : ∀ m i, readLimbMem64 m srcB f1 i = readLimbMem64 m srcB f2 i) :
    ∀ i c m, stepCarryMem64 op srcA srcB sOut f1 i c m =
      stepCarryMem64 op srcA srcB sOut f2 i c m := by
  intro i c m
  unfold stepCarryMem64
  rw [hA m i, hB m i]
  cases readLimbMem64 m srcA f2 i <;> cases readLimbMem64 m srcB f2 i <;> try rfl
  dsimp only; rw [ho]

private theorem carryLoopMem64_frame_congr {op : CarryOp} {srcA srcB : LimbSrc} {sOut : Slot}
    {f1 f2 : List UInt64} {lim : UInt64}
    (ho : AVM.frameGet f1 sOut = AVM.frameGet f2 sOut)
    (hA : ∀ m i, readLimbMem64 m srcA f1 i = readLimbMem64 m srcA f2 i)
    (hB : ∀ m i, readLimbMem64 m srcB f1 i = readLimbMem64 m srcB f2 i) :
    ∀ n i c m,
      carryLoopMem64 op srcA srcB sOut f1 lim n i c m =
        carryLoopMem64 op srcA srcB sOut f2 lim n i c m := by
  intro n
  induction n with
  | zero => intro i c m; rfl
  | succ k ih =>
    intro i c m
    unfold carryLoopMem64
    by_cases hlt : i < lim
    · simp only [hlt, ↓reduceIte, stepCarryMem64_frame_congr ho hA hB]
      cases stepCarryMem64 op srcA srcB sOut f2 i c m with
      | none => rfl
      | some p => dsimp only; exact ih (i + 1) p.1 p.2
    · simp [hlt]

private theorem trapExplained_stepCarry_none {op : CarryOp} {srcA srcB : LimbSrc}
    {sOut sIdx sCarry : Slot} {stF : SymState} {f0 : List UInt64} {m0 : Mem 64}
    (hopEq : stF.arithOp = some op) (hAEq : stF.srcA? = some srcA)
    (hBEq : stF.srcB? = some srcB) (hOEq : stF.sOut? = some sOut)
    (hCEq : stF.sCarry? = some sCarry)
    (hloads : loadsMatchSources stF.loadsDone srcA srcB = true)
    (htrap : TrapExplained stF.loadsDone stF sIdx f0 m0) :
    stepCarryMem64 op srcA srcB sOut f0 (AVM.frameGet f0 sIdx)
      (AVM.frameGet f0 sCarry) m0 = none := by
  unfold stepCarryMem64
  rcases htrap with ⟨src, hs, hr⟩ |
      ⟨op', sA, sB, sOut', cS, av, bv, _, _, hop, hA, hB, hO, hC, hrA, hrB, hst⟩
  · have hm := Array.mem_toList_iff.mp hs
    obtain ⟨idx, hi, rfl⟩ := Array.mem_iff_getElem.mp hm
    have hall := (allBelow_iff stF.loadsDone.size _).mp hloads idx hi
    simp only [Array.getD, hi, ↓reduceDIte, Bool.or_eq_true] at hall
    rcases hall with hsrcA | hsrcB
    · have hsrcA' : stF.loadsDone[idx] = srcA := limbSrc_eq_of_beq hsrcA
      rw [hsrcA'] at hr; simp [hr]
    · have hsrcB' : stF.loadsDone[idx] = srcB := limbSrc_eq_of_beq hsrcB
      rw [hsrcB'] at hr
      cases readLimbMem64 m0 srcA f0 (AVM.frameGet f0 sIdx) <;> simp [hr]
  · have hop' : op' = op := Option.some.inj (hop.symm.trans hopEq)
    have hA' : sA = srcA := Option.some.inj (hA.symm.trans hAEq)
    have hB' : sB = srcB := Option.some.inj (hB.symm.trans hBEq)
    have hO' : sOut' = sOut := Option.some.inj (hO.symm.trans hOEq)
    have hC' : cS = sCarry := Option.some.inj (hC.symm.trans hCEq)
    subst hop' hA' hB' hO' hC'
    simp [hrA, hrB, hst]

private theorem trapExplained_carryLoop_none {ns hdr k : Nat} {liveIn : Array (Array Bool)}
    {hinfo : HeaderInfo} {stF : SymState} {desc : LimbKernelDesc}
    {f0 : List UInt64} {m0 : Mem 64}
    (hv : ValidKernel ns liveIn hdr hinfo stF desc)
    (htrap : TrapExplained stF.loadsDone stF desc.sIdx f0 m0)
    (hlt : AVM.frameGet f0 desc.sIdx < AVM.frameGet f0 desc.sLim) :
    carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut f0 (AVM.frameGet f0 desc.sLim)
      (k + 1) (AVM.frameGet f0 desc.sIdx) (AVM.frameGet f0 desc.sCarry) m0 = none := by
  unfold carryLoopMem64; simp only [hlt, ↓reduceIte]
  rw [trapExplained_stepCarry_none hv.opEq hv.srcAEq hv.srcBEq hv.sOutEq hv.sCarryEq
    hv.loadsOk htrap]

private theorem frameAgree_trans {ns : Nat} {row : Array Bool} {f1 f2 f3 : List UInt64}
    (h1 : FrameAgree ns row f1 f2) (h2 : FrameAgree ns row f2 f3) :
    FrameAgree ns row f1 f3 :=
  ⟨h1.1, h2.2.1, h1.2.2.1, fun v hv hr => (h1.2.2.2 v hv hr).trans (h2.2.2.2 v hv hr)⟩

private theorem list_getD_eq_frameGet (f : List UInt64) (s : Slot) {v : Nat}
    (hv : v < 65536) (heq : v = s.toNat) : f.getD v 0 = AVM.frameGet f s := by
  have hcast : (UInt16.ofNat v).toNat = v := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt hv
  have hs : UInt16.ofNat v = s := UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hcast.trans heq))
  subst hs; simp [AVM.frameGet, hcast]

private theorem frameAgree_frameSet2 {ns : Nat} {row : Array Bool} {sIdx sCarry : Slot}
    {f1 f2 : List UInt64} {idxV cV : UInt64} (hns : ns ≤ 65536)
    (hsIdxNe : sIdx ≠ sCarry) (hsIdxLt : sIdx.toNat < ns) (hsCarryLt : sCarry.toNat < ns)
    (hlen1 : f1.length = ns) (hlen2 : f2.length = ns) (hrowSz : row.size = ns)
    (hagree : ∀ v, v < ns → v ≠ sIdx.toNat → v ≠ sCarry.toNat →
      row.getD v false = true → f1.getD v 0 = f2.getD v 0) :
    FrameAgree ns row
      (AVM.frameSet (AVM.frameSet f1 sIdx idxV) sCarry cV)
      (AVM.frameSet (AVM.frameSet f2 sIdx idxV) sCarry cV) := by
  refine ⟨by simp [AVM.frameSet, hlen1], by simp [AVM.frameSet, hlen2], hrowSz,
    fun v hvLt hvRow => ?_⟩
  by_cases hvC : v = sCarry.toNat
  · rw [list_getD_eq_frameGet _ sCarry (by omega) hvC,
      list_getD_eq_frameGet _ sCarry (by omega) hvC,
      frameGet_frameSet_same _ _ _ (by simp [AVM.frameSet, hlen1, hsCarryLt]),
      frameGet_frameSet_same _ _ _ (by simp [AVM.frameSet, hlen2, hsCarryLt])]
  · by_cases hvI : v = sIdx.toNat
    · rw [list_getD_eq_frameGet _ sIdx (by omega) hvI,
        list_getD_eq_frameGet _ sIdx (by omega) hvI,
        frameGet_frameSet_other _ _ hsIdxNe.symm, frameGet_frameSet_other _ _ hsIdxNe.symm,
        frameGet_frameSet_same _ _ _ (by rw [hlen1]; exact hsIdxLt),
        frameGet_frameSet_same _ _ _ (by rw [hlen2]; exact hsIdxLt)]
    · have hne1 : sCarry.toNat ≠ v := fun h => hvC h.symm
      have hne2 : sIdx.toNat ≠ v := fun h => hvI h.symm
      simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set,
        hne1, hne2, ↓reduceIte]
      exact hagree v hvLt hvI hvC hvRow

private theorem frameAgree_frameSet2_right {ns : Nat} {row : Array Bool} {sIdx sCarry : Slot}
    {f1 f2 : List UInt64} {idxV cV : UInt64} (hns : ns ≤ 65536)
    (hsIdxNe : sIdx ≠ sCarry) (hsIdxLt : sIdx.toNat < ns) (hsCarryLt : sCarry.toNat < ns)
    (hlen1 : f1.length = ns) (hlen2 : f2.length = ns) (hrowSz : row.size = ns)
    (hIdx : row.getD sIdx.toNat false = true → AVM.frameGet f2 sIdx = idxV)
    (hCarry : row.getD sCarry.toNat false = true → AVM.frameGet f2 sCarry = cV)
    (hother : ∀ v, v < ns → v ≠ sIdx.toNat → v ≠ sCarry.toNat →
      row.getD v false = true → f1.getD v 0 = f2.getD v 0) :
    FrameAgree ns row (AVM.frameSet (AVM.frameSet f1 sIdx idxV) sCarry cV) f2 := by
  refine ⟨by simp [AVM.frameSet, hlen1], hlen2, hrowSz, fun v hvLt hvRow => ?_⟩
  by_cases hvC : v = sCarry.toNat
  · rw [list_getD_eq_frameGet _ sCarry (by omega) hvC,
      list_getD_eq_frameGet _ sCarry (by omega) hvC,
      frameGet_frameSet_same _ _ _ (by simp [AVM.frameSet, hlen1, hsCarryLt])]
    exact (hCarry (hvC ▸ hvRow)).symm
  · by_cases hvI : v = sIdx.toNat
    · rw [list_getD_eq_frameGet _ sIdx (by omega) hvI,
        list_getD_eq_frameGet _ sIdx (by omega) hvI,
        frameGet_frameSet_other _ _ hsIdxNe.symm,
        frameGet_frameSet_same _ _ _ (by rw [hlen1]; exact hsIdxLt)]
      exact (hIdx (hvI ▸ hvRow)).symm
    · have hne1 : sCarry.toNat ≠ v := fun h => hvC h.symm
      have hne2 : sIdx.toNat ≠ v := fun h => hvI h.symm
      simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set,
        hne1, hne2, ↓reduceIte]
      exact hother v hvLt hvI hvC hvRow

private theorem memAfterStore_desc {ns : Nat} {sIdx sCarry sOut : Slot} {op : CarryOp}
    {srcA srcB : LimbSrc} {f0 : List UInt64} {m0 : Mem 64} {st : SymState} {s : AVM.State}
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hst : st.stored = true)
    (hopEq : st.arithOp = some op) (hAEq : st.srcA? = some srcA)
    (hBEq : st.srcB? = some srcB) (hOEq : st.sOut? = some sOut)
    (hCEq : st.sCarry? = some sCarry) :
    ∃ av bv m1, readLimbMem64 m0 srcA f0 (AVM.frameGet f0 sIdx) = some av ∧
      readLimbMem64 m0 srcB f0 (AVM.frameGet f0 sIdx) = some bv ∧
      AVM.memStore m0 8 (limbAddr (AVM.frameGet f0 sOut) (AVM.frameGet f0 sIdx))
        (stepCarry op av bv (AVM.frameGet f0 sCarry)).1 = some m1 ∧ s.mem = m1 := by
  obtain ⟨op', sA', sB', sO', cS', av, bv, m1, hop, hA, hB, hO, hC, hrA, hrB, hstM, hmem⟩ :=
    hrel.memAfterStore hst
  have h1 : op' = op := Option.some.inj (hop.symm.trans hopEq)
  have h2 : sA' = srcA := Option.some.inj (hA.symm.trans hAEq)
  have h3 : sB' = srcB := Option.some.inj (hB.symm.trans hBEq)
  have h4 : sO' = sOut := Option.some.inj (hO.symm.trans hOEq)
  have h5 : cS' = sCarry := Option.some.inj (hC.symm.trans hCEq)
  subst h1 h2 h3 h4 h5; exact ⟨av, bv, m1, hrA, hrB, hstM, hmem⟩

private theorem carryLoopMem64_succ {op : CarryOp} {srcA srcB : LimbSrc} {sOut : Slot}
    {f : List UInt64} {lim i c : UInt64} {m : Mem 64} {k : Nat} (hlt : i < lim) :
    carryLoopMem64 op srcA srcB sOut f lim (k + 1) i c m =
      match stepCarryMem64 op srcA srcB sOut f i c m with
      | none => none
      | some (cout, m') => carryLoopMem64 op srcA srcB sOut f lim k (i + 1) cout m' := by
  conv => lhs; unfold carryLoopMem64
  simp only [hlt, ↓reduceIte]
  cases stepCarryMem64 op srcA srcB sOut f i c m <;> rfl

private theorem limbKernel_notLt_exit {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {hinfo : HeaderInfo}
    {stF : SymState} {desc : LimbKernelDesc} {s : AVM.State}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hmHdr : matchHeader? fn.entry.toNat slice hdr = some hinfo)
    (heval : evalLoopBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initSymState fn.numSlots.toNat hinfo.hCmp?) = some stF)
    (hv : ValidKernel fn.numSlots.toNat liveIn hdr hinfo stF desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (hnotLt : ¬ (AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim)) :
    (execLimbKernelAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbKernelAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  obtain ⟨_, _, _, _, kh, sHdr, hkhPos, hrunHdr, hpcHdr, hmemHdr, hstkHdr, hrcHdr,
      hlenHdr, hagHdr⟩ :=
    matchHeader?_exec hcode hmHdr hlen (hv.sIdxEq ▸ hv.sIdxLt) (hv.sLimEq ▸ hv.sLimLt)
      (fun hc heq => (hv.hCmpOk hc heq).2.2.2) (hv.hdrEq ▸ hpc)
  rw [hv.sIdxEq, hv.sLimEq, ← hv.bodyEq, ← hv.exitEq] at hpcHdr
  simp only [hnotLt, ↓reduceIte] at hpcHdr
  constructor
  · intro hnone; unfold execLimbKernelAVM at hnone
    simp [hv.rotEq, hnotLt] at hnone
  · intro sExec hexec
    unfold execLimbKernelAVM at hexec
    simp only [hv.rotEq, Bool.false_eq_true, ↓reduceIte, hnotLt, Option.some.injEq] at hexec
    subst hexec
    refine ⟨kh, sHdr, hkhPos, hrunHdr, hpcHdr, hmemHdr, hstkHdr, hrcHdr,
      hlen, hlenHdr, hv.exitLiveSz, fun v hvLt hvLive => ?_⟩
    have hneCmp : hinfo.hCmp?.map (·.toNat) ≠ some v := by
      cases hc : hinfo.hCmp? with
      | none => simp
      | some hCmp =>
        intro heq
        have hvCmp : hCmp.toNat = v := by simpa using heq
        have ⟨h1, h2, _, hLt⟩ := hv.hCmpOk hCmp hc
        have hwr : stF.written.getD hCmp.toNat false = true := by
          have heval' := heval; rw [hc] at heval'
          obtain ⟨_, hmW⟩ := evalLoopBody_props false slice.size hinfo.bodyOff
            (initSymState fn.numSlots.toNat (some hCmp)) stF
            (staticInv_init (ns := fn.numSlots.toNat) (some hCmp)) heval'
          exact hmW.2.2.2 hCmp.toNat (by
            unfold initSymState; dsimp only; simp only [hLt, ↓reduceIte]
            show ((Array.replicate fn.numSlots.toNat false).setIfInBounds hCmp.toNat true).getD
              hCmp.toNat false = true
            simp [Array.getD, hLt])
        rcases hv.writtenLiveOk hCmp.toNat hLt with hF | hI | hC | ⟨_, hEx⟩
        · rw [hwr] at hF; cases hF
        · exact h1 (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hI))
        · exact h2 (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hC))
        · rw [hvCmp, hvLive] at hEx; cases hEx
    exact (hagHdr v hvLt hneCmp).symm

private theorem limbKernel_loop_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {hinfo : HeaderInfo}
    {stF : SymState} {desc : LimbKernelDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hmHdr : matchHeader? fn.entry.toNat slice hdr = some hinfo)
    (heval : evalLoopBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initSymState fn.numSlots.toNat hinfo.hCmp?) = some stF)
    (hv : ValidKernel fn.numSlots.toNat liveIn hdr hinfo stF desc) :
    ∀ n s,
      s.pc = fn.entry.toNat + desc.headerOff →
      s.frame.length = fn.numSlots.toNat →
      (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat = n →
      (execLimbKernelAVM desc fn.entry.toNat s = none →
        ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
      (∀ sExec, execLimbKernelAVM desc fn.entry.toNat s = some sExec →
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
          s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  intro n
  induction n with
  | zero =>
    intro s hpc hlen hdiff
    have hnotLt : ¬ (AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim) := by
      intro hlt; have : (AVM.frameGet s.frame desc.sIdx).toNat <
        (AVM.frameGet s.frame desc.sLim).toNat := hlt; omega
    exact limbKernel_notLt_exit hcode hmHdr heval hv hpc hlen hnotLt
  | succ m ih =>
    intro s hpc hlen hdiff
    by_cases hlt : AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim
    · obtain ⟨_, _, _, _, kh, sBody, _, hrunHdr, hpcHdr, hmemHdr, hstkHdr, hrcHdr,
          hlenHdr, hagHdr⟩ :=
        matchHeader?_exec hcode hmHdr hlen (hv.sIdxEq ▸ hv.sIdxLt) (hv.sLimEq ▸ hv.sLimLt)
          (fun hc heq => (hv.hCmpOk hc heq).2.2.2) (hv.hdrEq ▸ hpc)
      rw [hv.sIdxEq, hv.sLimEq, ← hv.bodyEq, ← hv.exitEq] at hpcHdr
      simp only [hlt, ↓reduceIte] at hpcHdr
      have hrel0 : SymStateRel fn.numSlots.toNat hinfo.sIdx s.frame s.mem
          (initSymState fn.numSlots.toNat hinfo.hCmp?) sBody :=
        symStateRel_init hinfo.hCmp? hv.nsBound hlen hlenHdr hmemHdr hagHdr
      obtain ⟨_, _, hres⟩ := evalLoopBody_exec false hcode slice.size hinfo.bodyOff
        (initSymState fn.numSlots.toNat hinfo.hCmp?) sBody stF heval hrel0 (hv.bodyEq ▸ hpcHdr)
      rcases hres with ⟨kt, htrapRun, htrapExp⟩ |
          ⟨kb, sNext, _, hrunBody, hpcNext, hstkNext, hrcNext, hrelNext⟩
      · have htrapAll : ∀ r, AVM.run P ((kh + kt) + 1 + r) s = .trap := fun r => by
          rw [show (kh + kt) + 1 + r = kh + (kt + 1 + r) by omega, hrunHdr]
          exact htrapRun r
        constructor
        · intro _; exact ⟨kh + kt, htrapAll⟩
        · intro sExec hexec
          have hloopNone :=
            trapExplained_carryLoop_none (k := m) hv (hv.sIdxEq ▸ htrapExp) hlt
          unfold execLimbKernelAVM at hexec
          simp only [hv.rotEq, Bool.false_eq_true, ↓reduceIte, hlt, hdiff, hloopNone] at hexec
          cases hexec
      · have hrunStep : ∀ r, AVM.run P ((kh + kb) + r) s = AVM.run P r sNext := fun r => by
          rw [Nat.add_assoc, hrunHdr, hrunBody]
        have hrelNextD : SymStateRel fn.numSlots.toNat desc.sIdx s.frame s.mem stF sNext :=
          hv.sIdxEq ▸ hrelNext
        obtain ⟨op', sA1, sB1, sOut', cS', av, bv, m1,
            hop', hA', hB', hO', hC', hrA, hrB, hstM, hmemNext⟩ :=
          hrelNextD.memAfterStore hv.storedEq
        have hopEq : op' = desc.op := Option.some.inj (hop'.symm.trans hv.opEq)
        have hAEq : sA1 = desc.srcA := Option.some.inj (hA'.symm.trans hv.srcAEq)
        have hBEq : sB1 = desc.srcB := Option.some.inj (hB'.symm.trans hv.srcBEq)
        have hOEq : sOut' = desc.sOut := Option.some.inj (hO'.symm.trans hv.sOutEq)
        have hCEq : cS' = desc.sCarry := Option.some.inj (hC'.symm.trans hv.sCarryEq)
        subst hopEq hAEq hBEq hOEq hCEq
        have hiNext : AVM.frameGet sNext.frame desc.sIdx = AVM.frameGet s.frame desc.sIdx + 1 := by
          obtain ⟨_, v, hev, hfg⟩ := symVal_get_eq hrelNextD hv.nextIdxSlot (by simp)
          simp only [evalSymVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hev
          exact hfg.trans hev.symm
        have hcNext : AVM.frameGet sNext.frame desc.sCarry =
            (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).2 := by
          obtain ⟨_, v, hev, hfg⟩ := symVal_get_eq hrelNextD hv.carryHiSlot (by simp)
          simp only [evalSymVal, hv.opEq, hv.srcAEq, hv.srcBEq, hv.sCarryEq, hrA, hrB,
            Option.some.injEq] at hev
          exact hfg.trans hev.symm
        have hlimNext : AVM.frameGet sNext.frame desc.sLim = AVM.frameGet s.frame desc.sLim :=
          unwritten_frame_eq hrelNextD hv.nsBound hv.sLimLt hv.limUnwritten
        have houtNext : AVM.frameGet sNext.frame desc.sOut = AVM.frameGet s.frame desc.sOut :=
          unwritten_frame_eq hrelNextD hv.nsBound hv.sOutLt hv.outUnwritten
        have hno : (AVM.frameGet s.frame desc.sIdx).toNat + 1 < 2 ^ 64 := by
          have := (AVM.frameGet s.frame desc.sLim).toNat_lt
          have : (AVM.frameGet s.frame desc.sIdx).toNat <
            (AVM.frameGet s.frame desc.sLim).toNat := hlt
          omega
        have hinc : (AVM.frameGet s.frame desc.sIdx + 1).toNat =
            (AVM.frameGet s.frame desc.sIdx).toNat + 1 := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
        have hdiffNext : (AVM.frameGet sNext.frame desc.sLim).toNat -
            (AVM.frameGet sNext.frame desc.sIdx).toNat = m := by
          rw [hlimNext, hiNext, hinc]; omega
        obtain ⟨ihNone, ihSome⟩ := ih sNext (hv.hdrEq ▸ hpcNext) hrelNextD.fLen hdiffNext
        have hcongr := carryLoopMem64_frame_congr (op := desc.op)
          (lim := AVM.frameGet s.frame desc.sLim)
          houtNext (readLimbMem64_congr_srcInv hrelNextD hv.nsBound hv.srcAInv)
          (readLimbMem64_congr_srcInv hrelNextD hv.nsBound hv.srcBInv)
          m (AVM.frameGet s.frame desc.sIdx + 1)
          (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).2 m1
        have hstep1 :
            carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
              (AVM.frameGet s.frame desc.sLim) (m + 1)
              (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem =
            carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
              (AVM.frameGet s.frame desc.sLim) m
              (AVM.frameGet s.frame desc.sIdx + 1)
              (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).2 m1 := by
          simp only [carryLoopMem64, stepCarryMem64, hlt, ↓reduceIte, hrA, hrB, hstM]
        have hstepLoop :
            carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
              (AVM.frameGet s.frame desc.sLim) (m + 1)
              (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem =
            carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut sNext.frame
              (AVM.frameGet sNext.frame desc.sLim) m
              (AVM.frameGet sNext.frame desc.sIdx) (AVM.frameGet sNext.frame desc.sCarry)
              sNext.mem := by
          rw [hstep1, ← hcongr, ← hlimNext, ← hiNext, ← hcNext, ← hmemNext]
        constructor
        · intro hnone
          unfold execLimbKernelAVM at hnone
          simp only [hv.rotEq, Bool.false_eq_true, ↓reduceIte, hlt, hdiff, hstepLoop] at hnone
          have hloopN :
              carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut sNext.frame
                (AVM.frameGet sNext.frame desc.sLim) m
                (AVM.frameGet sNext.frame desc.sIdx) (AVM.frameGet sNext.frame desc.sCarry)
                sNext.mem = none := by
            cases htl : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut sNext.frame
                (AVM.frameGet sNext.frame desc.sLim) m
                (AVM.frameGet sNext.frame desc.sIdx) (AVM.frameGet sNext.frame desc.sCarry)
                sNext.mem <;> simp_all
          have hlt2 : AVM.frameGet sNext.frame desc.sIdx < AVM.frameGet sNext.frame desc.sLim := by
            exact Classical.byContradiction fun hnot => by
              have hm0 : m = 0 := by
                have : ¬ (AVM.frameGet sNext.frame desc.sIdx).toNat <
                  (AVM.frameGet sNext.frame desc.sLim).toNat := hnot
                omega
              rw [hm0] at hloopN; simp [carryLoopMem64] at hloopN
          have hnoneNext : execLimbKernelAVM desc fn.entry.toNat sNext = none := by
            unfold execLimbKernelAVM
            simp only [hv.rotEq, Bool.false_eq_true, ↓reduceIte, hlt2, hdiffNext, hloopN]
          obtain ⟨k2, hk2⟩ := ihNone hnoneNext
          refine ⟨(kh + kb) + k2, fun r => ?_⟩
          rw [show ((kh + kb) + k2) + 1 + r = (kh + kb) + (k2 + 1 + r) by omega, hrunStep]
          exact hk2 r
        · intro sExec hexec
          unfold execLimbKernelAVM at hexec
          simp only [hv.rotEq, Bool.false_eq_true, ↓reduceIte, hlt, hdiff, hstepLoop] at hexec
          cases htail : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut sNext.frame
              (AVM.frameGet sNext.frame desc.sLim) m
              (AVM.frameGet sNext.frame desc.sIdx) (AVM.frameGet sNext.frame desc.sCarry)
              sNext.mem with
          | none => simp [htail] at hexec
          | some pair =>
            obtain ⟨cFinal, mFinal⟩ := pair
            simp only [htail, Option.some.injEq] at hexec; subst hexec
            let sExecNext : AVM.State :=
              if AVM.frameGet sNext.frame desc.sIdx < AVM.frameGet sNext.frame desc.sLim then
                { sNext with
                  pc := fn.entry.toNat + desc.exitOff
                  frame := AVM.frameSet (AVM.frameSet sNext.frame desc.sIdx
                    (AVM.frameGet sNext.frame desc.sLim)) desc.sCarry cFinal
                  mem := mFinal }
              else
                { sNext with pc := fn.entry.toNat + desc.exitOff }
            have hexecNext : execLimbKernelAVM desc fn.entry.toNat sNext = some sExecNext := by
              unfold execLimbKernelAVM
              by_cases hlt2 :
                  AVM.frameGet sNext.frame desc.sIdx < AVM.frameGet sNext.frame desc.sLim
              · simp [hv.rotEq, hlt2, hdiffNext, htail, sExecNext]
              · have hm0 : m = 0 := by
                  have : ¬ (AVM.frameGet sNext.frame desc.sIdx).toNat <
                    (AVM.frameGet sNext.frame desc.sLim).toNat := hlt2
                  omega
                rw [hm0] at htail; simp [carryLoopMem64] at htail
                obtain ⟨rfl, rfl⟩ := htail; simp [hv.rotEq, hlt2, sExecNext]
            obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ :=
              ihSome sExecNext hexecNext
            have hother : ∀ v, v < fn.numSlots.toNat → v ≠ desc.sIdx.toNat → v ≠ desc.sCarry.toNat →
                (liveIn.getD desc.exitOff #[]).getD v false = true →
                s.frame.getD v 0 = sNext.frame.getD v 0 := by
              intro v hvLt hvIdx hvCarry hvLive
              have hwr : stF.written.getD v false = false := by
                rcases hv.writtenLiveOk v hvLt with hF | hI | hC | ⟨_, hEx⟩
                · exact hF
                · exact absurd hI hvIdx
                · exact absurd hC hvCarry
                · rw [hvLive] at hEx; cases hEx
              exact (unwritten_frame_eq hrelNextD hv.nsBound hvLt hwr).symm
            have hAgreeSteps : FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[])
                (AVM.frameSet (AVM.frameSet s.frame desc.sIdx (AVM.frameGet s.frame desc.sLim))
                  desc.sCarry cFinal) sExecNext.frame := by
              by_cases hlt2 :
                  AVM.frameGet sNext.frame desc.sIdx < AVM.frameGet sNext.frame desc.sLim
              · simp only [sExecNext, hlt2, ↓reduceIte]; rw [hlimNext]
                exact frameAgree_frameSet2 hv.nsBound hv.sIdxNeCarry hv.sIdxLt hv.sCarryLt hlen
                  hrelNextD.fLen hv.exitLiveSz hother
              · simp only [sExecNext, hlt2, ↓reduceIte]
                have hm0 : m = 0 := by
                  have : ¬ (AVM.frameGet sNext.frame desc.sIdx).toNat <
                    (AVM.frameGet sNext.frame desc.sLim).toNat := hlt2
                  omega
                have heqLim : (AVM.frameGet sNext.frame desc.sIdx).toNat =
                    (AVM.frameGet s.frame desc.sLim).toNat := by
                  have hle1 : (AVM.frameGet s.frame desc.sLim).toNat ≤
                      (AVM.frameGet sNext.frame desc.sIdx).toNat := by
                    rw [← hlimNext]; exact Nat.not_lt.mp hlt2
                  have hle2 : (AVM.frameGet sNext.frame desc.sIdx).toNat ≤
                      (AVM.frameGet s.frame desc.sLim).toNat := by
                    rw [hiNext, hinc]
                    have : (AVM.frameGet s.frame desc.sIdx).toNat <
                      (AVM.frameGet s.frame desc.sLim).toNat := hlt
                    omega
                  omega
                have hIdxEq := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqLim)
                have hcEq : AVM.frameGet sNext.frame desc.sCarry = cFinal := by
                  rw [hm0] at htail; simp [carryLoopMem64] at htail; exact htail.1
                exact frameAgree_frameSet2_right hv.nsBound hv.sIdxNeCarry hv.sIdxLt hv.sCarryLt
                  hlen hrelNextD.fLen hv.exitLiveSz (fun _ => hIdxEq) (fun _ => hcEq) hother
            have ⟨hpcE, hmE, hstkE, hrcE⟩ :
                fn.entry.toNat + desc.exitOff = sExecNext.pc ∧ mFinal = sExecNext.mem ∧
                s.stk = sExecNext.stk ∧ s.retCount = sExecNext.retCount := by
              by_cases hlt2 :
                  AVM.frameGet sNext.frame desc.sIdx < AVM.frameGet sNext.frame desc.sLim
              · simp [sExecNext, hlt2, hstkNext, hstkHdr, hrcNext, hrcHdr]
              · have hm0 : m = 0 := by
                  have : ¬ (AVM.frameGet sNext.frame desc.sIdx).toNat <
                    (AVM.frameGet sNext.frame desc.sLim).toNat := hlt2
                  omega
                rw [hm0] at htail; simp [carryLoopMem64] at htail
                simp [sExecNext, hlt2, htail.2, hstkNext, hstkHdr, hrcNext, hrcHdr]
            refine ⟨(kh + kb) + k2, s', by omega, fun r => ?_, hpc2.trans hpcE.symm,
              hmem2.trans hmE.symm, hstk2.trans hstkE.symm, hrc2.trans hrcE.symm,
              frameAgree_trans hAgreeSteps hag2⟩
            rw [show ((kh + kb) + k2) + r = (kh + kb) + (k2 + r) by omega, hrunStep, hrun2]
    · exact limbKernel_notLt_exit hcode hmHdr heval hv hpc hlen hlt

/-! ## 6. Rotated Bottom-Tested Loop Validation, Step Soundness & Refinement -/

private structure ValidKernelRot (ns : Nat) (liveIn : Array (Array Bool))
    (hdr : Nat) (linfo : RotLatchInfo) (stBack stExit : SymState)
    (desc : LimbKernelDesc) : Prop where
  nsPos : 0 < ns
  nsBound : ns ≤ 65536
  backArithDone : stBack.arithDone = true
  backStored : stBack.stored = true
  exitArithDone : stExit.arithDone = true
  exitStored : stExit.stored = true
  opEq : stBack.arithOp = some desc.op
  srcAEq : stBack.srcA? = some desc.srcA
  srcBEq : stBack.srcB? = some desc.srcB
  sOutEq : stBack.sOut? = some desc.sOut
  sCarryEq : stBack.sCarry? = some desc.sCarry
  sIdxEq : linfo.sIdx = desc.sIdx
  sLimEq : linfo.sLim = desc.sLim
  hdrEq : desc.headerOff = hdr
  bodyEq : desc.bodyOff = linfo.bodyOff
  exitEq : desc.exitOff = linfo.exitOff
  rotEq : desc.isRotated = true
  sIdxNeCarry : desc.sIdx ≠ desc.sCarry
  sIdxNeLim : desc.sIdx ≠ desc.sLim
  sOutLt : desc.sOut.toNat < ns
  sCarryLt : desc.sCarry.toNat < ns
  sIdxLt : desc.sIdx.toNat < ns
  sLimLt : desc.sLim.toNat < ns
  hdrLiveSz : (liveIn.getD hdr #[]).size = ns
  exitLiveSz : (liveIn.getD desc.exitOff #[]).size = ns
  backWrSz : stBack.written.size = ns
  exitWrSz : stExit.written.size = ns
  backLimUnwritten : stBack.written.getD desc.sLim.toNat false = false
  backOutUnwritten : stBack.written.getD desc.sOut.toNat false = false
  exitLimUnwritten : stExit.written.getD desc.sLim.toNat false = false
  exitOutUnwritten : stExit.written.getD desc.sOut.toNat false = false
  backSrcAInv : limbSrcInvariant desc.srcA stBack.written ns = true
  backSrcBInv : limbSrcInvariant desc.srcB stBack.written ns = true
  exitSrcAInv : limbSrcInvariant desc.srcA stExit.written ns = true
  exitSrcBInv : limbSrcInvariant desc.srcB stExit.written ns = true
  backNextIdx : stBack.slots.getD desc.sIdx.toNat .unk = .nextIdx desc.sIdx
  backCarryHi : stBack.slots.getD desc.sCarry.toNat .unk = .carryHi
  exitNextIdxOrDead : stExit.slots.getD desc.sIdx.toNat .unk = .nextIdx desc.sIdx ∨
    (liveIn.getD desc.exitOff #[]).getD desc.sIdx.toNat false = false
  exitCarryHiOrDead : stExit.slots.getD desc.sCarry.toNat .unk = .carryHi ∨
    (liveIn.getD desc.exitOff #[]).getD desc.sCarry.toNat false = false
  loadsOk : loadsMatchSources stBack.loadsDone desc.srcA desc.srcB = true
  backWrittenLiveOk : ∀ v, v < ns →
    stBack.written.getD v false = false ∨ v = desc.sIdx.toNat ∨ v = desc.sCarry.toNat ∨
      ((liveIn.getD hdr #[]).getD v false = false ∧
       (liveIn.getD desc.exitOff #[]).getD v false = false)
  exitWrittenLiveOk : ∀ v, v < ns →
    stExit.written.getD v false = false ∨ v = desc.sIdx.toNat ∨ v = desc.sCarry.toNat ∨
      (liveIn.getD desc.exitOff #[]).getD v false = false

private theorem or4_assoc {a b c d : Prop} (h : ((a ∨ b) ∨ c) ∨ d) : a ∨ b ∨ c ∨ d :=
  h.elim (fun h => h.elim (fun h => h.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr ∘ Or.inl))
    (Or.inr ∘ Or.inr ∘ Or.inr)

private theorem validateLimbResultRot_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr : Nat} {linfo : RotLatchInfo} {stBack stExit : SymState} {desc : LimbKernelDesc}
    (hv : validateLimbResultRot fn liveIn hdr linfo stBack stExit = some desc) :
    ValidKernelRot fn.numSlots.toNat liveIn hdr linfo stBack stExit desc := by
  unfold validateLimbResultRot at hv
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      !stBack.arithDone || !stBack.stored || !stExit.arithDone || !stExit.stored) = true
  · simp [hpre] at hv
  · have hpreF := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hv
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', not_or] at hpre
    have hbAr : stBack.arithDone = true := by cases h : stBack.arithDone <;> simp_all
    have hbSt : stBack.stored = true := by cases h : stBack.stored <;> simp_all
    have heAr : stExit.arithDone = true := by cases h : stExit.arithDone <;> simp_all
    have heSt : stExit.stored = true := by cases h : stExit.stored <;> simp_all
    cases hop : stBack.arithOp with | none => simp [hop] at hv | some op =>
    cases hA : stBack.srcA? with | none => simp [hop, hA] at hv | some srcA =>
    cases hB : stBack.srcB? with | none => simp [hop, hA, hB] at hv | some srcB =>
    cases hO : stBack.sOut? with | none => simp [hop, hA, hB, hO] at hv | some sOut =>
    cases hC : stBack.sCarry? with | none => simp [hop, hA, hB, hO, hC] at hv | some sCarry =>
    simp only [hop, hA, hB, hO, hC] at hv
    obtain ⟨hc, hvEq⟩ := if_some_eq_some hv; subst hvEq
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true', Bool.or_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIC, hIL⟩, hOLt⟩, hCLt⟩, hILt⟩, hLLt⟩, _⟩, hHL⟩,
      hEL⟩, hBWr⟩, hEWr⟩, hBLim⟩, hBOut⟩, hELim⟩, hEOut⟩, hBAInv⟩, hBBInv⟩, hEAInv⟩, hEBInv⟩,
      hBNx⟩, hBCH⟩, hENx⟩, hECH⟩, hLd⟩, hBAll⟩, hEAll⟩
    have hBAll' : ∀ v, v < fn.numSlots.toNat → stBack.written.getD v false = false ∨
        v = linfo.sIdx.toNat ∨ v = sCarry.toNat ∨ ((liveIn.getD hdr #[]).getD v false = false ∧
          (liveIn.getD linfo.exitOff #[]).getD v false = false) := fun v hvL => by
      have hP := (allBelow_iff fn.numSlots.toNat _).mp hBAll v hvL
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hP
      exact or4_assoc hP
    have hEAll' : ∀ v, v < fn.numSlots.toNat → stExit.written.getD v false = false ∨
        v = linfo.sIdx.toNat ∨ v = sCarry.toNat ∨
          (liveIn.getD linfo.exitOff #[]).getD v false = false := fun v hvL => by
      have hP := (allBelow_iff fn.numSlots.toNat _).mp hEAll v hvL
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hP
      exact or4_assoc hP
    exact ⟨Nat.pos_of_ne_zero hpre.1.1.1.1.1, Nat.le_of_not_lt hpre.1.1.1.1.2,
      hbAr, hbSt, heAr, heSt, hop, hA, hB, hO, hC, rfl, rfl, rfl, rfl, rfl, rfl,
      hIC, hIL, hOLt, hCLt, hILt, hLLt, hHL, hEL, hBWr, hEWr, hBLim, hBOut,
      hELim, hEOut, hBAInv, hBBInv, hEAInv, hEBInv, symVal_eq_of_beq hBNx,
      symVal_eq_of_beq hBCH, hENx.elim (Or.inl ∘ symVal_eq_of_beq) Or.inr,
      hECH.elim (Or.inl ∘ symVal_eq_of_beq) Or.inr, hLd, hBAll', hEAll'⟩

private theorem execLimbKernelAVM_rot_unfold_step {ns : Nat} {row : Array Bool}
    {desc : LimbKernelDesc} {fnEntry : Nat} {s sBack : AVM.State} {c1 : UInt64} {m1 : Mem 64}
    (hrot : desc.isRotated = true) (hns : ns ≤ 65536)
    (hstep0 : stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem = some (c1, m1))
    (hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim)
    (hlimLt : (AVM.frameGet s.frame desc.sLim).toNat < 2 ^ 64)
    (hsIdxNe : desc.sIdx ≠ desc.sCarry) (hsIdxLt : desc.sIdx.toNat < ns)
    (hsCarryLt : desc.sCarry.toNat < ns) (hlenS : s.frame.length = ns)
    (hlenB : sBack.frame.length = ns) (hrowSz : row.size = ns)
    (hbIdx : AVM.frameGet sBack.frame desc.sIdx = AVM.frameGet s.frame desc.sIdx + 1)
    (hbCarry : AVM.frameGet sBack.frame desc.sCarry = c1)
    (hbLim : AVM.frameGet sBack.frame desc.sLim = AVM.frameGet s.frame desc.sLim)
    (hbOut : AVM.frameGet sBack.frame desc.sOut = AVM.frameGet s.frame desc.sOut)
    (hbA : ∀ m i, readLimbMem64 m desc.srcA sBack.frame i = readLimbMem64 m desc.srcA s.frame i)
    (hbB : ∀ m i, readLimbMem64 m desc.srcB sBack.frame i = readLimbMem64 m desc.srcB s.frame i)
    (hbMem : sBack.mem = m1) (hbStk : sBack.stk = s.stk) (hbRc : sBack.retCount = s.retCount)
    (hagreeOther : ∀ v, v < ns → v ≠ desc.sIdx.toNat → v ≠ desc.sCarry.toNat →
      row.getD v false = true → sBack.frame.getD v 0 = s.frame.getD v 0) :
    (execLimbKernelAVM desc fnEntry s = none ↔ execLimbKernelAVM desc fnEntry sBack = none) ∧
    (∀ sExec, execLimbKernelAVM desc fnEntry s = some sExec →
      ∃ sExecB, execLimbKernelAVM desc fnEntry sBack = some sExecB ∧ sExecB.pc = sExec.pc ∧
        sExecB.mem = sExec.mem ∧ sExecB.stk = sExec.stk ∧ sExecB.retCount = sExec.retCount ∧
        FrameAgree ns row sExec.frame sExecB.frame) := by
  let i1 := AVM.frameGet s.frame desc.sIdx + 1; let lim := AVM.frameGet s.frame desc.sLim
  let nTail := lim.toNat - i1.toNat
  have hi1Lt : i1.toNat < lim.toNat := hlt1; have hlimLt' : lim.toNat < 2 ^ 64 := hlimLt
  obtain ⟨kTail, hkTail⟩ : ∃ kTail, nTail = kTail + 1 := ⟨nTail - 1, by omega⟩
  have hcongrS := stepCarryMem64_frame_congr (op := desc.op) hbOut.symm
    (fun m i => (hbA m i).symm) (fun m i => (hbB m i).symm) i1 c1 m1
  have hcongrL := carryLoopMem64_frame_congr (op := desc.op) (lim := lim) hbOut.symm
    (fun m i => (hbA m i).symm) (fun m i => (hbB m i).symm)
  have hS : execLimbKernelAVM desc fnEntry s =
      match carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame lim nTail i1 c1 m1 with
      | none => none
      | some (c', m') => some
          { pc := fnEntry + desc.exitOff, mem := m', stk := s.stk, retCount := s.retCount,
            frame := AVM.frameSet (AVM.frameSet s.frame desc.sIdx lim) desc.sCarry c' } := by
    unfold execLimbKernelAVM; simp only [hrot, ↓reduceIte]; rw [hstep0]
    simp only [hlt1, ↓reduceIte]; rfl
  have hStepUnf : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame lim nTail i1 c1 m1 =
      match stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut sBack.frame i1 c1 m1 with
      | none => none
      | some (c2, m2) =>
        carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame lim kTail (i1 + 1) c2 m2 := by
    rw [hkTail, carryLoopMem64_succ hlt1, hcongrS]
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  have hNoWrap : (i1 + 1).toNat = i1.toNat + 1 := by
    rw [UInt64.toNat_add i1 1, h1Nat]; exact Nat.mod_eq_of_lt (by omega)
  have hSubNext : lim.toNat - (i1 + 1).toNat = kTail := by omega
  have hB : ∀ {c2 m2},
      stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut sBack.frame i1 c1 m1 = some (c2, m2) →
      execLimbKernelAVM desc fnEntry sBack = if i1 + 1 < lim then
          match carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut sBack.frame lim kTail
              (i1 + 1) c2 m2 with
          | none => none
          | some (c', m') => some
              { pc := fnEntry + desc.exitOff, mem := m', stk := s.stk, retCount := s.retCount,
                frame := AVM.frameSet (AVM.frameSet sBack.frame desc.sIdx lim) desc.sCarry c' }
        else some
            { pc := fnEntry + desc.exitOff, mem := m2, stk := s.stk, retCount := s.retCount,
              frame := AVM.frameSet (AVM.frameSet sBack.frame desc.sIdx (i1 + 1))
                desc.sCarry c2 } := by
    intro c2 m2 hstep1; unfold execLimbKernelAVM; simp only [hrot, ↓reduceIte]
    rw [hbIdx, hbCarry, hbLim, hbMem, hstep1]; dsimp only; rw [hbStk, hbRc]
    rw [show (AVM.frameGet s.frame desc.sLim).toNat -
      (AVM.frameGet s.frame desc.sIdx + 1 + 1).toNat = kTail from hSubNext]; rfl
  constructor
  · rw [hS, hStepUnf]
    cases hst1 : stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut sBack.frame i1 c1 m1 with
    | none =>
      have hBnone : execLimbKernelAVM desc fnEntry sBack = none := by
        unfold execLimbKernelAVM; simp only [hrot, ↓reduceIte]
        rw [hbIdx, hbCarry, hbMem, show stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut
          sBack.frame (AVM.frameGet s.frame desc.sIdx + 1) c1 m1 = none from hst1]
      rw [hBnone]
    | some p2 =>
      obtain ⟨c2, m2⟩ := p2; dsimp only; rw [hB hst1]
      by_cases hlt2 : i1 + 1 < lim
      · simp only [hlt2, ↓reduceIte]; rw [hcongrL kTail (i1 + 1) c2 m2]
        cases carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut sBack.frame lim kTail
          (i1 + 1) c2 m2 with
        | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
        | some _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · have hk0 : kTail = 0 := by have : ¬ (i1 + 1).toNat < lim.toNat := hlt2; omega
        rw [hk0]; simp only [hlt2, ↓reduceIte, carryLoopMem64]
        exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · intro sExec hexec; rw [hS, hStepUnf] at hexec
    cases hst1 : stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut sBack.frame i1 c1 m1 with
    | none => rw [hst1] at hexec; cases hexec
    | some p2 =>
      obtain ⟨c2, m2⟩ := p2; rw [hst1] at hexec; dsimp only at hexec
      have mkAgree : ∀ idxV cV, FrameAgree ns row
          (AVM.frameSet (AVM.frameSet s.frame desc.sIdx idxV) desc.sCarry cV)
          (AVM.frameSet (AVM.frameSet sBack.frame desc.sIdx idxV) desc.sCarry cV) :=
        fun idxV cV => frameAgree_frameSet2 hns hsIdxNe hsIdxLt hsCarryLt hlenS hlenB hrowSz
          (fun v hvL hvI hvC hvR => (hagreeOther v hvL hvI hvC hvR).symm)
      by_cases hlt2 : i1 + 1 < lim
      · rw [hcongrL kTail (i1 + 1) c2 m2] at hexec
        cases htail : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut sBack.frame lim kTail
            (i1 + 1) c2 m2 with
        | none => rw [htail] at hexec; cases hexec
        | some p3 =>
          obtain ⟨c', m'⟩ := p3; rw [htail] at hexec; cases hexec
          exact ⟨
            { pc := fnEntry + desc.exitOff, mem := m', stk := s.stk, retCount := s.retCount,
              frame := AVM.frameSet (AVM.frameSet sBack.frame desc.sIdx lim) desc.sCarry c' },
            (hB hst1).trans (by simp only [hlt2, ↓reduceIte, htail]), rfl, rfl, rfl, rfl,
            mkAgree lim c'⟩
      · have hk0 : kTail = 0 := by have : ¬ (i1 + 1).toNat < lim.toNat := hlt2; omega
        rw [hk0] at hexec; change some _ = some sExec at hexec; cases hexec
        have heqNat : (i1 + 1).toNat = lim.toNat := by
          have : ¬ (i1 + 1).toNat < lim.toNat := hlt2; omega
        have heqLim : i1 + 1 = lim := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqNat)
        exact ⟨
          { pc := fnEntry + desc.exitOff, mem := m2, stk := s.stk, retCount := s.retCount,
            frame := AVM.frameSet (AVM.frameSet sBack.frame desc.sIdx (i1 + 1))
              desc.sCarry c2 },
          (hB hst1).trans (by simp only [hlt2, ↓reduceIte]), rfl, rfl, rfl, rfl,
          by rw [heqLim]; exact mkAgree lim c2⟩

private theorem limbKernel_rot_body_step {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {linfo : RotLatchInfo}
    {stBody stBack stExit : SymState} {desc : LimbKernelDesc} {s : AVM.State}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hmLatch : matchRotLatch? fn.entry.toNat slice hdr linfo.latchOff = some linfo)
    (heval : evalLoopBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepRotLatchSym fn.entry.toNat slice linfo stBody = some (stBack, stExit))
    (hv : ValidKernelRot fn.numSlots.toNat liveIn hdr linfo stBack stExit desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat) :
    (stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem = none ∧
      ∃ kt, ∀ r, AVM.run P (kt + 1 + r) s = .trap) ∨
    (∃ av bv m1, readLimbMem64 s.mem desc.srcA s.frame (AVM.frameGet s.frame desc.sIdx) = some av ∧
      readLimbMem64 s.mem desc.srcB s.frame (AVM.frameGet s.frame desc.sIdx) = some bv ∧
      AVM.memStore s.mem 8 (limbAddr (AVM.frameGet s.frame desc.sOut)
        (AVM.frameGet s.frame desc.sIdx))
        (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).1 = some m1 ∧
      stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem =
        some ((stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).2, m1) ∧
      (AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim →
        ∃ k sBack, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r sBack) ∧
          sBack.pc = fn.entry.toNat + desc.headerOff ∧ sBack.stk = s.stk ∧
          sBack.retCount = s.retCount ∧
          SymStateRel fn.numSlots.toNat desc.sIdx s.frame s.mem stBack sBack) ∧
      (¬ (AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim) →
        ∃ k sExit, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r sExit) ∧
          sExit.pc = fn.entry.toNat + desc.exitOff ∧ sExit.stk = s.stk ∧
          sExit.retCount = s.retCount ∧
          SymStateRel fn.numSlots.toNat desc.sIdx s.frame s.mem stExit sExit)) := by
  have hF := (stepRotLatchSym_fields hsym).1
  have hBOp := hF.arithOp.symm.trans hv.opEq; have hBA := hF.srcA.symm.trans hv.srcAEq
  have hBB := hF.srcB.symm.trans hv.srcBEq; have hBO := hF.sOut.symm.trans hv.sOutEq
  have hBC := hF.sCarry.symm.trans hv.sCarryEq
  have hBLds : loadsMatchSources stBody.loadsDone desc.srcA desc.srcB = true := by
    rw [← hF.loadsDone]; exact hv.loadsOk
  have hrel0 : SymStateRel fn.numSlots.toNat linfo.sIdx s.frame s.mem
      (initSymState fn.numSlots.toNat none) s :=
    symStateRel_init none hv.nsBound hlen hlen rfl (fun _ _ _ => rfl)
  obtain ⟨hinvB, _, hres⟩ := evalLoopBody_exec true hcode slice.size hdr
    (initSymState fn.numSlots.toNat none) s stBody heval hrel0 (hv.hdrEq ▸ hpc)
  rcases hres with ⟨kt, htrapRun, htrapExp⟩ |
      ⟨kb, sBody, _, hrunBody, hpcBody, hstkBody, hrcBody, hrelBody⟩
  · exact Or.inl ⟨trapExplained_stepCarry_none hBOp hBA hBB hBO hBC hBLds
      (hv.sIdxEq ▸ htrapExp), kt, htrapRun⟩
  · have hprops := stepRotLatchSym_props hmLatch hinvB hsym
    obtain ⟨av, bv, m1, hrA, hrB, hstM, _⟩ := memAfterStore_desc (hv.sIdxEq ▸ hrelBody)
      (hF.stored.symm.trans hv.backStored) hBOp hBA hBB hBO hBC
    have hstep0 : stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem =
        some ((stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).2, m1) := by
      unfold stepCarryMem64; simp [hrA, hrB, hstM]
    have hlimUnwr : stBody.written.getD linfo.sLim.toNat false = false := by
      cases hw : stBody.written.getD linfo.sLim.toNat false with
      | false => rfl
      | true =>
        have hbw := hprops.2.2.1.2.2.2 linfo.sLim.toNat hw
        rw [hv.sLimEq, hv.backLimUnwritten] at hbw; cases hbw
    have hlimSlot : stBody.slots.getD linfo.sLim.toNat .unk = .init linfo.sLim := by
      simpa [UInt16.ofNat_toNat] using
        hinvB.unwrittenInit linfo.sLim.toNat (hv.sLimEq ▸ hv.sLimLt) hlimUnwr
    have hlatch := stepRotLatch_exec hcode hmLatch hsym hrelBody hpcBody hlimSlot
    refine Or.inr ⟨av, bv, m1, hrA, hrB, hstM, hstep0, ?_, ?_⟩
    · intro hlt1
      obtain ⟨kl, sBack, _, hrunL, hpcB, hstkB, hrcB, hrelB⟩ :=
        hlatch.1 (by simpa [hv.sIdxEq, hv.sLimEq] using hlt1)
      exact ⟨kb + kl, sBack, by omega, avm_run_compose hrunBody hrunL, hv.hdrEq ▸ hpcB,
        hstkB.trans hstkBody, hrcB.trans hrcBody, hv.sIdxEq ▸ hrelB⟩
    · intro hnlt1
      obtain ⟨kl, sExit, _, hrunL, hpcE, hstkE, hrcE, hrelE⟩ :=
        hlatch.2 (by simpa [hv.sIdxEq, hv.sLimEq] using hnlt1)
      exact ⟨kb + kl, sExit, by omega, avm_run_compose hrunBody hrunL, hv.exitEq ▸ hpcE,
        hstkE.trans hstkBody, hrcE.trans hrcBody, hv.sIdxEq ▸ hrelE⟩

private theorem rot_step_mem_eq {ns : Nat} {sIdx sCarry sOut : Slot} {op : CarryOp}
    {srcA srcB : LimbSrc} {s s' : AVM.State} {st : SymState} {av bv : UInt64} {m1 : Mem 64}
    (hrel : SymStateRel ns sIdx s.frame s.mem st s') (hst : st.stored = true)
    (hop : st.arithOp = some op) (hA : st.srcA? = some srcA) (hB : st.srcB? = some srcB)
    (hO : st.sOut? = some sOut) (hC : st.sCarry? = some sCarry)
    (hrA : readLimbMem64 s.mem srcA s.frame (AVM.frameGet s.frame sIdx) = some av)
    (hrB : readLimbMem64 s.mem srcB s.frame (AVM.frameGet s.frame sIdx) = some bv)
    (hstM : AVM.memStore s.mem 8 (limbAddr (AVM.frameGet s.frame sOut) (AVM.frameGet s.frame sIdx))
      (stepCarry op av bv (AVM.frameGet s.frame sCarry)).1 = some m1) : s'.mem = m1 := by
  obtain ⟨av2, bv2, m2, hrA2, hrB2, hstM2, hm⟩ := memAfterStore_desc hrel hst hop hA hB hO hC
  rw [hrA] at hrA2; rw [hrB] at hrB2
  have hc1 : av2 = av := (Option.some.inj hrA2).symm
  have hc2 : bv2 = bv := (Option.some.inj hrB2).symm
  rw [hc1, hc2, hstM] at hstM2; exact hm.trans (Option.some.inj hstM2).symm

private theorem limbKernel_rot_step {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {linfo : RotLatchInfo}
    {stBody stBack stExit : SymState} {desc : LimbKernelDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hmLatch : matchRotLatch? fn.entry.toNat slice hdr linfo.latchOff = some linfo)
    (heval : evalLoopBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepRotLatchSym fn.entry.toNat slice linfo stBody = some (stBack, stExit))
    (hv : ValidKernelRot fn.numSlots.toNat liveIn hdr linfo stBack stExit desc) :
    ∀ rem s,
      rem = (if AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
        then (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat
        else 0) →
      s.pc = fn.entry.toNat + desc.headerOff → s.frame.length = fn.numSlots.toNat →
      (execLimbKernelAVM desc fn.entry.toNat s = none →
        ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
      (∀ sExec, execLimbKernelAVM desc fn.entry.toNat s = some sExec →
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧ s'.stk = sExec.stk ∧
          s'.retCount = sExec.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  have hF := stepRotLatchSym_fields hsym
  have hExitOp := hF.2.arithOp.trans (hF.1.arithOp.symm.trans hv.opEq)
  have hExitSrcA := hF.2.srcA.trans (hF.1.srcA.symm.trans hv.srcAEq)
  have hExitSrcB := hF.2.srcB.trans (hF.1.srcB.symm.trans hv.srcBEq)
  have hExitSOut := hF.2.sOut.trans (hF.1.sOut.symm.trans hv.sOutEq)
  have hExitSCarry := hF.2.sCarry.trans (hF.1.sCarry.symm.trans hv.sCarryEq)
  intro rem
  induction rem with
  | zero =>
    intro s hrem hpc hlen
    have hnlt1 : ¬ (AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim) := by
      intro hlt1; have : (AVM.frameGet s.frame desc.sIdx + 1).toNat <
        (AVM.frameGet s.frame desc.sLim).toNat := hlt1; simp only [hlt1, ↓reduceIte] at hrem; omega
    rcases limbKernel_rot_body_step hcode hmLatch heval hsym hv hpc hlen with
        ⟨hstNone, kt, htrapRun⟩ | ⟨av, bv, m1, hrA, hrB, hstM, hstep0, _, hExitCase⟩
    · refine ⟨fun _ => ⟨kt, htrapRun⟩, fun _ hexec => ?_⟩
      unfold execLimbKernelAVM at hexec; simp only [hv.rotEq, ↓reduceIte, hstNone] at hexec
      cases hexec
    · obtain ⟨kE, sExit, hkPos, hrunE, hpcE, hstkE, hrcE, hrelE⟩ := hExitCase hnlt1
      have hmemExit := rot_step_mem_eq hrelE hv.exitStored hExitOp hExitSrcA hExitSrcB
        hExitSOut hExitSCarry hrA hrB hstM
      constructor
      · intro hnone; unfold execLimbKernelAVM at hnone; simp [hv.rotEq, hstep0, hnlt1] at hnone
      · intro sExec hexec; unfold execLimbKernelAVM at hexec
        simp only [hv.rotEq, ↓reduceIte, hstep0, hnlt1, Option.some.injEq] at hexec; subst hexec
        have hagExit := frameAgree_frameSet2_right hv.nsBound hv.sIdxNeCarry hv.sIdxLt hv.sCarryLt
          hlen hrelE.fLen hv.exitLiveSz
          (fun hvL => hv.exitNextIdxOrDead.elim (fun hNx => by
            obtain ⟨_, _, hev, hfg⟩ := symVal_get_eq hrelE hNx (by simp)
            simp only [evalSymVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hev
            exact hfg.trans hev.symm) (fun hD => by rw [hD] at hvL; cases hvL))
          (fun hvL => hv.exitCarryHiOrDead.elim (fun hCH => by
            obtain ⟨_, _, hev, hfg⟩ := symVal_get_eq hrelE hCH (by simp)
            simp only [evalSymVal, hExitOp, hExitSrcA, hExitSrcB, hExitSCarry, hrA, hrB,
              Option.some.injEq] at hev
            exact hfg.trans hev.symm) (fun hD => by rw [hD] at hvL; cases hvL))
          (fun v hvLt hvI hvC hvL => by
            rcases hv.exitWrittenLiveOk v hvLt with hF | hI | hC | hD
            · exact (unwritten_frame_eq hrelE hv.nsBound hvLt hF).symm
            · exact absurd hI hvI
            · exact absurd hC hvC
            · rw [hvL] at hD; cases hD)
        exact ⟨kE, sExit, hkPos, hrunE, hpcE, hmemExit, hstkE, hrcE, hagExit⟩
  | succ kRem ih =>
    intro s hrem hpc hlen
    have hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim :=
      Classical.byContradiction fun hnlt => by simp [hnlt] at hrem
    let i1 := AVM.frameGet s.frame desc.sIdx + 1
    rcases limbKernel_rot_body_step hcode hmLatch heval hsym hv hpc hlen with
        ⟨hstNone, kt, htrapRun⟩ | ⟨av, bv, m1, hrA, hrB, hstM, hstep0, hBackCase, _⟩
    · refine ⟨fun _ => ⟨kt, htrapRun⟩, fun _ hexec => ?_⟩
      unfold execLimbKernelAVM at hexec; simp only [hv.rotEq, ↓reduceIte, hstNone] at hexec
      cases hexec
    · obtain ⟨kB, sBack, _, hrunB, hpcB, hstkB, hrcB, hrelB⟩ := hBackCase hlt1
      have hm1Eq2 := rot_step_mem_eq hrelB hv.backStored hv.opEq hv.srcAEq hv.srcBEq
        hv.sOutEq hv.sCarryEq hrA hrB hstM
      have hbIdx : AVM.frameGet sBack.frame desc.sIdx = i1 := by
        obtain ⟨_, _, hev, hfg⟩ := symVal_get_eq hrelB hv.backNextIdx (by simp)
        simp only [evalSymVal, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hev
        exact hfg.trans hev.symm
      have hbCarry : AVM.frameGet sBack.frame desc.sCarry =
          (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).2 := by
        obtain ⟨_, _, hev, hfg⟩ := symVal_get_eq hrelB hv.backCarryHi (by simp)
        simp only [evalSymVal, hv.opEq, hv.srcAEq, hv.srcBEq, hv.sCarryEq, hrA, hrB,
          Option.some.injEq] at hev
        exact hfg.trans hev.symm
      have hbLim : AVM.frameGet sBack.frame desc.sLim = AVM.frameGet s.frame desc.sLim :=
        unwritten_frame_eq hrelB hv.nsBound hv.sLimLt hv.backLimUnwritten
      have hbOut : AVM.frameGet sBack.frame desc.sOut = AVM.frameGet s.frame desc.sOut :=
        unwritten_frame_eq hrelB hv.nsBound hv.sOutLt hv.backOutUnwritten
      have hremB : kRem = (if AVM.frameGet sBack.frame desc.sIdx + 1 <
          AVM.frameGet sBack.frame desc.sLim then (AVM.frameGet sBack.frame desc.sLim).toNat -
          (AVM.frameGet sBack.frame desc.sIdx + 1).toNat else 0) := by
        rw [hbIdx, hbLim]
        have hi1Lim : i1.toNat < (AVM.frameGet s.frame desc.sLim).toNat := hlt1
        have hlimB := (AVM.frameGet s.frame desc.sLim).toNat_lt
        have hinc : (i1 + 1).toNat = i1.toNat + 1 := by
          rw [UInt64.toNat_add i1 1, show (1 : UInt64).toNat = 1 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        have hSub : (AVM.frameGet s.frame desc.sLim).toNat - i1.toNat = kRem + 1 := by
          simpa [hlt1, i1] using hrem.symm
        split
        · rename_i hlt2; have : (i1 + 1).toNat < (AVM.frameGet s.frame desc.sLim).toNat := hlt2
          rw [hinc]; omega
        · rename_i hlt2; have : ¬ (i1 + 1).toNat < (AVM.frameGet s.frame desc.sLim).toNat := hlt2
          omega
      have hAgreeOther : ∀ v, v < fn.numSlots.toNat → v ≠ desc.sIdx.toNat →
          v ≠ desc.sCarry.toNat → (liveIn.getD desc.exitOff #[]).getD v false = true →
          sBack.frame.getD v 0 = s.frame.getD v 0 := fun v hvLt hvI hvC hvEx => by
        rcases hv.backWrittenLiveOk v hvLt with hF | hI | hC | ⟨_, hDead⟩
        · exact unwritten_frame_eq hrelB hv.nsBound hvLt hF
        · exact absurd hI hvI
        · exact absurd hC hvC
        · rw [hvEx] at hDead; cases hDead
      have hUnf := execLimbKernelAVM_rot_unfold_step (fnEntry := fn.entry.toNat) hv.rotEq hv.nsBound
        hstep0 hlt1 (AVM.frameGet s.frame desc.sLim).toNat_lt hv.sIdxNeCarry hv.sIdxLt hv.sCarryLt
        hlen hrelB.fLen hv.exitLiveSz hbIdx hbCarry hbLim hbOut
        (readLimbMem64_congr_srcInv hrelB hv.nsBound hv.backSrcAInv)
        (readLimbMem64_congr_srcInv hrelB hv.nsBound hv.backSrcBInv)
        hm1Eq2 hstkB hrcB hAgreeOther
      obtain ⟨ihNone, ihSome⟩ := ih sBack hremB hpcB hrelB.fLen
      constructor
      · intro hnone; obtain ⟨k2, hk2⟩ := ihNone (hUnf.1.mp hnone)
        exact ⟨kB + k2, avm_run_compose_trap hrunB hk2⟩
      · intro sExec hexec
        obtain ⟨sExecB, hexecB, hpcE, hmemE, hstkE, hrcE, hagE⟩ := hUnf.2 sExec hexec
        obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := ihSome sExecB hexecB
        exact ⟨kB + k2, s', by omega, avm_run_compose hrunB hrun2, hpc2.trans hpcE,
          hmem2.trans hmemE, hstk2.trans hstkE, hrc2.trans hrcE, frameAgree_trans hagE hag2⟩

private theorem checkLimbKernelAt_cases {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc}
    (hcheck : checkLimbKernelAt fns fn slice liveIn hdr = some desc) :
    (∃ hinfo stF,
      matchHeader? fn.entry.toNat slice hdr = some hinfo ∧
      evalLoopBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initSymState fn.numSlots.toNat hinfo.hCmp?) = some stF ∧
      ValidKernel fn.numSlots.toNat liveIn hdr hinfo stF desc) ∨
    (∃ linfo stBody stBack stExit,
      matchRotLatch? fn.entry.toNat slice hdr linfo.latchOff = some linfo ∧
      evalLoopBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
        (initSymState fn.numSlots.toNat none) = some stBody ∧
      stepRotLatchSym fn.entry.toNat slice linfo stBody = some (stBack, stExit) ∧
      ValidKernelRot fn.numSlots.toNat liveIn hdr linfo stBack stExit desc) := by
  unfold checkLimbKernelAt at hcheck
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · simp [hpre] at hcheck
  · have hpreF := Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hcheck
    split at hcheck
    · rename_i d0 hunrot; simp only [Option.some.injEq] at hcheck; subst hcheck
      cases hm : matchHeader? fn.entry.toNat slice hdr with
      | none => simp [hm] at hunrot | some hinfo =>
      simp only [hm] at hunrot
      cases hev : evalLoopBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size
          hinfo.bodyOff (initSymState fn.numSlots.toNat hinfo.hCmp?) with
      | none => simp [hev] at hunrot | some stF =>
      simp only [hev] at hunrot
      exact Or.inl ⟨hinfo, stF, (by first | rfl | exact hm), (by first | rfl | exact hev),
        validateLimbResult_props hunrot⟩
    · cases hf : findRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
      | none => simp [hf] at hcheck | some linfo =>
      simp only [hf] at hcheck
      cases hev : evalLoopBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size
          hdr (initSymState fn.numSlots.toNat none) with
      | none => simp [hev] at hcheck | some stBody =>
      simp only [hev] at hcheck
      cases hsym : stepRotLatchSym fn.entry.toNat slice linfo stBody with
      | none => simp [hsym] at hcheck | some pair =>
      obtain ⟨stBack, stExit⟩ := pair; simp only [hsym] at hcheck
      exact Or.inr ⟨linfo, stBody, stBack, stExit,
        findRotLatchAux_sound (slice.size - hdr) hdr linfo hf,
        hev, hsym, validateLimbResultRot_props hcheck⟩

/-- Soundness of `checkLimbKernelAt` relative to `AVM.run` and `execLimbKernelAVM`.
Supports both top-tested unrotated loops and bottom-tested rotated loops:
either both trap, or `execLimbKernelAVM` lands at `desc.exitOff` with identical `mem`,
`stk`, `retCount`, and `FrameAgree` on live exit slots `liveIn[desc.exitOff]`. -/
public theorem checkLimbKernelAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hcheck : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat) :
    (execLimbKernelAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbKernelAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧ s'.stk = sExec.stk ∧
        s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    fun _ hk => extractSlice_get?_eq (fn_code_props hwf hfn).2.1 hslice hk
  rcases checkLimbKernelAt_cases hcheck with
      ⟨_, _, hm, hev, hv⟩ | ⟨_, _, _, _, hmL, hev, hsym, hv⟩
  · exact limbKernel_loop_equiv hcode hm hev hv
      ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat)
      s hpc hlen rfl
  · exact limbKernel_rot_step hcode hmL hev hsym hv _ s rfl hpc hlen

/-- Exact `n`-iteration equivalence between `execLimbKernelAVM` and `AVM.run` for any validated
`LimbKernelDesc` (explicitly parameterizing `n := (lim.toNat - i0.toNat)`). -/
public theorem limbKernel_n_iter_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hcheck : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    {n : Nat}
    (_hn : n = (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat) :
    (execLimbKernelAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbKernelAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧ s'.stk = sExec.stk ∧
        s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) :=
  checkLimbKernelAt_sound hwf hfn hslice hcheck hpc hlen

/-! ## 7. Concrete Fast-Path Refinement Theorems -/

private theorem frameSet2_eq_of_get {f sExecFrame : List UInt64} {sIdx sCarry : Slot}
    {i0 c0 i' c' : UInt64} (hshape : sExecFrame = AVM.frameSet (AVM.frameSet f sIdx i0) sCarry c0)
    (hne : sIdx ≠ sCarry) (hiLen : sIdx.toNat < f.length) (hcLen : sCarry.toNat < f.length)
    (hi : AVM.frameGet sExecFrame sIdx = i') (hc : AVM.frameGet sExecFrame sCarry = c') :
    AVM.frameSet (AVM.frameSet f sIdx i') sCarry c' = sExecFrame := by
  subst hshape
  have hiE : i' = i0 := by
    rw [← hi, frameGet_frameSet_other _ _ hne.symm]; exact frameGet_frameSet_same _ _ _ hiLen
  have hcE : c' = c0 := by
    rw [← hc]; exact frameGet_frameSet_same _ _ _ (by simp [AVM.frameSet, hcLen])
  simp [hiE, hcE]

private theorem execLimbKernelAVM_props {desc : LimbKernelDesc} {fnEntry : Nat}
    {s sExec : AVM.State} (hexec : execLimbKernelAVM desc fnEntry s = some sExec) :
    sExec.stk = s.stk ∧ sExec.retCount = s.retCount ∧
    (desc.isRotated = true → ∃ i0 c0,
      sExec.frame = AVM.frameSet (AVM.frameSet s.frame desc.sIdx i0) desc.sCarry c0) ∧
    (desc.isRotated = false →
      (AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim → ∃ i0 c0,
        sExec.frame = AVM.frameSet (AVM.frameSet s.frame desc.sIdx i0) desc.sCarry c0) ∧
      (¬ AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim →
        sExec.frame = s.frame)) := by
  unfold execLimbKernelAVM at hexec
  by_cases hrot : desc.isRotated = true
  · simp only [hrot, ↓reduceIte] at hexec
    cases hs : stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => simp [hs] at hexec | some p =>
    simp only [hs] at hexec
    by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
    · simp only [hlt1, ↓reduceIte] at hexec
      cases hl : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
          (AVM.frameGet s.frame desc.sLim) ((AVM.frameGet s.frame desc.sLim).toNat -
            (AVM.frameGet s.frame desc.sIdx + 1).toNat)
          (AVM.frameGet s.frame desc.sIdx + 1) p.1 p.2 with
      | none => rw [hl] at hexec; cases hexec | some _ =>
      rw [hl] at hexec; cases hexec
      exact ⟨rfl, rfl, fun _ => ⟨_, _, rfl⟩, fun hf => by rw [hrot] at hf; cases hf⟩
    · simp only [hlt1, ↓reduceIte] at hexec; cases hexec
      exact ⟨rfl, rfl, fun _ => ⟨_, _, rfl⟩, fun hf => by rw [hrot] at hf; cases hf⟩
  · have hrotF : desc.isRotated = false := Bool.eq_false_iff.mpr hrot
    simp only [hrotF, Bool.false_eq_true, ↓reduceIte] at hexec
    by_cases hlt : AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim
    · simp only [hlt, ↓reduceIte] at hexec
      cases hl : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
          (AVM.frameGet s.frame desc.sLim)
          ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat)
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => rw [hl] at hexec; cases hexec | some _ =>
      rw [hl] at hexec; cases hexec
      exact ⟨rfl, rfl, fun ht => absurd ht hrot,
        fun _ => ⟨fun _ => ⟨_, _, rfl⟩, fun hn => absurd hlt hn⟩⟩
    · simp only [hlt, ↓reduceIte] at hexec; cases hexec
      exact ⟨rfl, rfl, fun ht => absurd ht hrot, fun _ => ⟨fun h => absurd h hlt, fun _ => rfl⟩⟩

/-- Universal refinement for `execLimbKernelFrame` against `execLimbKernelAVM`
(covering both unrotated and rotated descriptors). -/
public theorem execLimbKernelFrame_refines_execAVM {desc : LimbKernelDesc} {fnEntry : Nat}
    {s : AVM.State} {mem : ByteArray} {f' : List UInt64} {mem' : ByteArray} {sExec : AVM.State}
    (hsIdxNe : desc.sIdx ≠ desc.sCarry) (hsCarryLen : desc.sCarry.toNat < s.frame.length)
    (hsIdxLen : desc.sIdx.toNat < s.frame.length) (href : MemRefines mem s.mem)
    (hframe : execLimbKernelFrame desc s.frame mem = some (f', mem'))
    (hexec : execLimbKernelAVM desc fnEntry s = some sExec) :
    f' = sExec.frame ∧ MemRefines mem' sExec.mem ∧ mem'.size = mem.size := by
  have hp := execLimbKernelAVM_props hexec; unfold execLimbKernelFrame at hframe
  by_cases hrot : desc.isRotated = true
  · simp only [hrot, ↓reduceIte] at hframe
    cases hrun : runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
        (AVM.frameGet s.frame desc.sCarry) (AVM.frameGet s.frame desc.srcA.ptrSlot)
        (AVM.frameGet s.frame desc.srcA.lenSlot) (AVM.frameGet s.frame desc.srcB.ptrSlot)
        (AVM.frameGet s.frame desc.srcB.lenSlot) (AVM.frameGet s.frame desc.sOut) mem with
    | none => simp [hrun] at hframe | some t =>
    rcases t with ⟨i', c', m'⟩; simp only [hrun, Option.some.injEq, Prod.mk.injEq] at hframe
    rcases hframe with ⟨rfl, rfl⟩
    have hR := runLimbKernelRot_refines_execAVM hrot hsIdxNe hsCarryLen hsIdxLen href hrun hexec
    obtain ⟨_, _, hsh⟩ := hp.2.2.1 hrot
    exact ⟨frameSet2_eq_of_get hsh hsIdxNe hsIdxLen hsCarryLen hR.1 hR.2.1, hR.2.2.1, hR.2.2.2⟩
  · have hrotF : desc.isRotated = false := Bool.eq_false_iff.mpr hrot
    simp only [hrotF, Bool.false_eq_true, ↓reduceIte] at hframe
    cases hrun : runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
        (AVM.frameGet s.frame desc.sCarry) (AVM.frameGet s.frame desc.srcA.ptrSlot)
        (AVM.frameGet s.frame desc.srcA.lenSlot) (AVM.frameGet s.frame desc.srcB.ptrSlot)
        (AVM.frameGet s.frame desc.srcB.lenSlot) (AVM.frameGet s.frame desc.sOut) mem with
    | none => simp [hrun] at hframe | some t =>
    rcases t with ⟨i', c', m'⟩; simp only [hrun] at hframe
    have hR := runLimbKernelRaw_refines_execAVM hrotF hsIdxNe hsCarryLen hsIdxLen href hrun hexec
    by_cases hlt : AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hframe
      rcases hframe with ⟨rfl, rfl⟩; obtain ⟨_, _, hsh⟩ := (hp.2.2.2 hrotF).1 hlt
      exact ⟨frameSet2_eq_of_get hsh hsIdxNe hsIdxLen hsCarryLen hR.1 hR.2.1, hR.2.2.1, hR.2.2.2⟩
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hframe
      rcases hframe with ⟨rfl, rfl⟩; exact ⟨((hp.2.2.2 hrotF).2 hlt).symm, hR.2.2.1, hR.2.2.2⟩

private theorem checkLimbKernelAt_slot_bounds {fns : Array FnInfo} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc}
    (hcheck : checkLimbKernelAt fns fn slice liveIn hdr = some desc) :
    desc.sIdx ≠ desc.sCarry ∧ desc.sCarry.toNat < fn.numSlots.toNat ∧
      desc.sIdx.toNat < fn.numSlots.toNat := by
  rcases checkLimbKernelAt_cases hcheck with ⟨_, _, _, _, hv⟩ | ⟨_, _, _, _, _, _, _, hv⟩
  · exact ⟨hv.sIdxNeCarry, hv.sCarryLt, hv.sIdxLt⟩
  · exact ⟨hv.sIdxNeCarry, hv.sCarryLt, hv.sIdxLt⟩

private theorem limbKernel_raw_concrete_aux {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s sExec : AVM.State}
    {mem mem' : ByteArray} {i' c' : UInt64} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hcheck : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (hexec : execLimbKernelAVM desc fn.entry.toNat s = some sExec)
    (hrefExec : AVM.frameGet sExec.frame desc.sIdx = i' ∧
      AVM.frameGet sExec.frame desc.sCarry = c' ∧
      MemRefines mem' sExec.mem ∧ mem'.size = mem.size) :
    ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧ s'.pc = sExec.pc ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ MemRefines mem' s'.mem ∧ mem'.size = mem.size ∧
      AVM.frameGet sExec.frame desc.sIdx = i' ∧ AVM.frameGet sExec.frame desc.sCarry = c' ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame := by
  obtain ⟨k, s', hkPos, hrun, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkLimbKernelAt_sound hwf hfn hslice hcheck hpc hlen).2 sExec hexec
  have hexecSR := execLimbKernelAVM_props hexec
  exact ⟨k, s', hkPos, hrun, hpc', hstk'.trans hexecSR.1, hrc'.trans hexecSR.2.1,
    hmem' ▸ hrefExec.2.2.1, hrefExec.2.2.2, hrefExec.1, hrefExec.2.1, hag⟩

/-- Concrete end-to-end equivalence connecting zero-check `runLimbKernelRaw` over `ByteArray`
`mem` to `AVM.run` over an unrotated recognized loop in `P`. -/
public theorem limbKernel_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s sExec : AVM.State}
    {mem mem' : ByteArray} {i' c' : UInt64} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hcheck : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hrot : desc.isRotated = false) (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat) (href : MemRefines mem s.mem)
    (hraw : runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) (AVM.frameGet s.frame desc.sCarry)
      (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
      (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
      (AVM.frameGet s.frame desc.sOut) mem = some (i', c', mem'))
    (hexec : execLimbKernelAVM desc fn.entry.toNat s = some sExec) :
    ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧ s'.pc = sExec.pc ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ MemRefines mem' s'.mem ∧ mem'.size = mem.size ∧
      AVM.frameGet sExec.frame desc.sIdx = i' ∧ AVM.frameGet sExec.frame desc.sCarry = c' ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame := by
  have hb := checkLimbKernelAt_slot_bounds hcheck
  exact limbKernel_raw_concrete_aux hwf hfn hslice hcheck hpc hlen hexec
    (runLimbKernelRaw_refines_execAVM hrot hb.1 (by rw [hlen]; exact hb.2.1)
      (by rw [hlen]; exact hb.2.2) href hraw hexec)

/-- Concrete end-to-end equivalence connecting zero-check `runLimbKernelRot` over `ByteArray`
`mem` to `AVM.run` over a bottom-tested rotated recognized loop in `P`. -/
public theorem limbKernel_rot_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s sExec : AVM.State}
    {mem mem' : ByteArray} {i' c' : UInt64} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hcheck : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hrot : desc.isRotated = true) (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat) (href : MemRefines mem s.mem)
    (hraw : runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sLim) (AVM.frameGet s.frame desc.sCarry)
      (AVM.frameGet s.frame desc.srcA.ptrSlot) (AVM.frameGet s.frame desc.srcA.lenSlot)
      (AVM.frameGet s.frame desc.srcB.ptrSlot) (AVM.frameGet s.frame desc.srcB.lenSlot)
      (AVM.frameGet s.frame desc.sOut) mem = some (i', c', mem'))
    (hexec : execLimbKernelAVM desc fn.entry.toNat s = some sExec) :
    ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧ s'.pc = sExec.pc ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ MemRefines mem' s'.mem ∧ mem'.size = mem.size ∧
      AVM.frameGet sExec.frame desc.sIdx = i' ∧ AVM.frameGet sExec.frame desc.sCarry = c' ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame := by
  have hb := checkLimbKernelAt_slot_bounds hcheck
  exact limbKernel_raw_concrete_aux hwf hfn hslice hcheck hpc hlen hexec
    (runLimbKernelRot_refines_execAVM hrot hb.1 (by rw [hlen]; exact hb.2.1)
      (by rw [hlen]; exact hb.2.2) href hraw hexec)

/-- Universal concrete end-to-end equivalence connecting `execLimbKernelFrame` over `ByteArray`
`mem` to `AVM.run` for any validated `LimbKernelDesc` (rotated or unrotated). -/
public theorem limbKernel_frame_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s sExec : AVM.State}
    {mem mem' : ByteArray} {f' : List UInt64} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hcheck : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem) (hframe : execLimbKernelFrame desc s.frame mem = some (f', mem'))
    (hexec : execLimbKernelAVM desc fn.entry.toNat s = some sExec) :
    ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧ s'.pc = sExec.pc ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧ MemRefines mem' s'.mem ∧ mem'.size = mem.size ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) f' s'.frame := by
  have hb := checkLimbKernelAt_slot_bounds hcheck
  have hrefExec := execLimbKernelFrame_refines_execAVM hb.1
    (by rw [hlen]; exact hb.2.1) (by rw [hlen]; exact hb.2.2) href hframe hexec
  obtain ⟨k, s', hkPos, hrun, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkLimbKernelAt_sound hwf hfn hslice hcheck hpc hlen).2 sExec hexec
  have hexecSR := execLimbKernelAVM_props hexec
  exact ⟨k, s', hkPos, hrun, hpc', hstk'.trans hexecSR.1, hrc'.trans hexecSR.2.1,
    hmem' ▸ hrefExec.2.1, hrefExec.2.2, hrefExec.1 ▸ hag⟩

end LeanQbe.T.FastInterp