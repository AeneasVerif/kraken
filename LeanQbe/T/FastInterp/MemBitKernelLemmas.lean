/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemBitKernel
public import LeanQbe.T.FastInterp.MemKernelLemmas
public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
import LeanQbe.T.FastInterp.MemBitKernelBase
import LeanQbe.T.FastInterp.MemBitKernelStepLemmas

/-!
# End-to-End Soundness Proofs for `MemBitKernel`

Shard 3 of the `MemBitKernel` soundness proof: multi-step body execution, factored header/latch
execution, validator unpacking, unified loop-core induction (covering `memcpy`, `bitUnary`,
`bitBinary`, and early-exit `bitScan`), and Wave-2 public soundness theorems.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

/-! ## 1. Public Slot-Bounds Predicate -/

@[expose] public section

/-- All frame slots read by an `InvExpr` are `< ns`. -/
def invExprSlotsInBounds (ns : Nat) : InvExpr → Prop
  | .slot s => s.toNat < ns
  | .const _ => True
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprSlotsInBounds ns e
  | .load8 sPtr _ => sPtr.toNat < ns

/-- All frame slots read by a `BitAddrSpec` are `< ns`. -/
def bitAddrSlotsInBounds (ns : Nat) (a : BitAddrSpec) : Prop :=
  invExprSlotsInBounds ns a.base ∧ ∀ e, a.off? = some e → invExprSlotsInBounds ns e

/-- Slot-bounds predicate for `MemBitKernelDesc` (matching `MemDescSlotsInBounds`). -/
def MemBitDescSlotsInBounds (ns : Nat) (d : MemBitKernelDesc) : Prop :=
  d.sIdx.toNat < ns ∧
  (∀ sL, d.lim = .slot sL → sL.toNat < ns) ∧
  (∀ dst, d.dst? = some dst → bitAddrSlotsInBounds ns dst) ∧
  match d.op with
  | .memcpy src => bitAddrSlotsInBounds ns src
  | .bitUnary _ src mask => bitAddrSlotsInBounds ns src ∧ invExprSlotsInBounds ns mask
  | .bitBinary _ srcA srcB => bitAddrSlotsInBounds ns srcA ∧ bitAddrSlotsInBounds ns srcB
  | .bitScan _ arr arg _ => bitAddrSlotsInBounds ns arr ∧ invExprSlotsInBounds ns arg

end

/-! ## 2. Multi-Step Body & Factored Header/Latch Execution -/

private theorem evalBitBody_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {stopOff : Nat} {stopAtExact : Bool}
    {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size} {stEnd : BitSymState}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hstopLt : stopOff < slice.size)
    (hinvLdOk : ∀ sP disp, (sP, disp) ∈ stEnd.invLoads →
      (evalInvD hi0 mem0 hmem0 (.load8 sP disp)).isSome = true)
    (helemLdOk : ∀ wL srcL a, (wL, srcL) ∈ stEnd.elemLoads →
      evalBitAddrD wL srcL hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem0.size)
    (hdstOk : ∀ w dst op a, stEnd.stored = true →
      stEnd.width? = some w → stEnd.dstAddr? = some dst → stEnd.op? = some op →
      evalBitAddrD w dst hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem0.size) :
    ∀ (fuel cur : Nat) (st : BitSymState) (pc : USize) (hi mem : ByteArray),
      evalBitBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stEnd →
      pc.toNat = fn.entry.toNat + cur →
      BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem →
      (stopAtExact = false →
        BitBodyOutcome P ns fn.entry.toNat sIdx stopOff hi0 mem0 hmem0 stEnd pc hi mem) ∧
      (stopAtExact = true →
        (cur = stopOff ∧ st = stEnd ∧ BitSymInv ns sIdx hi0 mem0 hmem0 stEnd hi mem) ∨
        BitBodyOutcome P ns fn.entry.toNat sIdx stopOff hi0 mem0 hmem0 stEnd pc hi mem) := by
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [evalBitBody] at h
  | succ f ih =>
    intro cur st pc hi mem heval hpc hinv
    unfold evalBitBody at heval
    by_cases hstop : (stopAtExact && cur == stopOff) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at heval; subst heval
      simp only [Bool.and_eq_true, beq_iff_eq] at hstop
      exact ⟨fun hf => absurd hstop.1 (by simp [hf]), fun _ => Or.inl ⟨hstop.2, rfl, hinv⟩⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases hgt : (stopAtExact && stopOff < cur) = true
      · simp [hgt] at heval
      simp only [hgt, Bool.false_eq_true, ↓reduceIte] at heval
      split at heval
      · cases heval
      · rename_i tgtPc hget
        have hcurLt : cur < slice.size :=
          Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hget
        obtain ⟨hpcLt, hcode⟩ := bCode_at_pc hbound hslice hget hpc
        by_cases hj : (!stopAtExact && fn.entry.toNat ≤ tgtPc.toNat &&
            tgtPc.toNat - fn.entry.toNat == stopOff) = true
        rotate_left; simp [hj] at heval
        simp only [hj, ↓reduceIte, Option.some.injEq] at heval; subst heval
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hj
        have hsJmp : BitSteps P pc hi mem tgtPc.toUSize hi mem :=
          .one hpcLt (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcode rfl trivial rfl
        exact ⟨fun _ => Or.inl ⟨tgtPc.toUSize, hi, mem,
            by rw [UInt32.toNat_toUSize]; omega, hsJmp, hinv⟩,
          fun ht => absurd hj.1.1 (by simp [ht])⟩
      · rename_i ins _ hget
        have hcurLt : cur < slice.size :=
          Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hget
        obtain ⟨hpcLt, hcode⟩ := bCode_at_pc hbound hslice hget hpc
        cases hst1 : stepBitSym fn.entry.toNat slice.size sIdx st ins with
        | none => rw [hst1] at heval; cases heval
        | some st1 =>
          rw [hst1] at heval
          have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
          have hf1 : st.stored = true → st.scanned = false := fun h => (hinv.memInv.2 h).1
          have hf2 : st.scanned = true → st.stored = false ∧ st.dstAddr? = none := fun h => by
            obtain ⟨hsf, _, _, _, _, _, _, _, _, _, _, hdn, _⟩ := hinv.scanInv h; exact ⟨hsf, hdn⟩
          obtain ⟨s1, s2, s3, f1', f2', _, _, _, _, _, _⟩ := stepBitSym_trace hszSt hf1 hf2 hst1
          obtain ⟨_, _, _, _, _, _, _, el2, il2, stM2, scM2⟩ :=
            evalBitBody_trace ⟨s1, s2, s3⟩ f1' f2' heval
          have hstepRes := stepBitSym_exec (fn := fn) (slice := slice) hns hhi0 hpcLt hcode hinv
            hst1 (fun sP disp hx => hinvLdOk sP disp (il2 _ hx))
            (fun wL srcL a hx hAE => helemLdOk wL srcL a (el2 _ hx) hAE)
            (fun w dst op a _ hst1T hw1 hda1 hop1 hAE => by
              obtain ⟨hstE, _, hwE, hdaE, hopE⟩ := stM2 hst1T
              exact hdstOk w dst op a hstE (hwE.trans hw1) (hdaE.trans hda1) (hopE.trans hop1) hAE)
          rcases hstepRes with ⟨hi1, mem1, hs1, hinv1⟩ |
            ⟨hsc1, _, w, pred, arr, arg, fOff, a, v, argVal, pcF, hw1, hop1, hAE, hargE, hvLd,
             hprT, hpcF, hsF, hpreF⟩
          · have hpc1Lt : pc.toNat + 1 < P.code.size := by
              have hnext : cur + 1 < slice.size ∨ (stopAtExact = true ∧ cur + 1 = stopOff) := by
                cases f with
                | zero => simp [evalBitBody] at heval
                | succ f' =>
                  unfold evalBitBody at heval
                  by_cases h1 : (stopAtExact && cur + 1 == stopOff) = true
                  · simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact Or.inr h1
                  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval
                    split at heval; · cases heval
                    cases hg1 : slice[cur + 1]? with
                    | none => rw [hg1] at heval; cases heval
                    | some _ =>
                      exact Or.inl (Nat.lt_of_not_ge fun h => by
                        simp [Array.getElem?_eq_none h] at hg1)
              rcases hnext with hlt | ⟨_, heq⟩ <;> omega
            have hpc1E : (pc + 1).toNat = fn.entry.toNat + (cur + 1) := by
              rw [bPc_add1_toNat hwf hpc1Lt, hpc]; omega
            have hrec := ih (cur + 1) st1 (pc + 1) hi1 mem1 heval hpc1E hinv1
            refine ⟨fun hf => ?_, fun ht => ?_⟩
            · rcases hrec.1 hf with ⟨pc', hi', mem', hpc', hsR, hinv'⟩ |
                ⟨a1, a2, w, pred, arr, arg, fOff, a, v, argVal, pcF, hiF, h1, h2, h3, h4, h5, h6,
                 h7, hsF, hszF, hpreF⟩
              · exact Or.inl ⟨pc', hi', mem', hpc', .trans hs1 hsR, hinv'⟩
              · exact Or.inr ⟨a1, a2, w, pred, arr, arg, fOff, a, v, argVal, pcF, hiF,
                  h1, h2, h3, h4, h5, h6, h7, .trans hs1 hsF, hszF, hpreF⟩
            · rcases hrec.2 ht with ⟨hcurE, hstE, hinvE⟩ |
                (⟨pc', hi', mem', hpc', hsR, hinv'⟩ |
                 ⟨a1, a2, w, pred, arr, arg, fOff, a, v, argVal, pcF, hiF, h1, h2, h3, h4, h5, h6,
                  h7, hsF, hszF, hpreF⟩)
              · exact Or.inr (Or.inl ⟨pc + 1, hi1, mem1, by omega, hs1, hstE ▸ hinvE⟩)
              · exact Or.inr (Or.inl ⟨pc', hi', mem', hpc', .trans hs1 hsR, hinv'⟩)
              · exact Or.inr (Or.inr ⟨a1, a2, w, pred, arr, arg, fOff, a, v, argVal, pcF, hiF,
                  h1, h2, h3, h4, h5, h6, h7, .trans hs1 hsF, hszF, hpreF⟩)
          · obtain ⟨hscE, hstEF, hwE, _, hopE, hpreE⟩ := scM2 hsc1
            have hout : BitBodyOutcome P ns fn.entry.toNat sIdx stopOff hi0 mem0 hmem0
                stEnd pc hi mem :=
              Or.inr ⟨hscE, hstEF, w, pred, arr, arg, fOff, a, v, argVal, pcF, hi,
                hwE.trans hw1, hopE.trans hop1, hAE, hargE, hvLd, hprT, hpcF, hsF, hinv.hiSz,
                fun s hs hu => hpreF s hs (hpreE ▸ hu)⟩
            exact ⟨fun _ => hout, fun _ => Or.inr hout⟩

private theorem cmp_branch_exec_bit {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {o : CmpCode} {hCmp sI : Slot} {lim : MemLim} {sh : UInt8}
    {isJz : Bool} {tgtPc : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (ho : o = 2 ∨ o = 3)
    (h0 : slice[off]? = some (match lim with
      | .slot sL => .cmp o hCmp sI sL sh | .imm v => .cmpI o hCmp sI v sh))
    (h1 : slice[off + 1]? = some (if isJz then .jeqI hCmp 0 tgtPc else .jnz hCmp tgtPc))
    (hOkC : hCmp.toNat < fn.numSlots.toNat) (hOkI : sI.toNat < fn.numSlots.toNat)
    (hOkL : ∀ sL, lim = .slot sL → sL.toNat < fn.numSlots.toNat)
    (htgt : fn.entry.toNat ≤ tgtPc.toNat) (hoff2 : off + 2 < slice.size)
    (hpc : pc.toNat = fn.entry.toNat + off) :
    ∃ pc' hi',
      pc'.toNat = fn.entry.toNat +
        (if loopCond (o == 3) (bGetSlotD hi sI) (evalBitLimD lim hi) then
          if isJz then off + 2 else tgtPc.toNat - fn.entry.toNat
        else if isJz then tgtPc.toNat - fn.entry.toNat else off + 2) ∧
      BitSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ hCmp → bGetSlotD hi' s = bGetSlotD hi s := by
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  obtain ⟨hpc0Lt, hc0⟩ := bCode_at_pc hbound hslice h0 hpc
  have hpc1E : (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
    rw [bPc_add1_toNat hwf (by omega), hpc]; omega
  obtain ⟨hpc1Lt, hc1⟩ := bCode_at_pc hbound hslice h1 hpc1E
  have hpc2E : (pc + 1 + 1).toNat = fn.entry.toNat + (off + 2) := by
    rw [bPc_add1_toNat hwf (by omega), hpc1E]; omega
  have hC := bSlotOk_of_lt hns hOkC; have hI := bSlotOk_of_lt hns hOkI
  let cv := (loopCond (o == 3) (bGetSlotD hi sI) (evalBitLimD lim hi)).toUInt64
  let hi1 := Frame.set hi hCmp cv hC hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hC1 : Frame.SlotOk hi1 hCmp := by unfold Frame.SlotOk; rw [hsz1]; exact hC
  have hs0 : BitSteps P pc hi mem (pc + 1) hi1 mem := by
    cases lim with
    | slot sL =>
      have hL := bSlotOk_of_lt hns (hOkL sL rfl)
      exact .one hpc0Lt hmem hhi hc0 rfl ⟨hC, hI, hL⟩ (by
        dsimp only [bVmStep0, VM.stepSafeAux, hi1, cv, evalBitLimD]
        rw [← bGetSlotD_eq hI hhi, ← bGetSlotD_eq hL hhi, bVmEvalCmp_ult_ule ho])
    | imm v =>
      exact .one hpc0Lt hmem hhi hc0 rfl ⟨hC, hI⟩ (by
        dsimp only [bVmStep0, VM.stepSafeAux, hi1, cv, evalBitLimD]
        rw [← bGetSlotD_eq hI hhi, bVmEvalCmp_ult_ule ho])
  have hcv1 : Frame.get hi1 hCmp hC1 hhi1 = cv := by
    rw [← bGetSlotD_eq hC1 hhi1]; dsimp only [hi1]; rw [bGetSlotD_set, bIte_eq]
  cases isJz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
  · refine ⟨if cv != 0 then tgtPc.toUSize else pc + 1 + 1, hi1, ?_,
      .trans hs0 (.one hpc1Lt hmem hhi1 hc1 rfl hC1 (by
        dsimp only [bVmStep0, VM.stepSafeAux]; rw [hcv1])), hsz1,
      fun s _ hne => by dsimp only [hi1]; rw [bGetSlotD_set, bIte_ne hne]⟩
    dsimp only [cv]
    by_cases hlc : loopCond (o == 3) (bGetSlotD hi sI) (evalBitLimD lim hi) = true
    · simp only [hlc, ↓reduceIte, show ((true.toUInt64) != 0) = true by decide]
      rw [UInt32.toNat_toUSize]; omega
    · simp only [Bool.not_eq_true] at hlc
      simp only [hlc, Bool.false_eq_true, ↓reduceIte,
        show ((false.toUInt64) != 0) = false by decide]
      exact hpc2E
  · refine ⟨if cv == 0 then tgtPc.toUSize else pc + 1 + 1, hi1, ?_,
      .trans hs0 (.one hpc1Lt hmem hhi1 hc1 rfl hC1 (by
        dsimp only [bVmStep0, VM.stepSafeAux]; rw [hcv1])), hsz1,
      fun s _ hne => by dsimp only [hi1]; rw [bGetSlotD_set, bIte_ne hne]⟩
    dsimp only [cv]
    by_cases hlc : loopCond (o == 3) (bGetSlotD hi sI) (evalBitLimD lim hi) = true
    · simp only [hlc, Bool.false_eq_true, ↓reduceIte,
        show ((true.toUInt64) == 0) = false by decide]
      exact hpc2E
    · simp only [Bool.not_eq_true] at hlc
      simp only [hlc, Bool.false_eq_true, ↓reduceIte,
        show ((false.toUInt64) == 0) = true by decide]
      rw [UInt32.toNat_toUSize]; omega

private theorem jcmp_step_bit {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {isUge : Bool} {a b : Slot} {tgtPc : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (h0 : slice[off]? = some (if isUge then .juge a b tgtPc else .jult a b tgtPc))
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (htgt : fn.entry.toNat ≤ tgtPc.toNat) (hoff1 : off + 1 < slice.size)
    (hpc : pc.toNat = fn.entry.toNat + off) :
    ∃ pc', pc'.toNat = fn.entry.toNat +
        (if (if isUge then bGetSlotD hi b ≤ bGetSlotD hi a
             else bGetSlotD hi a < bGetSlotD hi b)
         then tgtPc.toNat - fn.entry.toNat else off + 1) ∧
      BitSteps P pc hi mem pc' hi mem := by
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  obtain ⟨hpc0Lt, hc0⟩ := bCode_at_pc hbound hslice h0 hpc
  have hpc1E : (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
    rw [bPc_add1_toNat hwf (by omega), hpc]; omega
  have hA := bSlotOk_of_lt hns ha; have hB := bSlotOk_of_lt hns hb
  cases isUge <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
  · refine ⟨if Frame.get hi a hA hhi < Frame.get hi b hB hhi then tgtPc.toUSize else pc + 1, ?_,
      .one hpc0Lt hmem hhi hc0 rfl ⟨hA, hB⟩ rfl⟩
    rw [← bGetSlotD_eq hA hhi, ← bGetSlotD_eq hB hhi]
    split; · rw [UInt32.toNat_toUSize]; omega
    · exact hpc1E
  · refine ⟨if Frame.get hi b hB hhi ≤ Frame.get hi a hA hhi then tgtPc.toUSize else pc + 1, ?_,
      .one hpc0Lt hmem hhi hc0 rfl ⟨hA, hB⟩ rfl⟩
    rw [← bGetSlotD_eq hA hhi, ← bGetSlotD_eq hB hhi]
    split; · rw [UInt32.toNat_toUSize]; omega
    · exact hpc1E

private theorem matchMemHeaders?_exec_bit {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdr : Nat} {hinfo : MemHeaderInfo} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hmemL : hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr)
    (hsIdx : hinfo.sIdx.toNat < fn.numSlots.toNat)
    (hlim : ∀ sL, hinfo.lim = .slot sL → sL.toNat < fn.numSlots.toNat)
    (hcmp : ∀ hc, hinfo.hCmp? = some hc → hc.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + hdr) :
    hdr < slice.size ∧ hinfo.bodyOff < slice.size ∧ hinfo.exitOff < slice.size ∧
    ∃ pc' hi',
      pc'.toNat = fn.entry.toNat +
        (if loopCond hinfo.inclusive (bGetSlotD hi hinfo.sIdx) (evalBitLimD hinfo.lim hi) then
          hinfo.bodyOff else hinfo.exitOff) ∧
      BitSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      ∀ s : Slot, s.toNat < fn.numSlots.toNat → hinfo.hCmp? ≠ some s →
        bGetSlotD hi' s = bGetSlotD hi s := by
  unfold matchMemHeaders? at hmemL
  split at hmemL
  · rename_i a b tgtPc h0
    have hhdrLt : hdr < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hmemL; rotate_left; cases hmemL
    rename_i hc1; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc1
    dsimp only at hmemL; split at hmemL; rotate_left; cases hmemL
    rename_i hc2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    rcases List.mem_append.mp hmemL with hm1 | hm2
    · split at hm1; rotate_left; cases hm1
      rcases List.mem_singleton.mp hm1 with rfl
      obtain ⟨pc', hpc', hs⟩ := jcmp_step_bit (isUge := false) hwf hbound hslice hns hhi hmem h0
        hsIdx (hlim b rfl) hc1.1 hc2.2 hpc
      exact ⟨hhdrLt, hc2.1, hc2.2, pc', hi, by
        by_cases hlt : bGetSlotD hi a < bGetSlotD hi b <;>
          simpa [loopCond, evalBitLimD, hlt] using hpc', hs, rfl, fun _ _ _ => rfl⟩
    · split at hm2; rotate_left; cases hm2
      rcases List.mem_singleton.mp hm2 with rfl
      obtain ⟨pc', hpc', hs⟩ := jcmp_step_bit (isUge := false) hwf hbound hslice hns hhi hmem h0
        (hlim a rfl) hsIdx hc1.1 hc2.2 hpc
      refine ⟨hhdrLt, hc2.2, hc2.1, pc', hi, ?_, hs, rfl, fun _ _ _ => rfl⟩
      unfold loopCond evalBitLimD; simp only [↓reduceIte, decide_eq_true_eq]
      by_cases hlt : bGetSlotD hi a < bGetSlotD hi b
      · have hnle : ¬ (bGetSlotD hi b ≤ bGetSlotD hi a) := (u64_not_le_iff_lt ..).mpr hlt
        simpa [hlt, hnle] using hpc'
      · have hle : bGetSlotD hi b ≤ bGetSlotD hi a := (u64_not_lt_iff_le ..).mp hlt
        simpa [hlt, hle] using hpc'
  · rename_i a b tgtPc h0
    have hhdrLt : hdr < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hmemL; rotate_left; cases hmemL
    rename_i hc1; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc1
    dsimp only at hmemL; split at hmemL; rotate_left; cases hmemL
    rename_i hc2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    rcases List.mem_append.mp hmemL with hm1 | hm2
    · split at hm1; rotate_left; cases hm1
      rcases List.mem_singleton.mp hm1 with rfl
      obtain ⟨pc', hpc', hs⟩ := jcmp_step_bit (isUge := true) hwf hbound hslice hns hhi hmem h0
        hsIdx (hlim b rfl) hc1.1 hc2.2 hpc
      refine ⟨hhdrLt, hc2.2, hc2.1, pc', hi, ?_, hs, rfl, fun _ _ _ => rfl⟩
      unfold loopCond evalBitLimD; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      by_cases hle : bGetSlotD hi b ≤ bGetSlotD hi a
      · have hnlt : ¬ (bGetSlotD hi a < bGetSlotD hi b) := fun h => (u64_not_le_iff_lt ..).mpr h hle
        simpa [hle, hnlt] using hpc'
      · have hlt : bGetSlotD hi a < bGetSlotD hi b := (u64_not_le_iff_lt ..).mp hle
        simpa [hle, hlt] using hpc'
    · split at hm2; rotate_left; cases hm2
      rcases List.mem_singleton.mp hm2 with rfl
      obtain ⟨pc', hpc', hs⟩ := jcmp_step_bit (isUge := true) hwf hbound hslice hns hhi hmem h0
        (hlim a rfl) hsIdx hc1.1 hc2.2 hpc
      exact ⟨hhdrLt, hc2.1, hc2.2, pc', hi, by
        by_cases hle : bGetSlotD hi b ≤ bGetSlotD hi a <;>
          simpa [loopCond, evalBitLimD, hle] using hpc', hs, rfl, fun _ _ _ => rfl⟩
  · rename_i o hCmp sIdx sLim sh h0
    have hhdrLt : hdr < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hmemL; rotate_left; cases hmemL
    rename_i hc1; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc1
    split at hmemL
    · rename_i cSlot bodyPc h1
      split at hmemL; rotate_left; cases hmemL
      rename_i hc2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      dsimp only at hmemL; split at hmemL; rotate_left; cases hmemL
      rename_i hc3; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc3
      rcases List.mem_singleton.mp hmemL with rfl; cases hc2.1
      obtain ⟨pc', hi', hpc', hs, hsz, hag⟩ := cmp_branch_exec_bit (lim := .slot sLim)
        (isJz := false) hwf hbound hslice hns hhi hmem hc1.1.1.1 h0 h1
        (hcmp hCmp rfl) hsIdx hlim hc2.2 hc3.1.2 hpc
      exact ⟨hhdrLt, hc3.1.1, hc3.1.2, pc', hi', hpc', hs, hsz,
        fun s hs' hne => hag s hs' (fun h => hne (congrArg some h.symm))⟩
    · rename_i cSlot exitPc h1
      split at hmemL; rotate_left; cases hmemL
      rename_i hc2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      dsimp only at hmemL; split at hmemL; rotate_left; cases hmemL
      rename_i hc3; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc3
      rcases List.mem_singleton.mp hmemL with rfl; cases hc2.1
      obtain ⟨pc', hi', hpc', hs, hsz, hag⟩ := cmp_branch_exec_bit (lim := .slot sLim)
        (isJz := true) hwf hbound hslice hns hhi hmem hc1.1.1.1 h0 h1
        (hcmp hCmp rfl) hsIdx hlim hc2.2 hc3.1.1 hpc
      exact ⟨hhdrLt, hc3.1.1, hc3.1.2, pc', hi', hpc', hs, hsz,
        fun s hs' hne => hag s hs' (fun h => hne (congrArg some h.symm))⟩
    · cases hmemL
  · rename_i o hCmp sIdx limVal sh h0
    have hhdrLt : hdr < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hmemL; rotate_left; cases hmemL
    rename_i hc1; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc1
    split at hmemL
    · rename_i cSlot bodyPc h1
      split at hmemL; rotate_left; cases hmemL
      rename_i hc2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      dsimp only at hmemL; split at hmemL; rotate_left; cases hmemL
      rename_i hc3; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc3
      rcases List.mem_singleton.mp hmemL with rfl; cases hc2.1
      obtain ⟨pc', hi', hpc', hs, hsz, hag⟩ := cmp_branch_exec_bit (lim := .imm limVal)
        (isJz := false) hwf hbound hslice hns hhi hmem hc1.1 h0 h1
        (hcmp hCmp rfl) hsIdx hlim hc2.2 hc3.1.2 hpc
      exact ⟨hhdrLt, hc3.1.1, hc3.1.2, pc', hi', hpc', hs, hsz,
        fun s hs' hne => hag s hs' (fun h => hne (congrArg some h.symm))⟩
    · rename_i cSlot exitPc h1
      split at hmemL; rotate_left; cases hmemL
      rename_i hc2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      dsimp only at hmemL; split at hmemL; rotate_left; cases hmemL
      rename_i hc3; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc3
      rcases List.mem_singleton.mp hmemL with rfl; cases hc2.1
      obtain ⟨pc', hi', hpc', hs, hsz, hag⟩ := cmp_branch_exec_bit (lim := .imm limVal)
        (isJz := true) hwf hbound hslice hns hhi hmem hc1.1 h0 h1
        (hcmp hCmp rfl) hsIdx hlim hc2.2 hc3.1.1 hpc
      exact ⟨hhdrLt, hc3.1.1, hc3.1.2, pc', hi', hpc', hs, hsz,
        fun s hs' hne => hag s hs' (fun h => hne (congrArg some h.symm))⟩
    · cases hmemL
  · cases hmemL

private theorem matchMemRotLatch?_exec_bit {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdr latch : Nat} {linfo : MemRotLatchInfo} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (hsIdx : linfo.sIdx.toNat < fn.numSlots.toNat)
    (hlim : ∀ sL, linfo.lim = .slot sL → sL.toNat < fn.numSlots.toNat)
    (hcmp : ∀ hc, linfo.hCmp? = some hc → hc.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + linfo.latchOff) :
    hdr ≤ linfo.latchOff ∧ linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧
    ∃ pc' hi',
      let iNext := if linfo.isIncJlt then bGetSlotD hi linfo.sIdx + 1 else bGetSlotD hi linfo.sIdx
      pc'.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive iNext (evalBitLimD linfo.lim hi) then hdr
         else linfo.exitOff) ∧
      BitSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      bGetSlotD hi' linfo.sIdx = iNext ∧
      ∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ linfo.sIdx → linfo.hCmp? ≠ some s →
        bGetSlotD hi' s = bGetSlotD hi s := by
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  unfold matchMemRotLatch? at hm
  split at hm; rotate_left; cases hm
  rename_i hleHL; split at hm
  · rename_i sI sL backPc h0
    have hlatchLt : latch < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hm; rotate_left; cases hm
    rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
    injection hm with he; subst he; dsimp only at hpc
    obtain ⟨hpc0Lt, hc0⟩ := bCode_at_pc hbound hslice h0 hpc
    have hpc1E : (pc + 1).toNat = fn.entry.toNat + (latch + 1) := by
      rw [bPc_add1_toNat hwf (by omega), hpc]; omega
    have hI := bSlotOk_of_lt hns hsIdx; have hL := bSlotOk_of_lt hns (hlim sL rfl)
    let vi := bGetSlotD hi sI + 1; let hi1 := Frame.set hi sI vi hI hhi
    have hs0 : BitSteps P pc hi mem
        (if vi < bGetSlotD hi sL then backPc.toUSize else pc + 1) hi1 mem :=
      .one hpc0Lt hmem hhi hc0 rfl ⟨hI, hL⟩ (by
        dsimp only [bVmStep0, VM.stepSafeAux, hi1, vi]
        have hvl' : Frame.get (Frame.set hi sI (Frame.get hi sI hI hhi + 1) hI hhi) sL
            (by unfold Frame.SlotOk; rw [Frame.set_size]; exact hL)
            (by rw [Frame.set_size]; exact hhi) = bGetSlotD hi sL := by
          rw [← bGetSlotD_eq _ _, bGetSlotD_set, bIte_ne hc.1.2.symm]
        rw [hvl', ← bGetSlotD_eq hI hhi])
    refine ⟨hleHL, hlatchLt, hc.2, _, hi1, ?_, hs0, Frame.set_size ..,
      by dsimp only [hi1, vi]; rw [bGetSlotD_set, bIte_eq]; simp only [↓reduceIte],
      fun s _ hne _ => by dsimp only [hi1]; rw [bGetSlotD_set, bIte_ne hne]⟩
    dsimp only [loopCond, evalBitLimD, vi]
    by_cases hlt : bGetSlotD hi sI + 1 < bGetSlotD hi sL
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, decide_true]
      rw [UInt32.toNat_toUSize]; have := hc.1.1.1; have := hc.1.1.2; omega
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, decide_false]; exact hpc1E
  · rename_i sI sL backPc h0
    have hlatchLt : latch < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hm; rotate_left; cases hm
    rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
    injection hm with he; subst he; dsimp only at hpc
    obtain ⟨pc', hpc', hs⟩ := jcmp_step_bit (isUge := false) hwf hbound hslice hns hhi hmem h0
      hsIdx (hlim sL rfl) hc.1.1.1 hc.2 hpc
    exact ⟨hleHL, hlatchLt, hc.2, pc', hi, by
      simpa [loopCond, evalBitLimD, hc.1.1.2] using hpc', hs, rfl, rfl, fun _ _ _ _ => rfl⟩
  · rename_i sL sI backPc h0
    have hlatchLt : latch < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hm; rotate_left; cases hm
    rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
    injection hm with he; subst he; dsimp only at hpc
    obtain ⟨pc', hpc', hs⟩ := jcmp_step_bit (isUge := true) hwf hbound hslice hns hhi hmem h0
      (hlim sL rfl) hsIdx hc.1.1.1 hc.2 hpc
    exact ⟨hleHL, hlatchLt, hc.2, pc', hi, by
      simpa [loopCond, evalBitLimD, hc.1.1.2] using hpc', hs, rfl, rfl, fun _ _ _ _ => rfl⟩
  · rename_i o hCmp sI sL sh h0
    have hlatchLt : latch < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hm; rotate_left; cases hm
    rename_i hc1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc1
    split at hm; rotate_left; cases hm
    rename_i cSlot backPc h1; split at hm; rotate_left; cases hm
    rename_i hc2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
    injection hm with he; subst he; dsimp only at hpc; cases hc2.1.1
    obtain ⟨pc', hi', hpc', hs, hsz, hag⟩ := cmp_branch_exec_bit (lim := .slot sL) (isJz := false)
      hwf hbound hslice hns hhi hmem hc1.1.1.1.1 h0 h1 (hcmp hCmp rfl) hsIdx hlim hc2.1.2 hc1.2 hpc
    exact ⟨hleHL, hlatchLt, hc1.2, pc', hi', by simpa [hc2.2] using hpc', hs, hsz,
      hag sI hsIdx hc1.1.1.2.symm,
      fun s hs' _ hne => hag s hs' (fun h => hne (congrArg some h.symm))⟩
  · rename_i o hCmp sI limVal sh h0
    have hlatchLt : latch < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h0
    split at hm; rotate_left; cases hm
    rename_i hc1
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc1
    split at hm; rotate_left; cases hm
    rename_i cSlot backPc h1; split at hm; rotate_left; cases hm
    rename_i hc2; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
    injection hm with he; subst he; dsimp only at hpc; cases hc2.1.1
    obtain ⟨pc', hi', hpc', hs, hsz, hag⟩ := cmp_branch_exec_bit (lim := .imm limVal)
      (isJz := false) hwf hbound hslice hns hhi hmem hc1.1.1 h0 h1
      (hcmp hCmp rfl) hsIdx hlim hc2.1.2 hc1.2 hpc
    exact ⟨hleHL, hlatchLt, hc1.2, pc', hi', by simpa [hc2.2] using hpc', hs, hsz,
      hag sI hsIdx hc1.1.2.symm,
      fun s hs' _ hne => hag s hs' (fun h => hne (congrArg some h.symm))⟩
  · cases hm

/-! ## 3. Validator Unpacking & Address/Store-Disjointness Helpers -/

private theorem checkMemBitKernelAt_cases {fns : Array FnInfo} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {hdr : Nat} {d : MemBitKernelDesc}
    (hchk : checkMemBitKernelAt fns fn slice liveIn hdr = some d) :
    (∃ hinfo stEnd,
      hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr ∧
      evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initBitSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      BitValProps fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx hinfo.lim hinfo.inclusive
        false hinfo.hCmp? stEnd d) ∨
    (∃ latch linfo stBody stEnd,
      matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo ∧
      evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
        (initBitSymState fn.numSlots.toNat none) = some stBody ∧
      stepBitRotLatchSym linfo stBody = some stEnd ∧
      BitValProps fn liveIn hdr hdr linfo.exitOff linfo.sIdx linfo.lim linfo.inclusive
        true linfo.hCmp? stEnd d) := by
  have tryH : ∀ (cands : List MemHeaderInfo),
      tryBitHeaders fn slice liveIn hdr cands = some d →
      ∃ hinfo stEnd, hinfo ∈ cands ∧
        evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
          (initBitSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
        BitValProps fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx hinfo.lim hinfo.inclusive
          false hinfo.hCmp? stEnd d := by
    intro cands; induction cands with
    | nil => intro h; cases h
    | cons hinfo rest ih =>
      intro h; unfold tryBitHeaders at h; dsimp only at h
      cases he : evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
          (initBitSymState fn.numSlots.toNat hinfo.hCmp?) with
      | none =>
        rw [he] at h; obtain ⟨hi, st, hm, he2, hv2⟩ := ih h
        exact ⟨hi, st, List.mem_cons_of_mem _ hm, he2, hv2⟩
      | some st =>
        rw [he] at h; dsimp only at h
        cases hv : validateBitState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
            hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
        | none =>
          rw [hv] at h; dsimp only at h; obtain ⟨hi, st2, hm, he2, hv2⟩ := ih h
          exact ⟨hi, st2, List.mem_cons_of_mem _ hm, he2, hv2⟩
        | some d' =>
          rw [hv] at h; injection h with heq; subst heq
          exact ⟨hinfo, st, List.mem_cons_self, he, validateBitState_props hv⟩
  unfold checkMemBitKernelAt at hchk; dsimp only at hchk
  split at hchk; · cases hchk
  cases ht : tryBitHeaders fn slice liveIn hdr (matchMemHeaders? fn.entry.toNat slice hdr) with
  | some d1 => rw [ht] at hchk; injection hchk with he; subst he; exact Or.inl (tryH _ ht)
  | none =>
    rw [ht] at hchk; dsimp only at hchk
    cases hf : findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
    | none => rw [hf] at hchk; cases hchk
    | some linfo =>
      rw [hf] at hchk; dsimp only at hchk; obtain ⟨latch, hm⟩ := findMemRotLatchAux_sound hf
      cases he : evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
          (initBitSymState fn.numSlots.toNat none) with
      | none => rw [he] at hchk; cases hchk
      | some stBody =>
        rw [he] at hchk; dsimp only at hchk
        cases hs : stepBitRotLatchSym linfo stBody with
        | none => rw [hs] at hchk; cases hchk
        | some stEnd =>
          rw [hs] at hchk; dsimp only at hchk
          exact Or.inr ⟨latch, linfo, stBody, stEnd, hm, he, hs, validateBitState_props hchk⟩

private theorem evalBitAddrSpec_slots_agree {g1 g2 : Slot → Option UInt64} {mem : ByteArray}
    {hmem : mem.size < USize.size} {spec : BitAddrSpec} {P : Slot → Prop}
    (hs : AddrSlotsP P spec) (hag : ∀ s, P s → g1 s = g2 s) :
    evalBitAddrSpec? g1 mem hmem spec = evalBitAddrSpec? g2 mem hmem spec := by
  unfold evalBitAddrSpec?; rw [evalInvExpr_slots_agree hs.1 hag]
  cases evalInvExpr g2 mem hmem spec.base with
  | none => rfl
  | some _ =>
    cases ho : spec.off? with
    | none => rfl
    | some eO => dsimp only; rw [evalInvExpr_slots_agree (hs.2 eO ho) hag]

private theorem bitAddrDisjRange_slots_agree {g1 g2 : Slot → Option UInt64}
    {dstStart byteLen : UInt64} {spec : BitAddrSpec} {P : Slot → Prop}
    (hs : AddrSlotsP P spec) (hag : ∀ s, P s → g1 s = g2 s) :
    bitAddrDisjRange g1 dstStart byteLen spec = bitAddrDisjRange g2 dstStart byteLen spec := by
  unfold bitAddrDisjRange; rw [invExprDisjRange_slots_agree hs.1 hag]
  cases ho : spec.off? with
  | none => rfl
  | some eO => dsimp only; rw [invExprDisjRange_slots_agree (hs.2 eO ho) hag]

private theorem evalBitAddrSpec_store_disj {g : Slot → Option UInt64} {mem : ByteArray}
    {w : MemWidth} {off : USize} {val dstStart byteLen : UInt64}
    (hmem : mem.size < USize.size) (hfit : off.toNat + w.bytes ≤ mem.size)
    (hin : dstStart.toNat ≤ off.toNat ∧ off.toNat + w.bytes ≤ dstStart.toNat + byteLen.toNat)
    (hdstFit : dstStart.toNat + byteLen.toNat ≤ mem.size)
    {spec : BitAddrSpec} (hdisj : bitAddrDisjRange g dstStart byteLen spec = true) :
    evalBitAddrSpec? g (storeWidthBA w mem off val hfit hmem)
        (storeWidthBA_size w mem off val hfit hmem ▸ hmem) spec =
      evalBitAddrSpec? g mem hmem spec := by
  unfold bitAddrDisjRange at hdisj; simp only [Bool.and_eq_true] at hdisj
  unfold evalBitAddrSpec?; rw [evalInvExpr_store_disj hmem hfit hin hdstFit hdisj.1]
  cases evalInvExpr g mem hmem spec.base with
  | none => rfl
  | some _ =>
    cases ho : spec.off? with
    | none => rfl
    | some eO =>
      rw [ho] at hdisj; dsimp only; rw [evalInvExpr_store_disj hmem hfit hin hdstFit hdisj.2]

private theorem evalBitAddrD_of_spec {w : MemWidth} {spec : BitAddrSpec}
    {hi mem : ByteArray} {hmem : mem.size < USize.size} {b o idx : UInt64}
    (h : evalBitAddrSpec? (getSlotOptD hi) mem hmem spec = some (b, o)) :
    evalBitAddrD w spec hi mem hmem idx = some (evalBitAddr w spec b o idx) := by
  unfold evalBitAddrSpec? at h; unfold evalBitAddrD evalInvD
  cases hb : evalInvExpr (getSlotOptD hi) mem hmem spec.base with
  | none => simp [hb] at h
  | some b' =>
    rw [hb] at h; cases ho : spec.off? with
    | none =>
      rw [ho] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    | some eO =>
      rw [ho] at h; dsimp only at h
      cases heo : evalInvExpr (getSlotOptD hi) mem hmem eO with
      | none => simp [heo] at h
      | some o' =>
        rw [heo] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; dsimp only; rw [heo]

/-! ## 4. Factored `AddrRun`, `BitLoopData`, `BitRemRel` & Loop Induction -/

private def AddrRun (w : MemWidth) (hiS mem : ByteArray) (hmem : mem.size < USize.size)
    (i0 nU64 : UInt64) (spec : BitAddrSpec) (start : UInt64) : Prop :=
  ∃ b o, evalBitAddrSpec? (getSlotOptD hiS) mem hmem spec = some (b, o) ∧
    checkAddrRangeU64 mem.size.toUInt64 w i0 nU64 b o spec.disp spec.off?.isSome
      spec.off32 = some start

private theorem AddrRun.at_k {w : MemWidth} {hiS hi mem : ByteArray} {hmem : mem.size < USize.size}
    {i0 nU64 start : UInt64} {spec : BitAddrSpec} {ns k : Nat} {wr : Array Bool} {sIdx : Slot}
    (hr : AddrRun w hiS mem hmem i0 nU64 spec start)
    (hinv : bitAddrInvariant wr ns spec = true)
    (hunwr : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      bGetSlotD hi s = bGetSlotD hiS s)
    (hk : k < nU64.toNat) (hidx : bGetSlotD hi sIdx = i0 + UInt64.ofNat k)
    (hidxK : (i0 + UInt64.ofNat k).toNat = i0.toNat + k) :
    (evalBitAddrSpec? (getSlotOptD hi) mem hmem spec).isSome = true ∧
    evalBitAddrD w spec hi mem hmem (bGetSlotD hi sIdx) =
      some (start + UInt64.ofNat (k * w.bytes)) ∧
    (start + UInt64.ofNat (k * w.bytes)).toUSize.toNat = start.toNat + k * w.bytes ∧
    start.toNat + k * w.bytes + w.bytes ≤ mem.size ∧
    start.toNat + nU64.toNat * w.bytes ≤ mem.size := by
  obtain ⟨b, o, hev, hrg⟩ := hr
  have hag : evalBitAddrSpec? (getSlotOptD hi) mem hmem spec = some (b, o) :=
    (evalBitAddrSpec_slots_agree (bitAddrInvariant_to_slots hinv)
      (fun _ h => congrArg some (hunwr _ h.1 h.2))).trans hev
  obtain ⟨hAE, hUsz, hFit⟩ := checkBitAddrRange_elem hmem hrg hk hidxK
  exact ⟨by simp [hag], by rw [evalBitAddrD_of_spec hag, hidx, hAE], hUsz, hFit,
    checkAddrRangeU64_fit hmem hrg⟩

private theorem AddrRun.step_store {w : MemWidth} {hiS mem : ByteArray}
    {hmem : mem.size < USize.size} {i0 nU64 dstStart start val : UInt64} {spec : BitAddrSpec}
    {off : USize} (hfit : off.toNat + w.bytes ≤ mem.size)
    (hin : dstStart.toNat ≤ off.toNat ∧
      off.toNat + w.bytes ≤ dstStart.toNat + (nU64 <<< w.shift.toUInt64).toNat)
    (hdstFit : dstStart.toNat + (nU64 <<< w.shift.toUInt64).toNat ≤ mem.size)
    (hdisj : bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< w.shift.toUInt64) spec = true)
    (hr : AddrRun w hiS mem hmem i0 nU64 spec start) :
    AddrRun w hiS (storeWidthBA w mem off val hfit hmem)
      (storeWidthBA_size w mem off val hfit hmem ▸ hmem) i0 nU64 spec start := by
  obtain ⟨b, o, hev, hrg⟩ := hr
  exact ⟨b, o, (evalBitAddrSpec_store_disj hmem hfit hin hdstFit hdisj).trans hev,
    by rw [storeWidthBA_size]; exact hrg⟩

private structure BitLoopData (P : Prog) (fn : FnInfo) (slice : Array Instr)
    (desc : MemBitKernelDesc) (hiS memS : ByteArray) (i0 nU64 iEnd : UInt64) : Prop where
  wf : Prog.wf P = true
  bound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size
  hslice : slice = extractSlice P.code fn
  ns : fn.numSlots.toNat * 8 ≤ hiS.size
  hiS_lt : hiS.size < USize.size
  memS_lt : memS.size < USize.size
  i0Eq : i0 = bGetSlotD hiS desc.sIdx
  stepI : ∀ k, k < nU64.toNat →
    (i0 + UInt64.ofNat k).toNat = i0.toNat + k ∧
    stepMemIdx desc.idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1)
  nPos : 0 < nU64.toNat
  iEndEq : iEnd = i0 + nU64

private def BitRemRel (desc : MemBitKernelDesc) (hiS memS : ByteArray)
    (hmemS : memS.size < USize.size) (i0 nU64 iEnd : UInt64) (ex : MemBitExit) (iOut : UInt64)
    (memOut : ByteArray) (k rem : Nat) (mem : ByteArray) (hmemSz : mem.size = memS.size) : Prop :=
  have hmem : mem.size < USize.size := hmemSz.symm ▸ hmemS
  match desc.op with
  | .memcpy src =>
    ∃ dst dstStart srcStart,
      desc.dst? = some dst ∧ ex = .done ∧ iOut = iEnd ∧
      AddrRun desc.width hiS mem hmem i0 nU64 dst dstStart ∧
      AddrRun desc.width hiS mem hmem i0 nU64 src srcStart ∧
      bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< desc.width.shift.toUInt64) dst = true ∧
      bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< desc.width.shift.toUInt64) src = true ∧
      ∃ hfitD hfitS,
        memOut = seqMemCpyBA desc.width (dstStart.toNat + k * desc.width.bytes)
          (srcStart.toNat + k * desc.width.bytes) rem mem hmem hfitD hfitS
  | .bitUnary bop src mask =>
    ∃ dst maskV dstStart srcStart,
      desc.dst? = some dst ∧ ex = .done ∧ iOut = iEnd ∧
      AddrRun desc.width hiS mem hmem i0 nU64 dst dstStart ∧
      AddrRun desc.width hiS mem hmem i0 nU64 src srcStart ∧
      evalInvD hiS mem hmem mask = some maskV ∧
      bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< desc.width.shift.toUInt64) dst = true ∧
      bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< desc.width.shift.toUInt64) src = true ∧
      invExprDisjRange (getSlotOptD hiS) dstStart (nU64 <<< desc.width.shift.toUInt64) mask = true ∧
      ∃ (dOff sOff : USize) (hfitD hfitS : _),
        dOff.toNat = dstStart.toNat + k * desc.width.bytes ∧
        sOff.toNat = srcStart.toNat + k * desc.width.bytes ∧
        memOut = membitUnaryLoopCore desc.width bop maskV dOff sOff rem mem hmem hfitD hfitS
  | .bitBinary bop srcA srcB =>
    ∃ dst dstStart aStart bStart,
      desc.dst? = some dst ∧ ex = .done ∧ iOut = iEnd ∧
      AddrRun desc.width hiS mem hmem i0 nU64 dst dstStart ∧
      AddrRun desc.width hiS mem hmem i0 nU64 srcA aStart ∧
      AddrRun desc.width hiS mem hmem i0 nU64 srcB bStart ∧
      bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< desc.width.shift.toUInt64) dst = true ∧
      bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< desc.width.shift.toUInt64) srcA = true ∧
      bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< desc.width.shift.toUInt64) srcB = true ∧
      ∃ (dOff aOff bOff : USize) (hfitD hfitA hfitB : _),
        dOff.toNat = dstStart.toNat + k * desc.width.bytes ∧
        aOff.toNat = aStart.toNat + k * desc.width.bytes ∧
        bOff.toNat = bStart.toNat + k * desc.width.bytes ∧
        memOut = membitBinaryLoopCore desc.width bop dOff aOff bOff rem mem hmem hfitD hfitA hfitB
  | .bitScan pred arr arg _ =>
    ∃ argV arrStart,
      desc.dst? = none ∧ mem = memS ∧ memOut = memS ∧
      AddrRun desc.width hiS mem hmem i0 nU64 arr arrStart ∧
      evalInvD hiS mem hmem arg = some argV ∧
      ∃ (aOff : USize) (hfitA : _),
        aOff.toNat = arrStart.toNat + k * desc.width.bytes ∧
        match membitScanLoopCore desc.width pred argV aOff k rem mem hmem hfitA with
        | some j => ex = .found ∧ iOut = i0 + UInt64.ofNat j
        | none => ex = .done ∧ iOut = iEnd

private def BitLoopGoal (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : MemBitKernelDesc) (hiS : ByteArray) (ex : MemBitExit) (iOut : UInt64)
    (memOut : ByteArray) (pc : USize) (hi mem : ByteArray) : Prop :=
  ∃ pcEnd hiEnd,
    pcEnd.toNat = fn.entry.toNat + desc.targetOff ex ∧
    BitSteps P pc hi mem pcEnd hiEnd memOut ∧
    hiEnd.size = hiS.size ∧
    ∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (liveIn.getD (desc.targetOff ex) #[]).getD s.toNat false = true →
      bGetSlotD hiEnd s = if s = desc.sIdx then iOut else bGetSlotD hiS s

private theorem loadWidthBA_congr {w : MemWidth} {m : ByteArray} {o1 o2 : USize}
    {h1 : o1.toNat + w.bytes ≤ m.size} {h2 : o2.toNat + w.bytes ≤ m.size}
    {hsz : m.size < USize.size} (ho : o1 = o2) :
    loadWidthBA w m o1 h1 hsz = loadWidthBA w m o2 h2 hsz := by
  subst ho; rfl

private theorem storeWidthBA_congr {w : MemWidth} {m : ByteArray} {o1 o2 : USize}
    {v1 v2 : UInt64} {h1 : o1.toNat + w.bytes ≤ m.size} {h2 : o2.toNat + w.bytes ≤ m.size}
    {hsz : m.size < USize.size} (ho : o1 = o2) (hv : v1 = v2) :
    storeWidthBA w m o1 v1 h1 hsz = storeWidthBA w m o2 v2 h2 hsz := by
  subst ho; subst hv; rfl

private theorem membitUnaryLoopCore_congr {w : MemWidth} {op : BitOp} {mask : UInt64}
    {d1 d2 s1 s2 : USize} {rem : Nat} {m1 m2 : ByteArray}
    {h1 : m1.size < USize.size} {h2 : m2.size < USize.size}
    {hd1 : d1.toNat + rem * w.bytes ≤ m1.size} {hd2 : d2.toNat + rem * w.bytes ≤ m2.size}
    {hs1 : s1.toNat + rem * w.bytes ≤ m1.size} {hs2 : s2.toNat + rem * w.bytes ≤ m2.size}
    (hd : d1 = d2) (hs : s1 = s2) (hm : m1 = m2) :
    membitUnaryLoopCore w op mask d1 s1 rem m1 h1 hd1 hs1 =
      membitUnaryLoopCore w op mask d2 s2 rem m2 h2 hd2 hs2 := by
  subst hd; subst hs; subst hm; rfl

private theorem membitBinaryLoopCore_congr {w : MemWidth} {op : BitOp}
    {d1 d2 a1 a2 b1 b2 : USize} {rem : Nat} {m1 m2 : ByteArray}
    {h1 : m1.size < USize.size} {h2 : m2.size < USize.size}
    {hd1 : d1.toNat + rem * w.bytes ≤ m1.size} {hd2 : d2.toNat + rem * w.bytes ≤ m2.size}
    {ha1 : a1.toNat + rem * w.bytes ≤ m1.size} {ha2 : a2.toNat + rem * w.bytes ≤ m2.size}
    {hb1 : b1.toNat + rem * w.bytes ≤ m1.size} {hb2 : b2.toNat + rem * w.bytes ≤ m2.size}
    (hd : d1 = d2) (ha : a1 = a2) (hb : b1 = b2) (hm : m1 = m2) :
    membitBinaryLoopCore w op d1 a1 b1 rem m1 h1 hd1 ha1 hb1 =
      membitBinaryLoopCore w op d2 a2 b2 rem m2 h2 hd2 ha2 hb2 := by
  subst hd; subst ha; subst hb; subst hm; rfl

private theorem bitRemRel_zero_done {desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut k mem hmemSz}
    (hrem : BitRemRel desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut k 0 mem hmemSz) :
    ex = .done ∧ iOut = iEnd ∧ memOut = mem := by
  cases hOp : desc.op <;> unfold BitRemRel at hrem <;> rw [hOp] at hrem
  · obtain ⟨_, _, _, _, hex, hio, _, _, _, _, _, _, hmo⟩ := hrem; exact ⟨hex, hio, hmo⟩
  · obtain ⟨_, _, _, _, _, hex, hio, _, _, _, _, _, _, _, _, _, _, _, _, hmo⟩ := hrem
    exact ⟨hex, hio, hmo⟩
  · obtain ⟨_, _, _, _, _, hex, hio, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmo⟩ := hrem
    exact ⟨hex, hio, hmo⟩
  · obtain ⟨_, _, _, hmS, hmo, _, _, _, _, _, hsc⟩ := hrem
    unfold membitScanLoopCore at hsc; exact ⟨hsc.1, hsc.2, hmo.trans hmS.symm⟩

private theorem bitIter_loads_and_step {P fn slice liveIn desc hiS memS i0 nU64 iEnd ex iOut memOut}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {incl isRot : Bool}
    {hCmp? : Option Slot} {stBody stEnd : BitSymState}
    (ld : BitLoopData P fn slice desc hiS memS i0 nU64 iEnd)
    (hv : BitValProps fn liveIn hdr bodyOff exitOff sIdx lim incl isRot hCmp? stEnd desc)
    (hBodyEq : stBody.stored = stEnd.stored ∧ stBody.scanned = stEnd.scanned ∧
      stBody.width? = stEnd.width? ∧ stBody.dstAddr? = stEnd.dstAddr? ∧
      stBody.op? = stEnd.op? ∧ stBody.elemLoads = stEnd.elemLoads ∧
      stBody.invLoads = stEnd.invLoads ∧
      (stBody.scanned = true → stBody.writtenPreScan = stEnd.writtenPreScan))
    {k rem' : Nat} (hk : k + (rem' + 1) = nU64.toNat) {hi mem : ByteArray}
    (hmemSz : mem.size = memS.size)
    (hidx : bGetSlotD hi sIdx = i0 + UInt64.ofNat k)
    (hunwr : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      bGetSlotD hi s = bGetSlotD hiS s)
    (hrem : BitRemRel desc hiS memS ld.memS_lt i0 nU64 iEnd ex iOut memOut k (rem' + 1) mem
      hmemSz) :
    have hmem : mem.size < USize.size := hmemSz.symm ▸ ld.memS_lt
    (∀ sP disp, (sP, disp) ∈ stBody.invLoads →
      (evalInvD hi mem hmem (.load8 sP disp)).isSome = true) ∧
    (∀ wL srcL a, (wL, srcL) ∈ stBody.elemLoads →
      evalBitAddrD wL srcL hi mem hmem (bGetSlotD hi sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem.size) ∧
    (∀ w dst op a, stBody.stored = true → stBody.width? = some w →
      stBody.dstAddr? = some dst → stBody.op? = some op →
      evalBitAddrD w dst hi mem hmem (bGetSlotD hi sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem.size) ∧
    (∀ {hi' mem'}, BitSymInv fn.numSlots.toNat sIdx hi mem hmem stBody hi' mem' →
      ∃ hmem'Sz : mem'.size = memS.size,
        BitRemRel desc hiS memS ld.memS_lt i0 nU64 iEnd ex iOut memOut (k + 1) rem' mem' hmem'Sz) ∧
    (∀ {w pred arr arg fOff a v argV} {pcF : USize} {hiF : ByteArray},
      stBody.scanned = true → stBody.stored = false →
      stBody.width? = some w → stBody.op? = some (.bitScan pred arr arg fOff) →
      evalBitAddrD w arr hi mem hmem (bGetSlotD hi sIdx) = some a →
      evalInvD hi mem hmem arg = some argV →
      (∃ hfit : a.toUSize.toNat + w.bytes ≤ mem.size, v = loadWidthBA w mem a.toUSize hfit hmem) →
      evalBitScanPred pred v argV = true →
      pcF.toNat = fn.entry.toNat + fOff →
      hiF.size = hi.size →
      (∀ s : Slot, s.toNat < fn.numSlots.toNat → stBody.writtenPreScan.getD s.toNat false = false →
        bGetSlotD hiF s = bGetSlotD hi s) →
      ex = .found ∧ iOut = i0 + UInt64.ofNat k ∧ memOut = mem ∧
      pcF.toNat = fn.entry.toNat + desc.targetOff ex ∧
      ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        (liveIn.getD (desc.targetOff ex) #[]).getD s.toNat false = true →
        bGetSlotD hiF s = if s = desc.sIdx then iOut else bGetSlotD hiS s) := by
  have hmem : mem.size < USize.size := hmemSz.symm ▸ ld.memS_lt
  have hkLt : k < nU64.toNat := by omega
  have hidxK := (ld.stepI k hkLt).1
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hcov := hv.loadsCov; unfold memBitLoadsCovered at hcov
  simp only [Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨hcovE, hcovI⟩ := hcov
  have hopI := hv.opInv; have hdstI := hv.dstInv
  have hmulS : (rem' + 1) * desc.width.bytes = rem' * desc.width.bytes + desc.width.bytes :=
    Nat.succ_mul rem' desc.width.bytes
  have hmulK : (k + 1) * desc.width.bytes = k * desc.width.bytes + desc.width.bytes :=
    Nat.succ_mul k desc.width.bytes
  have hIsStored : ∀ {hi' mem'},
      BitSymInv fn.numSlots.toNat sIdx hi mem hmem stBody hi' mem' →
      (∀ p a g f, desc.op ≠ .bitScan p a g f) → stBody.stored = true := fun hinv' hne => by
    rcases hv.stOrSc with hst | hsc
    · exact hBodyEq.1.trans hst
    · exfalso
      obtain ⟨_, _, _, pred, arr, arg, fOff, _, _, _, _, _, hopS, _⟩ :=
        hinv'.scanInv (hBodyEq.2.1.trans hsc)
      exact hne pred arr arg fOff
        (Option.some.inj ((hBodyEq.2.2.2.2.1.symm.trans hopS).symm.trans hv.opSome)).symm
  have hblOf : ∀ {dS : UInt64}, dS.toNat + nU64.toNat * desc.width.bytes ≤ mem.size →
      (nU64 <<< desc.width.shift.toUInt64).toNat = nU64.toNat * desc.width.bytes := fun h => by
    rw [u64_shl_width_eq desc.width nU64 (by omega)]
    change (nU64.toNat * desc.width.bytes) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  cases hOp : desc.op with
  | memcpy src =>
    unfold BitRemRel at hrem; rw [hOp] at hrem hcovE hcovI hopI
    obtain ⟨dst, dS, sS, hd, hex, hio, hrd, hrs, hdd, hds, hfd, hfs, hmo⟩ := hrem
    obtain ⟨hdSome, hdEval, hdUsz, hdFit, hdAll⟩ :=
      hrd.at_k (hdstI.2.1 dst hd) hunwr hkLt hidx hidxK
    obtain ⟨hsSome, hsEval, hsUsz, hsFit, hsAll⟩ := hrs.at_k hopI hunwr hkLt hidx hidxK
    have hblEq := hblOf hdAll
    refine ⟨fun sP disp hx => ?_, fun wL srcL a hx hAE => ?_,
      fun w dst' op' a _ hw hda _ hAE => ?_, fun {hi' mem'} hinv' => ?_,
      fun _ _ _ hop' _ _ _ _ _ _ _ => by rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases hop'⟩
    · have hc := hcovI (sP, disp) (hBodyEq.2.2.2.2.2.2.1 ▸ hx)
      rw [hd] at hc; simp only [Bool.or_eq_true] at hc
      rcases hc with hc1 | hc2
      · exact bitAddrHasLoad8_eval_isSome hc1 hdSome
      · exact bitAddrHasLoad8_eval_isSome hc2 hsSome
    · have hc := hcovE (wL, srcL) (hBodyEq.2.2.2.2.2.1 ▸ hx); simp only at hc
      obtain ⟨rfl, rfl⟩ := And.intro (memWidth_eq_of_beq hc.1) (bitAddrSpec_eq_of_beq hc.2)
      rw [hsEval] at hAE; cases Option.some.inj hAE; rw [hsUsz]; exact hsFit
    · rw [hBodyEq.2.2.1, hv.widthSome] at hw; cases Option.some.inj hw
      rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda; cases Option.some.inj hda
      rw [hdEval] at hAE; cases Option.some.inj hAE; rw [hdUsz]; exact hdFit
    · obtain ⟨_, w, dst', op', a, res, hw, hda, hop', haE, hresE, hfitA, hmem'Eq⟩ :=
        hinv'.memInv.2 (hIsStored hinv' (fun _ _ _ _ h => by rw [hOp] at h; cases h))
      rw [hBodyEq.2.2.1, hv.widthSome] at hw; cases Option.some.inj hw
      rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda; cases Option.some.inj hda
      rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases Option.some.inj hop'
      rw [hdEval] at haE; cases Option.some.inj haE
      unfold evalBitOpResD at hresE; dsimp only at hresE; rw [hsEval] at hresE; dsimp only at hresE
      have hsFit' : (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
          mem.size := by rw [hsUsz]; exact hsFit
      simp only [hsFit', ↓reduceDIte, Option.some.injEq] at hresE; subst hresE
      subst hmem'Eq
      have hmem'Sz : (storeWidthBA desc.width mem
          (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize
          (loadWidthBA desc.width mem (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize hsFit'
            hmem) hfitA hmem).size = memS.size := hinv'.memSz.trans hmemSz
      have hkw : (k + 1) * desc.width.bytes ≤ nU64.toNat * desc.width.bytes :=
        Nat.mul_le_mul_right desc.width.bytes hkLt
      have hinR : dS.toNat ≤ (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat ∧
          (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
            dS.toNat + (nU64 <<< desc.width.shift.toUInt64).toNat := by rw [hdUsz, hblEq]; omega
      have hdstF : dS.toNat + (nU64 <<< desc.width.shift.toUInt64).toNat ≤ mem.size := by omega
      have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
      have hEqD : (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize =
          USize.ofNat (dS.toNat + k * desc.width.bytes) :=
        usize_eq_of_toNat_eq (by rw [hdUsz]; exact (Nat.mod_eq_of_lt (by omega)).symm)
      have hEqS : (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize =
          USize.ofNat (sS.toNat + k * desc.width.bytes) :=
        usize_eq_of_toNat_eq (by rw [hsUsz]; exact (Nat.mod_eq_of_lt (by omega)).symm)
      refine ⟨hmem'Sz, ?_⟩; unfold BitRemRel; rw [hOp]
      refine ⟨dst, dS, sS, hd, hex, hio,
        hrd.step_store hfitA hinR hdstF hdd,
        hrs.step_store hfitA hinR hdstF hds, hdd, hds,
        by rw [storeWidthBA_size]; omega, by rw [storeWidthBA_size]; omega, ?_⟩
      unfold seqMemCpyBA at hmo; dsimp only at hmo; rw [hmo]
      have hStEq : storeWidthBA desc.width mem (USize.ofNat (dS.toNat + k * desc.width.bytes))
          (loadWidthBA desc.width mem (USize.ofNat (sS.toNat + k * desc.width.bytes))
            (by rw [show (USize.ofNat _).toNat = _ from Nat.mod_eq_of_lt (by omega)]; exact hsFit)
            hmem)
          (by rw [show (USize.ofNat _).toNat = _ from Nat.mod_eq_of_lt (by omega)]; exact hdFit)
          hmem =
          storeWidthBA desc.width mem (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize
            (loadWidthBA desc.width mem (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize
              hsFit' hmem) hfitA hmem :=
        storeWidthBA_congr hEqD.symm (loadWidthBA_congr hEqS.symm)
      exact seqMemCpyBA_congr (by omega) (by omega) rfl hStEq
  | bitUnary bop src mask =>
    unfold BitRemRel at hrem; rw [hOp] at hrem hcovE hcovI hopI
    obtain ⟨dst, mV, dS, sS, hd, hex, hio, hrd, hrs, hem, hdd, hds, hdm,
      dOff, sOff, hfd, hfs, hdOff, hsOff, hmo⟩ := hrem
    simp only [memBitOpInvariant, Bool.and_eq_true] at hopI
    obtain ⟨hdSome, hdEval, hdUsz, hdFit, hdAll⟩ :=
      hrd.at_k (hdstI.2.1 dst hd) hunwr hkLt hidx hidxK
    obtain ⟨hsSome, hsEval, hsUsz, hsFit, _⟩ := hrs.at_k hopI.1 hunwr hkLt hidx hidxK
    have hem' : evalInvD hi mem hmem mask = some mV :=
      (evalInvExpr_slots_agree (invExprInvariant_to_slots hopI.2)
        (fun _ h => congrArg some (hunwr _ h.1 h.2))).trans hem
    have hblEq := hblOf hdAll
    refine ⟨fun sP disp hx => ?_, fun wL srcL a hx hAE => ?_,
      fun w dst' op' a _ hw hda _ hAE => ?_, fun {hi' mem'} hinv' => ?_,
      fun _ _ _ hop' _ _ _ _ _ _ _ => by rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases hop'⟩
    · have hc := hcovI (sP, disp) (hBodyEq.2.2.2.2.2.2.1 ▸ hx)
      rw [hd] at hc; simp only [Bool.or_eq_true] at hc
      rcases hc with hc1 | hc2 | hc3
      · exact bitAddrHasLoad8_eval_isSome hc1 hdSome
      · exact bitAddrHasLoad8_eval_isSome hc2 hsSome
      · exact invExprHasLoad8_eval_isSome hc3 (by simp [evalInvD] at hem'; simp [hem'])
    · have hc := hcovE (wL, srcL) (hBodyEq.2.2.2.2.2.1 ▸ hx); simp only at hc
      obtain ⟨rfl, rfl⟩ := And.intro (memWidth_eq_of_beq hc.1) (bitAddrSpec_eq_of_beq hc.2)
      rw [hsEval] at hAE; cases Option.some.inj hAE; rw [hsUsz]; exact hsFit
    · rw [hBodyEq.2.2.1, hv.widthSome] at hw; cases Option.some.inj hw
      rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda; cases Option.some.inj hda
      rw [hdEval] at hAE; cases Option.some.inj hAE; rw [hdUsz]; exact hdFit
    · obtain ⟨_, w, dst', op', a, res, hw, hda, hop', haE, hresE, hfitA, hmem'Eq⟩ :=
        hinv'.memInv.2 (hIsStored hinv' (fun _ _ _ _ h => by rw [hOp] at h; cases h))
      rw [hBodyEq.2.2.1, hv.widthSome] at hw; cases Option.some.inj hw
      rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda; cases Option.some.inj hda
      rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases Option.some.inj hop'
      rw [hdEval] at haE; cases Option.some.inj haE
      unfold evalBitOpResD at hresE; dsimp only at hresE; rw [hsEval, hem'] at hresE
      dsimp only at hresE
      have hsFit' : (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
          mem.size := by rw [hsUsz]; exact hsFit
      simp only [hsFit', ↓reduceDIte, Option.some.injEq] at hresE; subst hresE
      subst hmem'Eq
      have hmem'Sz : (storeWidthBA desc.width mem
          (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize
          (evalBitOp bop (loadWidthBA desc.width mem
            (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize hsFit' hmem) mV)
          hfitA hmem).size = memS.size := hinv'.memSz.trans hmemSz
      have hkw : (k + 1) * desc.width.bytes ≤ nU64.toNat * desc.width.bytes :=
        Nat.mul_le_mul_right desc.width.bytes hkLt
      have hinR : dS.toNat ≤ (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat ∧
          (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
            dS.toNat + (nU64 <<< desc.width.shift.toUInt64).toNat := by rw [hdUsz, hblEq]; omega
      have hdstF : dS.toNat + (nU64 <<< desc.width.shift.toUInt64).toNat ≤ mem.size := by omega
      have hEqD : dOff = (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize :=
        usize_eq_of_toNat_eq (hdOff.trans hdUsz.symm)
      have hEqS : sOff = (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize :=
        usize_eq_of_toNat_eq (hsOff.trans hsUsz.symm)
      have haddD := usize_add_memWidth_bytes hmem (by rw [hdOff]; exact hdFit)
      have haddS := usize_add_memWidth_bytes hmem (by rw [hsOff]; exact hsFit)
      refine ⟨hmem'Sz, ?_⟩; unfold BitRemRel; rw [hOp]
      refine ⟨dst, mV, dS, sS, hd, hex, hio,
        hrd.step_store hfitA hinR hdstF hdd,
        hrs.step_store hfitA hinR hdstF hds,
        (evalInvExpr_store_disj hmem hfitA hinR hdstF hdm).trans hem,
        hdd, hds, hdm, dOff + desc.width.bytes.toUSize, sOff + desc.width.bytes.toUSize,
        by rw [haddD, hdOff, storeWidthBA_size]; omega,
        by rw [haddS, hsOff, storeWidthBA_size]; omega,
        by omega, by omega, ?_⟩
      unfold membitUnaryLoopCore at hmo; dsimp only at hmo; rw [hmo]
      have hStEq : storeWidthBA desc.width mem dOff
          (evalBitOp bop (loadWidthBA desc.width mem sOff (by omega) hmem) mV) (by omega) hmem =
          storeWidthBA desc.width mem (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize
            (evalBitOp bop (loadWidthBA desc.width mem
              (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize hsFit' hmem) mV) hfitA hmem :=
        storeWidthBA_congr hEqD (congrArg (fun x => evalBitOp bop x mV) (loadWidthBA_congr hEqS))
      exact membitUnaryLoopCore_congr rfl rfl hStEq
  | bitBinary bop srcA srcB =>
    unfold BitRemRel at hrem; rw [hOp] at hrem hcovE hcovI hopI
    obtain ⟨dst, dS, aS, bS, hd, hex, hio, hrd, hra, hrb, hdd, hda, hdb,
      dOff, aOff, bOff, hfd, hfa, hfb, hdOff, haOff, hbOff, hmo⟩ := hrem
    simp only [memBitOpInvariant, Bool.and_eq_true] at hopI
    obtain ⟨hdSome, hdEval, hdUsz, hdFit, hdAll⟩ :=
      hrd.at_k (hdstI.2.1 dst hd) hunwr hkLt hidx hidxK
    obtain ⟨haSome, haEval, haUsz, haFit, _⟩ := hra.at_k hopI.1 hunwr hkLt hidx hidxK
    obtain ⟨hbSome, hbEval, hbUsz, hbFit, _⟩ := hrb.at_k hopI.2 hunwr hkLt hidx hidxK
    have hblEq := hblOf hdAll
    refine ⟨fun sP disp hx => ?_, fun wL srcL a hx hAE => ?_,
      fun w dst' op' a _ hw hda _ hAE => ?_, fun {hi' mem'} hinv' => ?_,
      fun _ _ _ hop' _ _ _ _ _ _ _ => by rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases hop'⟩
    · have hc := hcovI (sP, disp) (hBodyEq.2.2.2.2.2.2.1 ▸ hx)
      rw [hd] at hc; simp only [Bool.or_eq_true] at hc
      rcases hc with hc1 | hc2 | hc3
      · exact bitAddrHasLoad8_eval_isSome hc1 hdSome
      · exact bitAddrHasLoad8_eval_isSome hc2 haSome
      · exact bitAddrHasLoad8_eval_isSome hc3 hbSome
    · have hc := hcovE (wL, srcL) (hBodyEq.2.2.2.2.2.1 ▸ hx)
      simp only [Bool.or_eq_true] at hc
      cases memWidth_eq_of_beq hc.1
      rcases hc.2 with h1 | h2
      · cases bitAddrSpec_eq_of_beq h1; rw [haEval] at hAE; cases Option.some.inj hAE
        rw [haUsz]; exact haFit
      · cases bitAddrSpec_eq_of_beq h2; rw [hbEval] at hAE; cases Option.some.inj hAE
        rw [hbUsz]; exact hbFit
    · rw [hBodyEq.2.2.1, hv.widthSome] at hw; cases Option.some.inj hw
      rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda; cases Option.some.inj hda
      rw [hdEval] at hAE; cases Option.some.inj hAE; rw [hdUsz]; exact hdFit
    · obtain ⟨_, w, dst', op', a, res, hw, hda', hop', haE, hresE, hfitA, hmem'Eq⟩ :=
        hinv'.memInv.2 (hIsStored hinv' (fun _ _ _ _ h => by rw [hOp] at h; cases h))
      rw [hBodyEq.2.2.1, hv.widthSome] at hw; cases Option.some.inj hw
      rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda'; cases Option.some.inj hda'
      rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases Option.some.inj hop'
      rw [hdEval] at haE; cases Option.some.inj haE
      unfold evalBitOpResD at hresE; dsimp only at hresE; rw [haEval, hbEval] at hresE
      dsimp only at hresE
      have haFit' : (aS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
          mem.size := by rw [haUsz]; exact haFit
      have hbFit' : (bS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
          mem.size := by rw [hbUsz]; exact hbFit
      simp only [haFit', hbFit', ↓reduceDIte, Option.some.injEq] at hresE; subst hresE
      subst hmem'Eq
      have hmem'Sz : (storeWidthBA desc.width mem
          (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize
          (evalBitOp bop
            (loadWidthBA desc.width mem (aS + UInt64.ofNat (k * desc.width.bytes)).toUSize haFit'
              hmem)
            (loadWidthBA desc.width mem (bS + UInt64.ofNat (k * desc.width.bytes)).toUSize hbFit'
              hmem))
          hfitA hmem).size = memS.size := hinv'.memSz.trans hmemSz
      have hkw : (k + 1) * desc.width.bytes ≤ nU64.toNat * desc.width.bytes :=
        Nat.mul_le_mul_right desc.width.bytes hkLt
      have hinR : dS.toNat ≤ (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat ∧
          (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
            dS.toNat + (nU64 <<< desc.width.shift.toUInt64).toNat := by rw [hdUsz, hblEq]; omega
      have hdstF : dS.toNat + (nU64 <<< desc.width.shift.toUInt64).toNat ≤ mem.size := by omega
      have hEqD : dOff = (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize :=
        usize_eq_of_toNat_eq (hdOff.trans hdUsz.symm)
      have hEqA : aOff = (aS + UInt64.ofNat (k * desc.width.bytes)).toUSize :=
        usize_eq_of_toNat_eq (haOff.trans haUsz.symm)
      have hEqB : bOff = (bS + UInt64.ofNat (k * desc.width.bytes)).toUSize :=
        usize_eq_of_toNat_eq (hbOff.trans hbUsz.symm)
      have haddD := usize_add_memWidth_bytes hmem (by rw [hdOff]; exact hdFit)
      have haddA := usize_add_memWidth_bytes hmem (by rw [haOff]; exact haFit)
      have haddB := usize_add_memWidth_bytes hmem (by rw [hbOff]; exact hbFit)
      refine ⟨hmem'Sz, ?_⟩; unfold BitRemRel; rw [hOp]
      refine ⟨dst, dS, aS, bS, hd, hex, hio,
        hrd.step_store hfitA hinR hdstF hdd,
        hra.step_store hfitA hinR hdstF hda,
        hrb.step_store hfitA hinR hdstF hdb, hdd, hda, hdb,
        dOff + desc.width.bytes.toUSize, aOff + desc.width.bytes.toUSize,
        bOff + desc.width.bytes.toUSize, by rw [haddD, hdOff, storeWidthBA_size]; omega,
        by rw [haddA, haOff, storeWidthBA_size]; omega,
        by rw [haddB, hbOff, storeWidthBA_size]; omega,
        by omega, by omega, by omega, ?_⟩
      unfold membitBinaryLoopCore at hmo; dsimp only at hmo; rw [hmo]
      have hStEq : storeWidthBA desc.width mem dOff
          (evalBitOp bop (loadWidthBA desc.width mem aOff (by omega) hmem)
            (loadWidthBA desc.width mem bOff (by omega) hmem)) (by omega) hmem =
          storeWidthBA desc.width mem (dS + UInt64.ofNat (k * desc.width.bytes)).toUSize
            (evalBitOp bop
              (loadWidthBA desc.width mem (aS + UInt64.ofNat (k * desc.width.bytes)).toUSize
                haFit' hmem)
              (loadWidthBA desc.width mem (bS + UInt64.ofNat (k * desc.width.bytes)).toUSize
                hbFit' hmem))
            hfitA hmem :=
        storeWidthBA_congr hEqD
          (by rw [loadWidthBA_congr (h2 := haFit') hEqA, loadWidthBA_congr (h2 := hbFit') hEqB])
      exact membitBinaryLoopCore_congr rfl rfl rfl hStEq
  | bitScan pred arr arg fOff =>
    unfold BitRemRel at hrem; rw [hOp] at hrem hcovE hcovI hopI
    obtain ⟨argV, aS, hd, hmemEqS, hmo, hra, heg, aOff, hfa, haOff, hsc⟩ := hrem
    subst hmemEqS
    simp only [memBitOpInvariant, Bool.and_eq_true] at hopI
    obtain ⟨haSome, haEval, haUsz, haFit, _⟩ := hra.at_k hopI.1 hunwr hkLt hidx hidxK
    have heg' : evalInvD hi mem hmem arg = some argV :=
      (evalInvExpr_slots_agree (invExprInvariant_to_slots hopI.2)
        (fun _ h => congrArg some (hunwr _ h.1 h.2))).trans heg
    have hEqA : aOff = (aS + UInt64.ofNat (k * desc.width.bytes)).toUSize :=
      usize_eq_of_toNat_eq (haOff.trans haUsz.symm)
    refine ⟨fun sP disp hx => ?_, fun wL srcL a hx hAE => ?_,
      (fun _ _ _ _ _ _ hda _ _ => by rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda; cases hda),
      fun {hi' mem'} hinv' => ?_,
      fun {w' pred' arr' arg' fOff' a' v' argV' pcF hiF} hscB _ hw' hop' haE' hargE' hvLd' hprT
          hpcF _ hpreF => ?_⟩
    · have hc := hcovI (sP, disp) (hBodyEq.2.2.2.2.2.2.1 ▸ hx)
      rw [hd] at hc; simp only [Bool.false_or, Bool.or_eq_true] at hc
      rcases hc with hc1 | hc2
      · exact bitAddrHasLoad8_eval_isSome hc1 haSome
      · exact invExprHasLoad8_eval_isSome hc2 (by simp [evalInvD] at heg'; simp [heg'])
    · have hc := hcovE (wL, srcL) (hBodyEq.2.2.2.2.2.1 ▸ hx); simp only at hc
      obtain ⟨rfl, rfl⟩ := And.intro (memWidth_eq_of_beq hc.1) (bitAddrSpec_eq_of_beq hc.2)
      rw [haEval] at hAE; cases Option.some.inj hAE; rw [haUsz]; exact haFit
    · have hscT : stBody.scanned = true := by
        rcases hv.stOrSc with hst | hsc'
        · exfalso
          obtain ⟨_, _, _, _, _, _, _, hda', _⟩ := hinv'.memInv.2 (hBodyEq.1.trans hst)
          rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda'; cases hda'
        · exact hBodyEq.2.1.trans hsc'
      obtain ⟨_, hmem'Eq, w', pred', arr', arg', fOff', a', v', argV', hw', _, hop', haE', hargE',
        ⟨_, hv'⟩, hprF⟩ := hinv'.scanInv hscT
      rw [hBodyEq.2.2.1, hv.widthSome] at hw'; cases Option.some.inj hw'
      rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases Option.some.inj hop'
      rw [haEval] at haE'; cases Option.some.inj haE'
      rw [heg'] at hargE'; cases Option.some.inj hargE'
      have hvEq : loadWidthBA desc.width mem aOff (by omega) hmem = v' := by rw [hv']; congr 1
      have haddA := usize_add_memWidth_bytes hmem (by rw [haOff]; exact haFit)
      refine ⟨hmem'Eq ▸ rfl, ?_⟩; unfold BitRemRel; rw [hOp]
      refine ⟨argV, aS, hd, hmem'Eq, hmo, hmem'Eq ▸ hra, hmem'Eq ▸ heg,
        aOff + desc.width.bytes.toUSize, by rw [hmem'Eq, haddA, haOff]; omega, by omega, ?_⟩
      unfold membitScanLoopCore at hsc; dsimp only at hsc
      rw [hvEq, hprF] at hsc; simp only [Bool.false_eq_true, ↓reduceIte] at hsc
      subst hmem'Eq; exact hsc
    · rw [hBodyEq.2.2.1, hv.widthSome] at hw'; cases Option.some.inj hw'
      rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases Option.some.inj hop'
      rw [haEval] at haE'; cases Option.some.inj haE'
      rw [heg'] at hargE'; cases Option.some.inj hargE'
      obtain ⟨_, hv'⟩ := hvLd'
      have hvEq : loadWidthBA desc.width mem aOff (by omega) hmem = v' := by rw [hv']; congr 1
      unfold membitScanLoopCore at hsc; dsimp only at hsc
      rw [hvEq, hprT] at hsc; simp only [↓reduceIte] at hsc
      obtain ⟨hexF, hiOutF⟩ := hsc
      obtain ⟨_, _, hlivePre⟩ := hv.scanLive pred arr arg fOff hOp
      have htg : desc.targetOff ex = fOff := by
        rw [hexF]; unfold MemBitKernelDesc.targetOff; rw [hOp]
      refine ⟨hexF, hiOutF, hmo, htg ▸ hpcF, fun s hs hlv => ?_⟩
      rw [htg] at hlv; obtain ⟨hpreS, hwrS⟩ := hlivePre s.toNat hs hlv
      rw [hpreF s hs (by rw [hBodyEq.2.2.2.2.2.2.2 hscB]; exact hpreS)]
      by_cases hsi : s = desc.sIdx
      · subst hsi; simp [hv.sIdxEq, hidx, hiOutF]
      · simp only [hsi, ↓reduceIte]
        exact hunwr s hs (hwrS (fun h => hsi (hv.sIdxEq ▸ UInt16.toNat.inj h)))

private theorem memBitKernel_unrot_loop
    {P fn slice liveIn desc hiS memS i0 nU64 iEnd ex iOut memOut}
    {hdr : Nat} {hinfo : MemHeaderInfo} {stEnd : BitSymState}
    (ld : BitLoopData P fn slice desc hiS memS i0 nU64 iEnd)
    (hmemL : hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr)
    (heval : evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initBitSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd)
    (hv : BitValProps fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx hinfo.lim hinfo.inclusive
      false hinfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k < nU64.toNat →
      loopCond hinfo.inclusive (i0 + UInt64.ofNat k) (evalBitLimD hinfo.lim hiS) = true)
    (hcondF : loopCond hinfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalBitLimD hinfo.lim hiS) = false) :
    ∀ (rem k : Nat) (_hk : k + rem = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiS.size)
      (hmemSz : mem.size = memS.size) (_hidx : bGetSlotD hi hinfo.sIdx = i0 + UInt64.ofNat k)
      (_hunwr : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        bGetSlotD hi s = bGetSlotD hiS s)
      (_hrem : BitRemRel desc hiS memS ld.memS_lt i0 nU64 iEnd ex iOut memOut k rem mem hmemSz),
      BitLoopGoal P fn liveIn desc hiS ex iOut memOut pc hi mem := by
  have hlimAgree : ∀ hi,
      (∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        bGetSlotD hi s = bGetSlotD hiS s) →
      evalBitLimD hinfo.lim hi = evalBitLimD hinfo.lim hiS := fun hi hu => by
    cases hl : hinfo.lim with
    | imm _ => rfl
    | slot sL => obtain ⟨hsL, hwL⟩ := hv.limInv sL hl; exact hu sL hsL hwL
  have hcmpWr : ∀ hc, hinfo.hCmp? = some hc → stEnd.written.getD hc.toNat false = true :=
    fun hc hC => by
      have hhcLt := (hv.hCmpOk hc hC).2.1
      have htr := evalBitBody_trace (ns := fn.numSlots.toNat)
        (by simp [initBitSymState, hC, hhcLt, Array.set!, Array.setIfInBounds])
        (fun h => by cases h) (fun h => by cases h) heval
      exact htr.2.2.2.2.2.1 hc.toNat (by simp [initBitSymState, hC, hhcLt])
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    have hmem : mem.size < USize.size := hmemSz.symm ▸ ld.memS_lt
    have hkN : k = nU64.toNat := by omega
    obtain ⟨_, _, _, pcE, hiE, hpcE, hsH, hESz, hagH⟩ := matchMemHeaders?_exec_bit ld.wf ld.bound
      ld.hslice (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS_lt) hmem hmemL hv.sIdxLt
      (fun sL h => (hv.limInv sL h).1) (fun hc h => (hv.hCmpOk hc h).2.1) hpc
    rw [hidx, hkN, hlimAgree hi hunwr, hcondF] at hpcE
    simp only [Bool.false_eq_true, ↓reduceIte] at hpcE
    obtain ⟨rfl, rfl, rfl⟩ := bitRemRel_zero_done hrem
    refine ⟨pcE, hiE, by simpa [MemBitKernelDesc.targetOff, hv.exitEq] using hpcE, hsH,
      hESz.trans hhiSz, fun s hs hlv => ?_⟩
    have hlvE : (liveIn.getD hinfo.exitOff #[]).getD s.toNat false = true := by
      simpa [MemBitKernelDesc.targetOff, hv.exitEq] using hlv
    by_cases hsi : s = desc.sIdx
    · subst hsi; rw [hagH desc.sIdx hs (fun h => (hv.hCmpOk desc.sIdx h).1 hv.sIdxEq)]
      rw [hv.sIdxEq, hidx, hkN, UInt64.ofNat_toNat, ld.iEndEq]; simp
    · simp only [hsi, ↓reduceIte]
      have hne : s.toNat ≠ hinfo.sIdx.toNat := fun h => hsi (hv.sIdxEq ▸ UInt16.toNat.inj h)
      have hwrF : stEnd.written.getD s.toNat false = false := by
        cases hw : stEnd.written.getD s.toNat false
        · rfl
        · exfalso; have := (hv.writtenDead s.toNat hs hw hne).2; rw [hlvE] at this; cases this
      rw [hagH s hs (fun h => by rw [hcmpWr s h] at hwrF; cases hwrF)]
      exact hunwr s hs hwrF
  | succ rem' ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    have hmem : mem.size < USize.size := hmemSz.symm ▸ ld.memS_lt
    obtain ⟨hhdrLt, _, _, pcB, hiB, hpcB, hsH, hBSz, hagH⟩ := matchMemHeaders?_exec_bit ld.wf
      ld.bound ld.hslice (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS_lt) hmem hmemL hv.sIdxLt
      (fun sL h => (hv.limInv sL h).1) (fun hc h => (hv.hCmpOk hc h).2.1) hpc
    rw [hidx, hlimAgree hi hunwr, hcondT k (by omega)] at hpcB; simp only [↓reduceIte] at hpcB
    obtain ⟨hinvLd, helemLd, hdstOk, hRemNext, hFound⟩ := bitIter_loads_and_step ld hv
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ hk hmemSz hidx hunwr hrem
    have hbody := (evalBitBody_exec (hi0 := hi) (mem0 := mem) (hmem0 := hmem) ld.wf ld.bound
      ld.hslice (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS_lt) hhdrLt hinvLd helemLd hdstOk
      slice.size hinfo.bodyOff _ pcB hiB mem heval hpcB
      (initBitSymState_inv hv.nsLe hBSz hmem (fun s hs hne => hagH s hs hne))).1 rfl
    rcases hbody with ⟨pcN, hiN, memN, hpcN, hsB, hinvN⟩ |
      ⟨hscE, hstEF, w, pred, arr, arg, fOff, a, v, argV, pcF, hiF, hw', hop', haE', hargE',
       hvLd', hprT, hpcF, hsF, hFSz, hpreF⟩
    · obtain ⟨hmemNSz, hremN⟩ := hRemNext hinvN
      have hidxN : bGetSlotD hiN hinfo.sIdx = i0 + UInt64.ofNat (k + 1) := by
        have hS := hinvN.sem hinfo.sIdx hv.sIdxLt; rw [hv.nextIdx] at hS
        rw [hS.2, hidx]; exact (ld.stepI k (by omega)).2
      obtain ⟨pcE, hiE, hpcE, hsRest, hESz, hliveE⟩ := ih (k + 1) (by omega) pcN hiN memN hpcN
        (hinvN.hiSz.trans hhiSz) hmemNSz hidxN
        (fun s hs hu => (hinvN.unwr s hs hu).trans (hunwr s hs hu)) hremN
      exact ⟨pcE, hiE, hpcE, .trans hsH (.trans hsB hsRest), hESz, hliveE⟩
    · obtain ⟨_, _, hmo, hpcF', hliveF⟩ :=
        hFound hscE hstEF hw' hop' haE' hargE' hvLd' hprT hpcF hFSz hpreF
      exact ⟨pcF, hiF, hpcF', by rw [hmo]; exact .trans hsH hsF, hFSz.trans hhiSz, hliveF⟩

private theorem memBitKernel_rot_loop {P fn slice liveIn desc hiS memS i0 nU64 iEnd ex iOut memOut}
    {hdr latch : Nat} {linfo : MemRotLatchInfo} {stBody stEnd : BitSymState}
    (ld : BitLoopData P fn slice desc hiS memS i0 nU64 iEnd)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (heval : evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initBitSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepBitRotLatchSym linfo stBody = some stEnd)
    (hv : BitValProps fn liveIn hdr hdr linfo.exitOff linfo.sIdx linfo.lim linfo.inclusive
      true linfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k + 1 < nU64.toNat →
      loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalBitLimD linfo.lim hiS) = true)
    (hcondF : loopCond linfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalBitLimD linfo.lim hiS) = false) :
    ∀ (rem k : Nat) (_hk : k + (rem + 1) = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiS.size)
      (hmemSz : mem.size = memS.size) (_hidx : bGetSlotD hi linfo.sIdx = i0 + UInt64.ofNat k)
      (_hunwr : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        bGetSlotD hi s = bGetSlotD hiS s)
      (_hrem : BitRemRel desc hiS memS ld.memS_lt i0 nU64 iEnd ex iOut memOut k (rem + 1) mem
        hmemSz),
      BitLoopGoal P fn liveIn desc hiS ex iOut memOut pc hi mem := by
  have hszB := evalBitBody_trace (ns := fn.numSlots.toNat)
    (by simp [initBitSymState]) (fun h => by cases h) (fun h => by cases h) heval
  have hBodyP :
      (stBody.stored = stEnd.stored ∧ stBody.scanned = stEnd.scanned ∧
       stBody.width? = stEnd.width? ∧ stBody.dstAddr? = stEnd.dstAddr? ∧
       stBody.op? = stEnd.op? ∧ stBody.elemLoads = stEnd.elemLoads ∧
       stBody.invLoads = stEnd.invLoads ∧
       (stBody.scanned = true → stBody.writtenPreScan = stEnd.writtenPreScan)) ∧
      (∀ v, stBody.written.getD v false = true → stEnd.written.getD v false = true) ∧
      (∀ hc, linfo.hCmp? = some hc → stEnd.written.getD hc.toNat false = true) ∧
      (linfo.isIncJlt = true →
        stBody.slots.getD linfo.sIdx.toNat .unk = .inv (.slot linfo.sIdx) ∧ desc.idx32 = false ∧
        stEnd.written.getD linfo.sIdx.toNat false = true) ∧
      (linfo.isIncJlt = false →
        stBody.slots.getD linfo.sIdx.toNat .unk = .nextIdx linfo.sIdx desc.idx32) := by
    have hSz := And.intro hszB.1 (And.intro hszB.2.1 hszB.2.2.1)
    have fromSet : ∀ {s v}, stBody.setSlot s v = some stEnd →
        (stBody.stored = stEnd.stored ∧ stBody.scanned = stEnd.scanned ∧
         stBody.width? = stEnd.width? ∧ stBody.dstAddr? = stEnd.dstAddr? ∧
         stBody.op? = stEnd.op? ∧ stBody.elemLoads = stEnd.elemLoads ∧
         stBody.invLoads = stEnd.invLoads ∧
         (stBody.scanned = true → stBody.writtenPreScan = stEnd.writtenPreScan)) ∧
        (∀ u, stBody.written.getD u false = true → stEnd.written.getD u false = true) ∧
        stEnd.written.getD s.toNat false = true := fun h => by
      obtain ⟨_, _, _, h3, hst, hsc, hel, hil, hw, hda, hop, _, hgW, hgP⟩ := bitSetSlot_props hSz h
      refine ⟨⟨hst.symm, hsc.symm, hw.symm, hda.symm, hop.symm, hel.symm, hil.symm, fun ht => ?_⟩,
        fun u hu => by rw [hgW]; split <;> first | rfl | exact hu, by rw [hgW]; simp⟩
      apply Array.ext (by rw [h3, hSz.2.2])
      intro j hj1 hj2; have hgj := hgP j
      simp only [ht, ↓reduceIte, Array.getD, hj1, hj2, ↓reduceDIte] at hgj; exact hgj.symm
    unfold stepBitRotLatchSym at hsym
    cases hinc : linfo.isIncJlt with
    | true =>
      rw [hinc] at hsym; simp only [↓reduceIte] at hsym
      split at hsym; rotate_left; cases hsym
      rename_i hsi
      have hSlotEq : stBody.slots.getD linfo.sIdx.toNat .unk = .inv (.slot linfo.sIdx) := by
        cases hv0 : stBody.slots.getD linfo.sIdx.toNat .unk <;> rw [hv0] at hsi <;> try cases hsi
        rename_i e; cases e <;> try cases hsi
        exact congrArg (BitSymVal.inv ∘ InvExpr.slot) (beq_iff_eq.mp hsi)
      have hni := hv.nextIdx
      rw [(bitSetSlot_props hSz hsym).2.2.2.2.2.2.2.2.2.2.2.1] at hni
      simp only [↓reduceIte, BitSymVal.nextIdx.injEq] at hni
      have hnoCmp : linfo.hCmp? = none := by
        unfold matchMemRotLatch? at hm; split at hm; rotate_left; cases hm
        split at hm <;> try
          (split at hm; rotate_left; cases hm; injection hm with he; subst he; simp_all)
        · split at hm; rotate_left; cases hm; split at hm; rotate_left; cases hm
          split at hm; rotate_left; cases hm; injection hm with he; subst he; simp at hinc
        · split at hm; rotate_left; cases hm; split at hm; rotate_left; cases hm
          split at hm; rotate_left; cases hm; injection hm with he; subst he; simp at hinc
        · cases hm
      obtain ⟨h1, h2, h3⟩ := fromSet hsym
      exact ⟨h1, h2, (fun _ h => by rw [hnoCmp] at h; cases h), fun _ => ⟨hSlotEq, hni.2.symm, h3⟩,
        fun h => by cases h⟩
    | false =>
      rw [hinc] at hsym; simp only [Bool.false_eq_true, ↓reduceIte] at hsym
      cases hhc : linfo.hCmp? with
      | none =>
        rw [hhc] at hsym; cases Option.some.inj hsym
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun _ h => h,
          (fun _ h => by cases h), (fun h => by cases h), fun _ => hv.nextIdx⟩
      | some hc =>
        rw [hhc] at hsym; obtain ⟨h1, h2, h3⟩ := fromSet hsym
        have hne : linfo.sIdx.toNat ≠ hc.toNat :=
          fun h => (hv.hCmpOk hc hhc).1 (UInt16.toNat.inj h).symm
        have hni := hv.nextIdx
        rw [(bitSetSlot_props hSz hsym).2.2.2.2.2.2.2.2.2.2.2.1] at hni
        simp only [hne, ↓reduceIte] at hni
        exact ⟨h1, h2, (fun _ h => by cases Option.some.inj h; exact h3),
          (fun h => by cases h), fun _ => hni⟩
  have hlatchLt := matchMemRotLatch?_latch_lt hm
  have hstepOne : ∀ (k rem' : Nat) (hk : k + (rem' + 1) = nU64.toNat) (pc : USize)
      (hi mem : ByteArray) (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiS.size)
      (hmemSz : mem.size = memS.size) (_hidx : bGetSlotD hi linfo.sIdx = i0 + UInt64.ofNat k)
      (_hunwr : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        bGetSlotD hi s = bGetSlotD hiS s)
      (_hrem : BitRemRel desc hiS memS ld.memS_lt i0 nU64 iEnd ex iOut memOut k (rem' + 1) mem
        hmemSz),
      BitLoopGoal P fn liveIn desc hiS ex iOut memOut pc hi mem ∨
      ∃ (pcN : USize) (hiN memN : ByteArray) (hmemNSz : memN.size = memS.size),
        pcN.toNat = fn.entry.toNat +
          (if loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalBitLimD linfo.lim hiS)
           then hdr else linfo.exitOff) ∧
        BitSteps P pc hi mem pcN hiN memN ∧ hiN.size = hiS.size ∧
        bGetSlotD hiN linfo.sIdx = i0 + UInt64.ofNat (k + 1) ∧
        (∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
          bGetSlotD hiN s = bGetSlotD hiS s) ∧
        BitRemRel desc hiS memS ld.memS_lt i0 nU64 iEnd ex iOut memOut (k + 1) rem' memN
          hmemNSz := by
    intro k rem' hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    have hmem : mem.size < USize.size := hmemSz.symm ▸ ld.memS_lt
    obtain ⟨hinvLd, helemLd, hdstOk, hRemNext, hFound⟩ :=
      bitIter_loads_and_step ld hv hBodyP.1 hk hmemSz hidx hunwr hrem
    have hbody := (evalBitBody_exec (hi0 := hi) (mem0 := mem) (hmem0 := hmem) ld.wf ld.bound
      ld.hslice (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS_lt) hlatchLt hinvLd helemLd hdstOk
      slice.size hdr _ pc hi mem heval hpc
      (initBitSymState_inv hv.nsLe rfl hmem (fun _ _ _ => rfl))).2 rfl
    have hdoLatch : ∀ {pcL hiL memL}, pcL.toNat = fn.entry.toNat + linfo.latchOff →
        (BitSteps P pc hi mem pcL hiL memL ∨ (pcL = pc ∧ hiL = hi ∧ memL = mem)) →
        BitSymInv fn.numSlots.toNat linfo.sIdx hi mem hmem stBody hiL memL →
        BitLoopGoal P fn liveIn desc hiS ex iOut memOut pc hi mem ∨
        ∃ (pcN : USize) (hiN memN : ByteArray) (hmemNSz : memN.size = memS.size),
          pcN.toNat = fn.entry.toNat +
            (if loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalBitLimD linfo.lim hiS)
             then hdr else linfo.exitOff) ∧
          BitSteps P pc hi mem pcN hiN memN ∧ hiN.size = hiS.size ∧
          bGetSlotD hiN linfo.sIdx = i0 + UInt64.ofNat (k + 1) ∧
          (∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
            bGetSlotD hiN s = bGetSlotD hiS s) ∧
          BitRemRel desc hiS memS ld.memS_lt i0 nU64 iEnd ex iOut memOut (k + 1) rem' memN
            hmemNSz :=
      fun {pcL hiL memL} hpcL hstB hinvB => by
      obtain ⟨hmemLSz, hremN⟩ := hRemNext hinvB
      have hmemL : memL.size < USize.size := hmemLSz.symm ▸ ld.memS_lt
      have hhiLSz : hiL.size = hiS.size := hinvB.hiSz.trans hhiSz
      obtain ⟨_, _, _, pcN, hiN, hpcN, hsL, hNSz, hiNIdx, hagL⟩ :=
        matchMemRotLatch?_exec_bit ld.wf ld.bound ld.hslice (hhiLSz.symm ▸ ld.ns)
          (hhiLSz.symm ▸ ld.hiS_lt) hmemL hm hv.sIdxLt (fun sL h => (hv.limInv sL h).1)
          (fun hc h => (hv.hCmpOk hc h).2.1) hpcL
      have hstepK := (ld.stepI k (by omega)).2
      have hiNextEq : (if linfo.isIncJlt then bGetSlotD hiL linfo.sIdx + 1
          else bGetSlotD hiL linfo.sIdx) = i0 + UInt64.ofNat (k + 1) := by
        cases hinc : linfo.isIncJlt with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hSl, h32, _⟩ := hBodyP.2.2.2.1 hinc
          have hS := hinvB.sem linfo.sIdx hv.sIdxLt; rw [hSl] at hS
          unfold BitSymValSem evalInvD evalInvExpr getSlotOptD at hS
          rw [(Option.some.inj hS.2).symm.trans hidx]; rw [h32] at hstepK; exact hstepK
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hS := hinvB.sem linfo.sIdx hv.sIdxLt; rw [hBodyP.2.2.2.2 hinc] at hS
          rw [hS.2, hidx]; exact hstepK
      have hlimL : evalBitLimD linfo.lim hiL = evalBitLimD linfo.lim hiS := by
        cases hl : linfo.lim with
        | imm _ => rfl
        | slot sL =>
          obtain ⟨hsL, hwL⟩ := hv.limInv sL hl
          have hwB : stBody.written.getD sL.toNat false = false := by
            cases hw0 : stBody.written.getD sL.toNat false
            · rfl
            · exfalso; rw [hBodyP.2.1 sL.toNat hw0] at hwL; cases hwL
          exact (hinvB.unwr sL hsL hwB).trans (hunwr sL hsL hwL)
      rw [hiNextEq, hlimL] at hpcN; rw [hiNextEq] at hiNIdx
      have hsteps1 : BitSteps P pc hi mem pcN hiN memL := by
        rcases hstB with hloc | ⟨rfl, rfl, rfl⟩; exact .trans hloc hsL; exact hsL
      right
      refine ⟨pcN, hiN, memL, hmemLSz, hpcN, hsteps1, hNSz.trans hhiLSz, hiNIdx,
        fun s hs hu => ?_, hremN⟩
      have hwB : stBody.written.getD s.toNat false = false := by
        cases hw0 : stBody.written.getD s.toNat false
        · rfl
        · exfalso; rw [hBodyP.2.1 s.toNat hw0] at hu; cases hu
      have hneI : s ≠ linfo.sIdx := fun h => by
        subst h
        cases hinc : linfo.isIncJlt with
        | true => rw [(hBodyP.2.2.2.1 hinc).2.2] at hu; cases hu
        | false =>
          have h1 : bGetSlotD hiL linfo.sIdx = i0 + UInt64.ofNat k :=
            (hinvB.unwr linfo.sIdx hs hwB).trans hidx
          have h2 : bGetSlotD hiL linfo.sIdx = i0 + UInt64.ofNat (k + 1) := by
            simpa [hinc] using hiNextEq
          have h3 : (i0 + UInt64.ofNat k) = (i0 + UInt64.ofNat k) + 1 := by
            calc i0 + UInt64.ofNat k = bGetSlotD hiL linfo.sIdx := h1.symm
              _ = i0 + UInt64.ofNat (k + 1) := h2
              _ = i0 + UInt64.ofNat k + 1 := by rw [UInt64.ofNat_add, ← UInt64.add_assoc]; rfl
          generalize i0 + UInt64.ofNat k = x at h3
          have h4 := congrArg UInt64.toNat h3
          rw [UInt64.toNat_add] at h4
          change x.toNat = (x.toNat + 1) % 2 ^ 64 at h4
          have hlt := x.toNat_lt; omega
      rw [hagL s hs hneI (fun h => by rw [hBodyP.2.2.1 s h] at hu; cases hu)]
      exact (hinvB.unwr s hs hwB).trans (hunwr s hs hu)
    rcases hbody with ⟨hEqOff, rfl, hinvB⟩ |
      (⟨pcL, hiL, memL, hpcL, hsB, hinvB⟩ |
       ⟨hscE, hstEF, w, pred, arr, arg, fOff, a, v, argV, pcF, hiF, hw', hop', haE', hargE',
        hvLd', hprT, hpcF, hsF, hFSz, hpreF⟩)
    · exact hdoLatch (by rw [hpc, hEqOff]) (Or.inr ⟨rfl, rfl, rfl⟩) hinvB
    · exact hdoLatch hpcL (Or.inl hsB) hinvB
    · left
      obtain ⟨_, _, hmo, hpcF', hliveF⟩ :=
        hFound hscE hstEF hw' hop' haE' hargE' hvLd' hprT hpcF hFSz hpreF
      exact ⟨pcF, hiF, hpcF', by rw [hmo]; exact hsF, hFSz.trans hhiSz, hliveF⟩
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    rcases hstepOne k 0 hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem with hgoal |
      ⟨pcE, hiE, memE, hmemESz, hpcE, hs1, hESz, hiEIdx, hunwrE, hremE⟩
    · exact hgoal
    · have hk1 : k + 1 = nU64.toNat := by omega
      rw [hk1, hcondF] at hpcE; simp only [Bool.false_eq_true, ↓reduceIte] at hpcE
      obtain ⟨rfl, rfl, rfl⟩ := bitRemRel_zero_done hremE
      refine ⟨pcE, hiE, by simpa [MemBitKernelDesc.targetOff, hv.exitEq] using hpcE, hs1, hESz,
        fun s hs hlv => ?_⟩
      have hlvE : (liveIn.getD linfo.exitOff #[]).getD s.toNat false = true := by
        simpa [MemBitKernelDesc.targetOff, hv.exitEq] using hlv
      by_cases hsi : s = desc.sIdx
      · subst hsi; rw [hv.sIdxEq, hiEIdx, hk1, UInt64.ofNat_toNat, ld.iEndEq]; simp
      · simp only [hsi, ↓reduceIte]
        have hne : s.toNat ≠ linfo.sIdx.toNat := fun h => hsi (hv.sIdxEq ▸ UInt16.toNat.inj h)
        have hwrF : stEnd.written.getD s.toNat false = false := by
          cases hw : stEnd.written.getD s.toNat false
          · rfl
          · exfalso; have := (hv.writtenDead s.toNat hs hw hne).2; rw [hlvE] at this; cases this
        exact hunwrE s hs hwrF
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    rcases hstepOne k (r + 1) hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem with hgoal |
      ⟨pcN, hiN, memN, hmemNSz, hpcN, hs1, hNSz, hiNIdx, hunwrN, hremN⟩
    · exact hgoal
    · rw [hcondT k (by omega)] at hpcN; simp only [↓reduceIte] at hpcN
      obtain ⟨pcE, hiE, hpcE, hsRest, hESz, hliveE⟩ :=
        ih (k + 1) (by omega) pcN hiN memN hpcN hNSz hmemNSz hiNIdx hunwrN hremN
      exact ⟨pcE, hiE, hpcE, .trans hs1 hsRest, hESz, hliveE⟩

/-! ## 5. End-to-End Wave-2 Soundness & `FrameLiveRel` Refinement -/

private theorem execMemBitKernelHi_unpack {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {incl isRot : Bool}
    {hCmp? : Option Slot} {stEnd : BitSymState} {desc : MemBitKernelDesc}
    {hi mem hi' mem' : ByteArray} {ex : MemBitExit} {hhi : hi.size < USize.size}
    (hv : BitValProps fn liveIn hdr bodyOff exitOff sIdx lim incl isRot hCmp? stEnd desc)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemBitKernelHi desc hi mem hhi = some (ex, hi', mem')) :
    ∃ (hmem : mem.size < USize.size) (nU64 iEnd iOut : UInt64),
      hi'.size = hi.size ∧ mem'.size = mem.size ∧
      (∀ s : Slot, bGetSlotD hi' s = if s = desc.sIdx then iOut else bGetSlotD hi s) ∧
      computeTripCount? (bGetSlotD hi desc.sIdx) (evalBitLimD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
      ((nU64 = 0 ∧ ex = .done ∧ iOut = bGetSlotD hi desc.sIdx ∧ mem' = mem) ∨
       (0 < nU64.toNat ∧
        BitRemRel desc hi mem hmem (bGetSlotD hi desc.sIdx) nU64 iEnd ex iOut mem'
          0 nU64.toNat mem rfl)) := by
  unfold execMemBitKernelHi at hrun
  split at hrun; rotate_left; cases hrun
  rename_i hsIdx; dsimp only at hrun
  have hread : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (if hs : s.toNat * 8 + 7 < hi.size then some (Frame.get hi s hs hhi) else none) =
        getSlotOptD hi s := fun s hs => by
    have hok : s.toNat * 8 + 7 < hi.size := bSlotOk_of_lt hns hs
    dsimp only [getSlotOptD]; simp only [hok, ↓reduceDIte, bGetSlotD_eq hok hhi]
  have hreadFn : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (fun s => if hs : s.toNat * 8 + 7 < hi.size then some (Frame.get hi s hs hhi) else none) s =
        getSlotOptD hi s := hread
  have hreadInv : ∀ {e}, invExprInvariant stEnd.written fn.numSlots.toNat e = true →
      InvSlotsP (fun s => s.toNat < fn.numSlots.toNat) e :=
    fun h => invSlotsP_mono (fun _ hx => hx.1) (invExprInvariant_to_slots h)
  have hreadAddr : ∀ {a}, bitAddrInvariant stEnd.written fn.numSlots.toNat a = true →
      AddrSlotsP (fun s => s.toNat < fn.numSlots.toNat) a :=
    fun h => addrSlotsP_mono (fun _ hx => hx.1) (bitAddrInvariant_to_slots h)
  cases hcore : runMemBitCore desc
      (fun s => if hs : s.toNat * 8 + 7 < hi.size then some (Frame.get hi s hs hhi) else none)
      mem with
  | none => rw [hcore] at hrun; cases hrun
  | some r =>
    rcases r with ⟨ex0, iOut, mOut⟩
    rw [hcore] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    unfold runMemBitCore at hcore; split at hcore; rotate_left; cases hcore
    rename_i hmem; dsimp only at hcore
    split at hcore; rotate_left; cases hcore
    rename_i i0' limVal' hi0' hlimV'
    have hi0Eq : i0' = bGetSlotD hi desc.sIdx := by
      rw [hread desc.sIdx (hv.sIdxEq ▸ hv.sIdxLt)] at hi0'
      exact (Option.some.inj hi0').symm
    have hlimEq : limVal' = evalBitLimD desc.lim hi := by
      cases hl : desc.lim with
      | imm v => rw [hl] at hlimV'; exact (Option.some.inj hlimV').symm
      | slot sL =>
        rw [hl] at hlimV'; dsimp only at hlimV'
        rw [hread sL (hv.limInv sL (hv.limEq ▸ hl)).1] at hlimV'
        exact (Option.some.inj hlimV').symm
    subst hi0Eq; subst hlimEq
    split at hcore; · cases hcore
    rename_i nU64 iEnd htc
    have hhi'Sz : (Frame.set hi desc.sIdx iOut hsIdx hhi).size = hi.size := Frame.set_size ..
    have hhi'Sl : ∀ s : Slot, bGetSlotD (Frame.set hi desc.sIdx iOut hsIdx hhi) s =
        if s = desc.sIdx then iOut else bGetSlotD hi s := fun s => bGetSlotD_set hsIdx hhi
    by_cases hn0 : (nU64 == 0) = true
    · simp only [hn0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcore
      obtain ⟨rfl, rfl, rfl⟩ := hcore
      exact ⟨hmem, nU64, iEnd, bGetSlotD hi desc.sIdx, hhi'Sz, rfl, hhi'Sl, htc,
        Or.inl ⟨beq_iff_eq.mp hn0, rfl, rfl, rfl⟩⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hcore
      have hnPos : 0 < nU64.toNat := by
        have : nU64 ≠ 0 := fun h => hn0 (beq_iff_eq.mpr h)
        exact Nat.pos_of_ne_zero fun h => this (UInt64.toNat.inj h)
      have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
      have htoUsz : ∀ x : UInt64, x.toNat ≤ mem.size → x.toUSize.toNat = x.toNat :=
        fun x hx => by rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]
      have hopI := hv.opInv; have hdstI := hv.dstInv
      cases hOp : desc.op with
      | bitScan pred arr arg fOff =>
        rw [hOp] at hcore hopI; dsimp only at hcore
        simp only [memBitOpInvariant, Bool.and_eq_true] at hopI
        rw [evalBitAddrSpec_slots_agree (hreadAddr hopI.1) hreadFn,
          evalInvExpr_slots_agree (hreadInv hopI.2) hreadFn] at hcore
        cases hea : evalBitAddrSpec? (getSlotOptD hi) mem hmem arr with
        | none => rw [hea] at hcore; cases hcore
        | some pA =>
          cases heg : evalInvExpr (getSlotOptD hi) mem hmem arg with
          | none => rw [hea, heg] at hcore; cases hcore
          | some argV =>
            rw [hea, heg] at hcore; dsimp only at hcore
            split at hcore; · cases hcore
            rename_i arrStart hra
            have hfitA := checkAddrRangeU64_fit hmem hra
            have huszA := htoUsz arrStart (by omega)
            split at hcore
            · rename_i j hsc
              simp only [Option.some.injEq, Prod.mk.injEq] at hcore
              obtain ⟨rfl, rfl, rfl⟩ := hcore
              refine ⟨hmem, nU64, iEnd, _, hhi'Sz, rfl, hhi'Sl, htc, Or.inr ⟨hnPos, ?_⟩⟩
              unfold BitRemRel; rw [hOp]
              exact ⟨argV, arrStart, hdstI.1 pred arr arg fOff hOp, rfl, rfl,
                ⟨pA.1, pA.2, hea, hra⟩, heg, arrStart.toUSize, by rw [huszA]; exact hfitA,
                by simp [huszA], by rw [hsc]; exact ⟨rfl, rfl⟩⟩
            · rename_i hsc
              simp only [Option.some.injEq, Prod.mk.injEq] at hcore
              obtain ⟨rfl, rfl, rfl⟩ := hcore
              refine ⟨hmem, nU64, iEnd, _, hhi'Sz, rfl, hhi'Sl, htc, Or.inr ⟨hnPos, ?_⟩⟩
              unfold BitRemRel; rw [hOp]
              exact ⟨argV, arrStart, hdstI.1 pred arr arg fOff hOp, rfl, rfl,
                ⟨pA.1, pA.2, hea, hra⟩, heg, arrStart.toUSize, by rw [huszA]; exact hfitA,
                by simp [huszA], by rw [hsc]; exact ⟨rfl, rfl⟩⟩
      | memcpy src =>
        rw [hOp] at hcore hopI; dsimp only at hcore
        cases hd : desc.dst? with
        | none => rw [hd] at hcore; cases hcore
        | some dst =>
          rw [hd] at hcore; dsimp only at hcore
          have hD := hreadAddr (hdstI.2.1 dst hd); have hS := hreadAddr hopI
          rw [evalBitAddrSpec_slots_agree hD hreadFn,
            evalBitAddrSpec_slots_agree hS hreadFn] at hcore
          cases hed : evalBitAddrSpec? (getSlotOptD hi) mem hmem dst with
          | none => rw [hed] at hcore; cases hcore
          | some pD =>
            cases hes : evalBitAddrSpec? (getSlotOptD hi) mem hmem src with
            | none => rw [hed, hes] at hcore; cases hcore
            | some pS =>
              rw [hed, hes] at hcore; dsimp only at hcore
              split at hcore; rotate_left; cases hcore
              rename_i dS sS hrd hrs
              rw [bitAddrDisjRange_slots_agree hD hreadFn,
                bitAddrDisjRange_slots_agree hS hreadFn] at hcore
              obtain ⟨hcond, hEq⟩ := ite_some_eq_some hcore
              simp only [Bool.and_eq_true] at hcond
              simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl, rfl⟩ := hEq
              have hfitD := checkAddrRangeU64_fit hmem hrd
              have hfitS := checkAddrRangeU64_fit hmem hrs
              have husz : USize.size ≤ 2 ^ 64 := USize.size_le
              have hno := hcond.1.1
              rw [u64_shl_width_eq desc.width nU64 (by omega)] at hno
              have hseq := runMemCpy_eq_seq desc.width dS sS nU64.toNat mem hmem hfitD hfitS hno
              refine ⟨hmem, nU64, iEnd, iEnd, hhi'Sz, by rw [hseq, seqMemCpyBA_size], hhi'Sl,
                htc, Or.inr ⟨hnPos, ?_⟩⟩
              unfold BitRemRel; rw [hOp]
              exact ⟨dst, dS, sS, hd, rfl, rfl, ⟨pD.1, pD.2, hed, hrd⟩,
                ⟨pS.1, pS.2, hes, hrs⟩, hcond.1.2, hcond.2, by simpa using hfitD,
                by simpa using hfitS, by simpa using hseq⟩
      | bitUnary bop src mask =>
        rw [hOp] at hcore hopI; dsimp only at hcore
        simp only [memBitOpInvariant, Bool.and_eq_true] at hopI
        cases hd : desc.dst? with
        | none => rw [hd] at hcore; cases hcore
        | some dst =>
          rw [hd] at hcore; dsimp only at hcore
          have hD := hreadAddr (hdstI.2.1 dst hd); have hS := hreadAddr hopI.1
          have hM := hreadInv hopI.2
          rw [evalBitAddrSpec_slots_agree hD hreadFn, evalBitAddrSpec_slots_agree hS hreadFn,
            evalInvExpr_slots_agree hM hreadFn] at hcore
          cases hed : evalBitAddrSpec? (getSlotOptD hi) mem hmem dst with
          | none => rw [hed] at hcore; cases hcore
          | some pD =>
            cases hes : evalBitAddrSpec? (getSlotOptD hi) mem hmem src with
            | none => rw [hed, hes] at hcore; cases hcore
            | some pS =>
              cases hem : evalInvExpr (getSlotOptD hi) mem hmem mask with
              | none => rw [hed, hes, hem] at hcore; cases hcore
              | some mV =>
                rw [hed, hes, hem] at hcore; dsimp only at hcore
                split at hcore; rotate_left; cases hcore
                rename_i dS sS hrd hrs
                rw [bitAddrDisjRange_slots_agree hD hreadFn,
                  bitAddrDisjRange_slots_agree hS hreadFn,
                  invExprDisjRange_slots_agree hM hreadFn] at hcore
                obtain ⟨hcond, hEq⟩ := ite_some_eq_some hcore
                simp only [Bool.and_eq_true] at hcond
                simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl, rfl⟩ := hEq
                have hfitD := checkAddrRangeU64_fit hmem hrd
                have hfitS := checkAddrRangeU64_fit hmem hrs
                refine ⟨hmem, nU64, iEnd, iEnd, hhi'Sz, membitUnaryLoopCore_size .., hhi'Sl,
                  htc, Or.inr ⟨hnPos, ?_⟩⟩
                unfold BitRemRel; rw [hOp]
                exact ⟨dst, mV, dS, sS, hd, rfl, rfl, ⟨pD.1, pD.2, hed, hrd⟩,
                  ⟨pS.1, pS.2, hes, hrs⟩, hem, hcond.1.1, hcond.1.2, hcond.2,
                  dS.toUSize, sS.toUSize, _, _,
                  by simp [htoUsz dS (by omega)], by simp [htoUsz sS (by omega)], rfl⟩
      | bitBinary bop srcA srcB =>
        rw [hOp] at hcore hopI; dsimp only at hcore
        simp only [memBitOpInvariant, Bool.and_eq_true] at hopI
        cases hd : desc.dst? with
        | none => rw [hd] at hcore; cases hcore
        | some dst =>
          rw [hd] at hcore; dsimp only at hcore
          have hD := hreadAddr (hdstI.2.1 dst hd); have hA := hreadAddr hopI.1
          have hB := hreadAddr hopI.2
          rw [evalBitAddrSpec_slots_agree hD hreadFn, evalBitAddrSpec_slots_agree hA hreadFn,
            evalBitAddrSpec_slots_agree hB hreadFn] at hcore
          cases hed : evalBitAddrSpec? (getSlotOptD hi) mem hmem dst with
          | none => rw [hed] at hcore; cases hcore
          | some pD =>
            cases hea : evalBitAddrSpec? (getSlotOptD hi) mem hmem srcA with
            | none => rw [hed, hea] at hcore; cases hcore
            | some pA =>
              cases heb : evalBitAddrSpec? (getSlotOptD hi) mem hmem srcB with
              | none => rw [hed, hea, heb] at hcore; cases hcore
              | some pB =>
                rw [hed, hea, heb] at hcore; dsimp only at hcore
                split at hcore; rotate_left; cases hcore
                rename_i dS aS bS hrd hra hrb
                rw [bitAddrDisjRange_slots_agree hD hreadFn,
                  bitAddrDisjRange_slots_agree hA hreadFn,
                  bitAddrDisjRange_slots_agree hB hreadFn] at hcore
                obtain ⟨hcond, hEq⟩ := ite_some_eq_some hcore
                simp only [Bool.and_eq_true] at hcond
                simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl, rfl⟩ := hEq
                have hfitD := checkAddrRangeU64_fit hmem hrd
                have hfitA := checkAddrRangeU64_fit hmem hra
                have hfitB := checkAddrRangeU64_fit hmem hrb
                refine ⟨hmem, nU64, iEnd, iEnd, hhi'Sz, membitBinaryLoopCore_size ..,
                  hhi'Sl, htc, Or.inr ⟨hnPos, ?_⟩⟩
                unfold BitRemRel; rw [hOp]
                exact ⟨dst, dS, aS, bS, hd, rfl, rfl, ⟨pD.1, pD.2, hed, hrd⟩,
                  ⟨pA.1, pA.2, hea, hra⟩, ⟨pB.1, pB.2, heb, hrb⟩,
                  hcond.1.1, hcond.1.2, hcond.2, dS.toUSize, aS.toUSize, bS.toUSize,
                  _, _, _, by simp [htoUsz dS (by omega)], by simp [htoUsz aS (by omega)],
                  by simp [htoUsz bS (by omega)], rfl⟩

private theorem checkMemBitKernelAt_localSteps_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemBitKernelDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {ex : MemBitExit} {hhi : hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemBitKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemBitKernelHi desc hi mem hhi = some (ex, hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.targetOff ex ∧
      BitSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.targetOff ex) #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  have mkAgree : ∀ (hiEnd : ByteArray), hiEnd.size = hi.size → hi'.size = hi.size →
      (liveIn.getD (desc.targetOff ex) #[]).size = fn.numSlots.toNat →
      (∀ s : Slot, s.toNat < fn.numSlots.toNat →
        (liveIn.getD (desc.targetOff ex) #[]).getD s.toNat false = true →
        bGetSlotD hiEnd s = bGetSlotD hi' s) →
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.targetOff ex) #[]) hiEnd hi' :=
    fun hiEnd hESz hhi'Sz hRowSz hag =>
      ⟨hRowSz, hESz.symm ▸ hns, hESz.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
        fun s hs hlv ha hb hza hzb => by
          rw [← bGetSlotD_eq ha hza, ← bGetSlotD_eq hb hzb]; exact (hag s hs hlv).symm⟩
  have targetRowSz : ∀ {hdr bOff eOff sIdx lim incl isRot hCmp? stEnd},
      BitValProps fn liveIn hdr bOff eOff sIdx lim incl isRot hCmp? stEnd desc →
      (liveIn.getD (desc.targetOff ex) #[]).size = fn.numSlots.toNat := fun hv => by
    cases ex with
    | done => simpa [MemBitKernelDesc.targetOff, hv.exitEq] using hv.exitLiveSz
    | found =>
      cases hOp : desc.op with
      | bitScan pred arr arg fOff =>
        simpa [MemBitKernelDesc.targetOff, hOp] using (hv.scanLive pred arr arg fOff hOp).1
      | memcpy _ | bitUnary _ _ _ | bitBinary _ _ _ =>
        simpa [MemBitKernelDesc.targetOff, hOp, hv.exitEq] using hv.exitLiveSz
  rcases checkMemBitKernelAt_cases hchk with
    ⟨hinfo, stEnd, hmemL, heval, hv⟩ | ⟨latch, linfo, stBody, stEnd, hm, heval, hsym, hv⟩
  · obtain ⟨hmem, nU64, iEnd, iOut, hhi'Sz, hmem'Sz, hhi'Sl, htc, hcases⟩ :=
      execMemBitKernelHi_unpack hv hns hrun
    obtain ⟨_, _, hiEndEq, hstepI0, hUnrotTC, _⟩ := computeTripCount?_props htc
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hnPos, hrem0⟩
    · obtain ⟨hcond0, _⟩ := (hUnrotTC hv.rotEq).1 rfl
      obtain ⟨_, _, _, pcE, hiE, hpcE, hsH, hESz, hagH⟩ := matchMemHeaders?_exec_bit hwf hbound
        hslice hns hhi hmem hmemL hv.sIdxLt (fun sL h => (hv.limInv sL h).1)
        (fun hc h => (hv.hCmpOk hc h).2.1) (hv.hdrEq ▸ hpc)
      rw [show loopCond hinfo.inclusive (bGetSlotD hi hinfo.sIdx) (evalBitLimD hinfo.lim hi) =
          false from by rw [← hv.sIdxEq, ← hv.limEq, ← hv.inclEq]; exact hcond0] at hpcE
      simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpcE
      have hcmpDead : ∀ hc, hinfo.hCmp? = some hc →
          (liveIn.getD desc.exitOff #[]).getD hc.toNat false = false := fun hc hC => by
        have hhcLt := (hv.hCmpOk hc hC).2.1
        have htr := evalBitBody_trace (ns := fn.numSlots.toNat)
          (by simp [initBitSymState, hC, hhcLt, Array.set!, Array.setIfInBounds])
          (fun h => by cases h) (fun h => by cases h) heval
        have hwr := htr.2.2.2.2.2.1 hc.toNat (by simp [initBitSymState, hC, hhcLt])
        have hne : hc.toNat ≠ hinfo.sIdx.toNat := fun h => (hv.hCmpOk hc hC).1 (UInt16.toNat.inj h)
        exact hv.exitEq ▸ (hv.writtenDead hc.toNat hhcLt hwr hne).2
      refine ⟨pcE, hiE, by simpa [MemBitKernelDesc.targetOff] using hpcE, hsH,
        mkAgree hiE hESz hhi'Sz (targetRowSz hv) (fun s hs hlv => ?_), hESz, hhi'Sz, rfl⟩
      rw [hhi'Sl s, show (if s = desc.sIdx then bGetSlotD hi desc.sIdx else bGetSlotD hi s) =
          bGetSlotD hi s from by by_cases h : s = desc.sIdx <;> simp [h]]
      exact hagH s hs (fun h => by
        have := hcmpDead s h; simp only [MemBitKernelDesc.targetOff] at hlv
        rw [this] at hlv; cases hlv)
    · obtain ⟨hcondT0, hcondF0⟩ := (hUnrotTC hv.rotEq).2 (fun h => by rw [h] at hnPos; cases hnPos)
      have ld : BitLoopData P fn slice desc hi mem (bGetSlotD hi desc.sIdx) nU64 iEnd :=
        ⟨hwf, hbound, hslice, hns, hhi, hmem, rfl, hstepI0, hnPos, hiEndEq⟩
      obtain ⟨pcE, hiE, hpcE, hsteps, hESz, hliveE⟩ := memBitKernel_unrot_loop ld hmemL heval hv
        (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
        (by rw [← hv.inclEq, ← hv.limEq, UInt64.ofNat_toNat, ← hiEndEq]; exact hcondF0)
        nU64.toNat 0 (Nat.zero_add _) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl
        (by simp [hv.sIdxEq]) (fun _ _ _ => rfl) hrem0
      exact ⟨pcE, hiE, hpcE, hsteps,
        mkAgree hiE hESz hhi'Sz (targetRowSz hv) (fun s hs hlv => by
          rw [hliveE s hs hlv, hhi'Sl s]), hESz, hhi'Sz, hmem'Sz⟩
  · obtain ⟨hmem, nU64, iEnd, iOut, hhi'Sz, hmem'Sz, hhi'Sl, htc, hcases⟩ :=
      execMemBitKernelHi_unpack hv hns hrun
    obtain ⟨_, _, hiEndEq, hstepI0, _, hRotTC⟩ := computeTripCount?_props htc
    obtain ⟨hnPos, hcondT0, hcondF0⟩ := hRotTC hv.rotEq
    rcases hcases with ⟨rfl, _, _, _⟩ | ⟨_, hrem0⟩
    · simp at hnPos
    · have ld : BitLoopData P fn slice desc hi mem (bGetSlotD hi desc.sIdx) nU64 iEnd :=
        ⟨hwf, hbound, hslice, hns, hhi, hmem, rfl, hstepI0, hnPos, hiEndEq⟩
      obtain ⟨rem0, hrem0Eq⟩ : ∃ rem0, nU64.toNat = rem0 + 1 := ⟨nU64.toNat - 1, by omega⟩
      obtain ⟨pcE, hiE, hpcE, hsteps, hESz, hliveE⟩ := memBitKernel_rot_loop ld hm heval hsym hv
        (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
        (by rw [← hv.inclEq, ← hv.limEq, UInt64.ofNat_toNat, ← hiEndEq]; exact hcondF0)
        rem0 0 (by omega) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl
        (by simp [hv.sIdxEq]) (fun _ _ _ => rfl) (hrem0Eq ▸ hrem0)
      exact ⟨pcE, hiE, hpcE, hsteps,
        mkAgree hiE hESz hhi'Sz (targetRowSz hv) (fun s hs hlv => by
          rw [hliveE s hs hlv, hhi'Sl s]), hESz, hhi'Sz, hmem'Sz⟩

private theorem frameGet_frameSet_bit {ns : Nat} {xs : List UInt64} {d t : Slot} {v : UInt64}
    (hlen : xs.length = ns) (hd : d.toNat < ns) :
    AVM.frameGet (AVM.frameSet xs d v) t = if t = d then v else AVM.frameGet xs t := by
  unfold AVM.frameGet AVM.frameSet
  by_cases he : t = d
  · subst he; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen ▸ hd)]
  · simp [he, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm fun h => he (UInt16.toNat.inj h))]

private theorem invBounds_to_slotsP {ns : Nat} {e : InvExpr} (h : invExprSlotsInBounds ns e) :
    InvSlotsP (fun s => s.toNat < ns) e := by
  induction e with
  | slot _ | load8 _ _ => exact h
  | const _ => trivial
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih => exact ih h

private theorem addrBounds_to_slotsP {ns : Nat} {a : BitAddrSpec}
    (h : bitAddrSlotsInBounds ns a) : AddrSlotsP (fun s => s.toNat < ns) a :=
  ⟨invBounds_to_slotsP h.1, fun e he => invBounds_to_slotsP (h.2 e he)⟩

private theorem invLiveAndBounds {ns : Nat} {row : Array Bool} {e : InvExpr}
    (hb : invExprSlotsInBounds ns e) (hl : invExprSlotsLive row e = true) :
    InvSlotsP (fun s => s.toNat < ns ∧ row.getD s.toNat false = true) e := by
  induction e with
  | slot _ | load8 _ _ => exact ⟨hb, hl⟩
  | const _ => trivial
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih => exact ih hb hl

private theorem addrLiveAndBounds {ns : Nat} {row : Array Bool} {a : BitAddrSpec}
    (hb : bitAddrSlotsInBounds ns a) (hl : bitAddrSlotsLive row a = true) :
    AddrSlotsP (fun s => s.toNat < ns ∧ row.getD s.toNat false = true) a := by
  unfold bitAddrSlotsLive at hl; simp only [Bool.and_eq_true] at hl
  refine ⟨invLiveAndBounds hb.1 hl.1, fun e he => ?_⟩
  rw [he] at hl; exact invLiveAndBounds (hb.2 e he) hl.2

private theorem runMemBitCore_slots_agree {desc : MemBitKernelDesc} {ns : Nat} {row : Array Bool}
    {g1 g2 : Slot → Option UInt64} {mem : ByteArray}
    (hb : MemBitDescSlotsInBounds ns desc) (hl : memBitDescSlotsLive row desc = true)
    (hag : ∀ s : Slot, s.toNat < ns → row.getD s.toNat false = true → g1 s = g2 s) :
    runMemBitCore desc g1 mem = runMemBitCore desc g2 mem := by
  have hP : ∀ s, (s.toNat < ns ∧ row.getD s.toNat false = true) → g1 s = g2 s :=
    fun s h => hag s h.1 h.2
  rcases hb with ⟨hIdxB, hLimB, hDstB, hOpB⟩
  unfold memBitDescSlotsLive at hl; simp only [Bool.and_eq_true] at hl
  rcases hl with ⟨⟨⟨hIdxL, hLimL⟩, hDstL⟩, hOpL⟩
  unfold runMemBitCore; split; rotate_left; rfl
  dsimp only; rw [hag desc.sIdx hIdxB hIdxL]
  cases hl0 : desc.lim
  all_goals
    first
    | (rename_i sL; rw [hl0] at hLimL; dsimp only; rw [hag sL (hLimB sL hl0) hLimL]
       cases g2 desc.sIdx <;> cases g2 sL <;> try rfl)
    | (dsimp only; cases g2 desc.sIdx <;> try rfl)
  all_goals
    dsimp only
    cases computeTripCount? _ _ desc.inclusive desc.idx32 desc.isRotated <;> try rfl
    dsimp only; split; · rfl
    cases hOp : desc.op with
    | bitScan pred arr arg fOff =>
      dsimp only; rw [hOp] at hOpB hOpL; simp only [Bool.and_eq_true] at hOpL
      rw [evalBitAddrSpec_slots_agree (addrLiveAndBounds hOpB.1 hOpL.1) hP,
        evalInvExpr_slots_agree (invLiveAndBounds hOpB.2 hOpL.2) hP]
    | memcpy src =>
      dsimp only; rw [hOp] at hOpB hOpL
      cases hd : desc.dst? with
      | none => rfl
      | some dst =>
        dsimp only; rw [hd] at hDstL
        have hD := addrLiveAndBounds (hDstB dst hd) hDstL
        have hS := addrLiveAndBounds hOpB hOpL
        rw [evalBitAddrSpec_slots_agree hD hP, evalBitAddrSpec_slots_agree hS hP]
        cases evalBitAddrSpec? g2 mem _ dst <;> cases evalBitAddrSpec? g2 mem _ src <;> try rfl
        dsimp only
        cases checkAddrRangeU64 .. <;> cases checkAddrRangeU64 .. <;> try rfl
        dsimp only; rw [bitAddrDisjRange_slots_agree hD hP, bitAddrDisjRange_slots_agree hS hP]
    | bitUnary bop src mask =>
      dsimp only; rw [hOp] at hOpB hOpL; simp only [Bool.and_eq_true] at hOpL
      cases hd : desc.dst? with
      | none => rfl
      | some dst =>
        dsimp only; rw [hd] at hDstL
        have hD := addrLiveAndBounds (hDstB dst hd) hDstL
        have hS := addrLiveAndBounds hOpB.1 hOpL.1
        have hM := invLiveAndBounds hOpB.2 hOpL.2
        rw [evalBitAddrSpec_slots_agree hD hP, evalBitAddrSpec_slots_agree hS hP,
          evalInvExpr_slots_agree hM hP]
        cases evalBitAddrSpec? g2 mem _ dst <;> cases evalBitAddrSpec? g2 mem _ src <;>
          cases evalInvExpr g2 mem _ mask <;> try rfl
        dsimp only
        simp only [bitAddrDisjRange_slots_agree hD hP, bitAddrDisjRange_slots_agree hS hP,
          invExprDisjRange_slots_agree hM hP]
    | bitBinary bop srcA srcB =>
      dsimp only; rw [hOp] at hOpB hOpL; simp only [Bool.and_eq_true] at hOpL
      cases hd : desc.dst? with
      | none => rfl
      | some dst =>
        dsimp only; rw [hd] at hDstL
        have hD := addrLiveAndBounds (hDstB dst hd) hDstL
        have hA := addrLiveAndBounds hOpB.1 hOpL.1
        have hB := addrLiveAndBounds hOpB.2 hOpL.2
        rw [evalBitAddrSpec_slots_agree hD hP, evalBitAddrSpec_slots_agree hA hP,
          evalBitAddrSpec_slots_agree hB hP]
        cases evalBitAddrSpec? g2 mem _ dst <;> cases evalBitAddrSpec? g2 mem _ srcA <;>
          cases evalBitAddrSpec? g2 mem _ srcB <;> try rfl
        dsimp only
        simp only [bitAddrDisjRange_slots_agree hD hP, bitAddrDisjRange_slots_agree hA hP,
          bitAddrDisjRange_slots_agree hB hP]

public section

/-- Main Wave-2 soundness theorem directly against `BankCfg` / `stepBank` / `PackedStepRel`. -/
theorem checkMemBitKernelAt_packedStepRel_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemBitKernelDesc}
    {c : BankCfg} {ex : MemBitExit} {hi' mem' : ByteArray} {hhi : c.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemBitKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ c.hi.size) (hbank : CallBankOk c.bank)
    (hrun : execMemBitKernelHi desc c.hi c.mem hhi = some (ex, hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.targetOff ex ∧
      PackedStepRel P c (.next pcEnd hiEnd mem' c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.targetOff ex) #[]) hiEnd hi' ∧
      hiEnd.size = c.hi.size ∧ hi'.size = c.hi.size ∧ mem'.size = c.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemBitKernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toPackedStepRel hbank, hag, hESz, hhi'Sz, hmem'Sz⟩

/-- Direct multi-step `VM.stepSafe` soundness theorem for `MemBitKernel`. -/
theorem checkMemBitKernelAt_vmStepSafe_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemBitKernelDesc}
    {s : VM.State} {ex : MemBitExit} {hi' mem' : ByteArray} {hhi : s.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemBitKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : s.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hrun : execMemBitKernelHi desc s.hi s.mem hhi = some (ex, hi', mem')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.targetOff ex ∧
      VMSafeSteps P s ⟨pcEnd, hiEnd, mem', s.stk, s.retCount⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.targetOff ex) #[]) hiEnd hi' ∧
      hiEnd.size = s.hi.size ∧ hi'.size = s.hi.size ∧ mem'.size = s.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemBitKernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toVMSafeSteps s.stk s.retCount, hag, hESz, hhi'Sz, hmem'Sz⟩

/-- Side-table validator soundness (matching `checkMemSideTable_sound`). -/
theorem checkMemBitSideTable_sound {P : Prog} {entries : Array (Nat × MemBitKernelDesc)}
    (hchk : checkMemBitSideTable P entries = true) {i : Nat} {fnIdx : Nat}
    {desc : MemBitKernelDesc} (hget : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkMemBitKernelAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      memBitDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true := by
  have hi : i < entries.size :=
    Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hget
  have h1 := (allBelow_iff entries.size _).mp hchk i hi
  rw [Array.getElem?_eq_getElem hi] at hget
  rw [show entries.getD i (0, default) = (fnIdx, desc) from by
    simpa [Array.getD, hi] using Option.some.inj hget] at h1
  dsimp only at h1
  cases hfn : P.fns[fnIdx]? with
  | none => simp [hfn] at h1
  | some fn =>
    rw [hfn] at h1; simp only [Bool.and_eq_true] at h1
    refine ⟨fn, rfl, h1.1.1, ?_, h1.2⟩
    cases hc : checkMemBitKernelAt P.fns fn (extractSlice P.code fn)
        (computeLiveHints P.fns fn (extractSlice P.code fn)) desc.headerOff with
    | none => rw [hc] at h1; cases h1.1.2
    | some _ => rw [hc] at h1; exact congrArg some (memBitDesc_eq_of_beq h1.1.2)

/-- Flat-`ByteArray` `execMemBitKernelHi` refines `execMemBitKernelFrame` under dirty
`FrameLiveRel` (matching `execMemKernelHi_refines_frame`). -/
theorem execMemBitKernelHi_refines_frame {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : MemBitKernelDesc} {af : List UInt64} {hi mem hi' mem' : ByteArray} {ex : MemBitExit}
    (hhi : hi.size < USize.size) (hrel : FrameLiveRel ns hdrRow af hi)
    (hbounds : MemBitDescSlotsInBounds ns.toNat desc)
    (hlive : memBitDescSlotsLive hdrRow desc = true)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → hdrRow.getD u false = true)
    (hrun : execMemBitKernelHi desc hi mem hhi = some (ex, hi', mem')) :
    ∃ f', execMemBitKernelFrame desc af mem = some (ex, f', mem') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  unfold execMemBitKernelHi at hrun
  split at hrun; rotate_left; cases hrun
  rename_i hsIdx; dsimp only at hrun
  have hag : ∀ s : Slot, s.toNat < ns.toNat → hdrRow.getD s.toNat false = true →
      (fun s => if hs : s.toNat * 8 + 7 < hi.size then some (Frame.get hi s hs hhi) else none) s =
        some (AVM.frameGet af s) := fun s hs hlv => by
    have hok : s.toNat * 8 + 7 < hi.size := hrel.slotOk hs
    dsimp only; simp only [hok, ↓reduceDIte]
    exact congrArg some (hrel.get hs hlv hok hhi)
  rw [runMemBitCore_slots_agree hbounds hlive hag] at hrun
  cases hcore : runMemBitCore desc (fun s => some (AVM.frameGet af s)) mem with
  | none => rw [hcore] at hrun; cases hrun
  | some r =>
    rcases r with ⟨ex0, iOut, mOut⟩
    rw [hcore] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    have hsz' : (Frame.set hi desc.sIdx iOut hsIdx hhi).size = hi.size := Frame.set_size ..
    refine ⟨AVM.frameSet af desc.sIdx iOut, by unfold execMemBitKernelFrame; rw [hcore],
      hsz', by simp [AVM.frameSet, hrel.1], hexitSz, hsz'.symm ▸ hrel.2.2.1, hsz'.symm ▸ hhi,
      fun s hs hlv hok hsz => ?_⟩
    rw [← bGetSlotD_eq hok hsz, bGetSlotD_set hsIdx hhi,
      frameGet_frameSet_bit hrel.1 hbounds.1]
    by_cases hsi : s = desc.sIdx
    · simp [hsi]
    · simp only [hsi, ↓reduceIte]
      have hok0 := hrel.slotOk hs
      rw [bGetSlotD_eq hok0 hhi]
      exact hrel.get hs (hprop s.toNat hs hlv (fun h => hsi (UInt16.toNat.inj h))) hok0 hhi

end

end LeanQbe.T.FastInterp
