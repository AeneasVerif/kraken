/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.LimbKernel
public import LeanQbe.T.FastInterp.LimbKernelBodyLemmas
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas

import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.FcFields
meta import LeanQbe.T.Logic.FrameCalc.FcFields

/-!
# End-to-End Equivalence Proofs for Limb Kernels (`LeanQbe.T.FastInterp.LimbKernelLoopLemmas`)

Section 4 of LimbKernel proofs: conditional diamond merge & loop body execution soundness.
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

public theorem getElem?_some_lt {α : Type _} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size :=
  Classical.byContradiction fun hlt => by
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; cases h

public theorem limbSrc_eq_of_beq {a b : LimbSrc} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | exact False.elim (Bool.false_ne_true h) | rfl |
    (rename_i p1 p2; have hb : (p1 == p2) = true := h; rw [beq_iff_eq.mp hb]) |
    (rename_i p1 l1 p2 l2; have hb : (p1 == p2 && l1 == l2) = true := h
     simp only [Bool.and_eq_true, beq_iff_eq] at hb; simp [hb])

private theorem limbSrc_beq_self (x : LimbSrc) : (x == x) = true := by
  cases x with
  | zero => rfl
  | uncond p => exact beq_self_eq_true p
  | cond p l => show (p == p && l == l) = true; simp

private theorem symVal_beq_self (x : SymVal) : (x == x) = true := by
  cases x with
  | unk => rfl
  | init s => exact beq_self_eq_true s
  | zero => rfl
  | byteOff s => exact beq_self_eq_true s
  | ptrOff p s => show (p == p && s == s) = true; simp
  | limbOf src => exact limbSrc_beq_self src
  | condBool a b => show (a == a && b == b) = true; simp
  | carryLo => rfl
  | carryHi => rfl
  | nextIdx s => exact beq_self_eq_true s

public theorem symVal_eq_of_beq {x y : SymVal} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first
    | exact False.elim (Bool.false_ne_true h)
    | rfl
    | (rename_i a b; first
        | (have hb : (a == b) = true := h; rw [limbSrc_eq_of_beq hb])
        | (have hb : (a == b) = true := h; rw [beq_iff_eq.mp hb]))
    | (rename_i a1 a2 b1 b2; have hb : (a1 == b1 && a2 == b2) = true := h
       simp only [Bool.and_eq_true, beq_iff_eq] at hb; simp [hb])

private theorem joinSymVal_cases (len : Slot) (vT vF : SymVal) :
    joinSymVal len vT vF = .unk ∨
    ((vT == vF) = true ∧ joinSymVal len vT vF = vT) ∨
    (∃ ptr l, vT = .limbOf (.cond ptr l) ∧ vF = .zero ∧ l = len ∧
      joinSymVal len vT vF = .limbOf (.cond ptr len)) ∨
    (∃ ptr, vT = .limbOf (.uncond ptr) ∧ vF = .zero ∧
      joinSymVal len vT vF = .limbOf (.cond ptr len)) := by
  unfold joinSymVal
  by_cases hbeq : (vT == vF) = true
  · exact Or.inr (Or.inl ⟨hbeq, by simp [hbeq]⟩)
  · have hf : (vT == vF) = false := Bool.eq_false_iff.mpr hbeq
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases vT <;> try (exact Or.inl rfl)
    rename_i src
    cases src with
    | zero => cases vF <;> exact Or.inl rfl
    | uncond ptr =>
      cases vF <;> try (exact Or.inl rfl)
      exact Or.inr (Or.inr (Or.inr ⟨ptr, rfl, rfl, rfl⟩))
    | cond ptr l =>
      cases vF <;> try (exact Or.inl rfl)
      by_cases hl : (l == len) = true
      · exact Or.inr (Or.inr (Or.inl ⟨ptr, l, rfl, rfl, beq_iff_eq.mp hl, by simp [hl]⟩))
      · exact Or.inl (by simp [Bool.eq_false_iff.mpr hl])

@[expose] public def SymMono (st1 st2 : SymState) : Prop :=
  (∀ src, src ∈ st1.loadsDone.toList → src ∈ st2.loadsDone.toList) ∧
  (st1.arithDone = true → st2.arithDone = true ∧ st2.arithOp = st1.arithOp ∧
    st2.srcA? = st1.srcA? ∧ st2.srcB? = st1.srcB? ∧ st2.sCarry? = st1.sCarry?) ∧
  (st1.stored = true → st2.stored = true ∧ st2.sOut? = st1.sOut?) ∧
  (∀ k, st1.written.getD k false = true → st2.written.getD k false = true)

fc_fields SymMono => loads, arith, stored, written

private theorem symMono_refl (st : SymState) : SymMono st st :=
  ⟨fun _ h => h, fun ha => ⟨ha, rfl, rfl, rfl, rfl⟩, fun hs => ⟨hs, rfl⟩, fun _ h => h⟩

private theorem symMono_trans {a b c : SymState} (h1 : SymMono a b) (h2 : SymMono b c) :
    SymMono a c :=
  ⟨fun s hs => h2.loads s (h1.loads s hs), fun ha => by
    obtain ⟨hb, hop, hA, hB, hC⟩ := h1.arith ha
    obtain ⟨hc, hop2, hA2, hB2, hC2⟩ := h2.arith hb
    exact ⟨hc, hop2.trans hop, hA2.trans hA, hB2.trans hB, hC2.trans hC⟩,
   fun hs => by
    obtain ⟨hb, ho⟩ := h1.stored hs; obtain ⟨hc, ho2⟩ := h2.stored hb
    exact ⟨hc, ho2.trans ho⟩,
   fun k hk => h2.written k (h1.written k hk)⟩

private theorem liftTrapExplained {st1 st2 : SymState} {sIdx : Slot} {f0 : List UInt64}
    {m0 : Mem 64} (hm : SymMono st1 st2) (htrap : TrapExplained st1.loadsDone st1 sIdx f0 m0) :
    TrapExplained st2.loadsDone st2 sIdx f0 m0 := by
  rcases htrap with ⟨src, hs, hr⟩ |
      ⟨op, sA, sB, sOut, cS, av, bv, hst1, ha1, hop, hA, hB, hO, hC, hrA, hrB, hstM⟩
  · exact Or.inl ⟨src, hm.loads src hs, hr⟩
  · obtain ⟨ha2, hop2, hA2, hB2, hC2⟩ := hm.arith ha1
    obtain ⟨hst2, hO2⟩ := hm.stored hst1
    exact Or.inr ⟨op, sA, sB, sOut, cS, av, bv, hst2, ha2, hop2.trans hop, hA2.trans hA,
      hB2.trans hB, hO2.trans hO, hC2.trans hC, hrA, hrB, hstM⟩

private theorem staticInv_withLoads {ns : Nat} {st : SymState} {lds : Array LimbSrc}
    (h : StaticInv ns st) : StaticInv ns { st with loadsDone := lds } :=
  ⟨h.slotsSz, h.writtenSz, h.unwrittenInit, h.arithFields, h.storedFields⟩

private theorem staticInv_stepSimple {ns : Nat} {sIdx : Slot} {condLen? : Option Slot}
    {st st' : SymState} {ins : Instr}
    (hinv : StaticInv ns st) (hsym : stepSymSimple sIdx condLen? st ins = some st') :
    StaticInv ns st' := by
  have hnc : st.arithDone = true ∨
      ∀ k, st.slots.getD k .unk ≠ .carryLo ∧ st.slots.getD k .unk ≠ .carryHi := by
    rcases hinv.arithFields with h0 | h1; exact Or.inr h0.2.2.2.2.2.2.2; exact Or.inl h1.1
  have hset2 : ∀ st0 op sA sB cSlot dLo dHi,
      st0.arithDone = false → st0.stored = false → StaticInv ns st0 →
      (match (mkArithSymState st0 op sA sB cSlot).setSlot dLo .carryLo with
        | none => none | some st2 => st2.setSlot dHi .carryHi) = some st' →
      StaticInv ns st' := by
    intro st0 op sA sB cSlot dLo dHi ha0 hs0 h0 hset
    let st1 := mkArithSymState st0 op sA sB cSlot
    have hinv1 : StaticInv ns st1 :=
      ⟨h0.slotsSz, h0.writtenSz, h0.unwrittenInit,
        Or.inr ⟨rfl, op, sA, sB, cSlot, rfl, rfl, rfl, rfl⟩,
        fun hs => False.elim (by rw [show st1.stored = st0.stored from rfl, hs0] at hs; cases hs)⟩
    cases hs1 : st1.setSlot dLo .carryLo with
    | none => simp [st1, hs1] at hset
    | some st2 =>
      simp only [st1, hs1] at hset
      exact staticInv_setSlot (staticInv_setSlot hinv1 hs1 (Or.inl rfl))
        hset (Or.inl (evalSymVal_setSlot_eq hs1).1)
  unfold stepSymSimple at hsym
  split at hsym
  · split at hsym <;> try cases hsym
    rename_i d a ha
    refine staticInv_setSlot hinv hsym ?_
    rcases hnc with h | h
    · exact Or.inl h
    · exact Or.inr
        (by have hm := h a.toNat; simp only [Array.getD, ha, ↓reduceDIte] at hm; exact hm)
  · split at hsym <;> first
      | exact staticInv_setSlot hinv hsym (Or.inr ⟨by simp, by simp⟩) | cases hsym
  · split at hsym <;> try cases hsym
    split at hsym <;> first
      | exact staticInv_setSlot hinv hsym (Or.inr ⟨by simp, by simp⟩) | cases hsym
  · split at hsym <;> try cases hsym
    split at hsym <;> first
      | exact staticInv_setSlot hinv hsym (Or.inr ⟨by simp, by simp⟩) | cases hsym
  · split at hsym <;> try cases hsym
    dsimp only at hsym; split at hsym <;> try cases hsym
    all_goals split at hsym <;> first
      | exact staticInv_setSlot hinv hsym (Or.inr ⟨by simp, by simp⟩) | cases hsym
  · split at hsym <;> try cases hsym
    split at hsym <;> try cases hsym
    split at hsym <;> try cases hsym
    dsimp only at hsym
    exact staticInv_setSlot (staticInv_withLoads hinv) hsym (Or.inr ⟨by simp, by simp⟩)
  · split at hsym <;> try cases hsym
    split at hsym <;> try cases hsym
    split at hsym <;> first
      | exact staticInv_setSlot hinv hsym (Or.inr ⟨by simp, by simp⟩) | cases hsym
  · split at hsym <;> try cases hsym
    rename_i hpre; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    split at hsym <;> try cases hsym
    exact hset2 st _ _ _ _ _ _ hpre.1.1.1.2 hpre.1.1.1.1 hinv hsym
  · split at hsym <;> try cases hsym
    rename_i hpre; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    split at hsym <;> try cases hsym
    exact hset2 st _ _ _ _ _ _ hpre.1.1.2 hpre.1.1.1 hinv hsym
  · split at hsym <;> try cases hsym
    rename_i hpre; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    split at hsym <;> try cases hsym
    split at hsym <;> try cases hsym
    have ha := hinv.arithFields.resolve_left (by simp [hpre.2])
    exact ⟨hinv.slotsSz, hinv.writtenSz, hinv.unwrittenInit, Or.inr ha,
      fun _ => ⟨hpre.2, _, rfl⟩⟩
  · split at hsym <;> try cases hsym
    split at hsym <;> first
      | exact staticInv_setSlot hinv hsym (Or.inr ⟨by simp, by simp⟩) | cases hsym
  · cases hsym

private theorem mergeSymStates_props {ns : Nat} {len : Slot} {stT stF stM : SymState}
    (hinvT : StaticInv ns stT) (hinvF : StaticInv ns stF)
    (hm : mergeSymStates len stT stF = some stM) :
    stT.stored = false ∧ stF.stored = false ∧ stT.arithDone = false ∧ stF.arithDone = false ∧
      StaticInv ns stM ∧ SymMono stT stM ∧ SymMono stF stM := by
  unfold mergeSymStates at hm
  split at hm
  · cases hm
  · rename_i hneg
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not,
      ← Bool.eq_false_iff] at hneg
    rcases hneg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hStT, hStF⟩, hArT⟩, hArF⟩, hSzS⟩, hSzW⟩, hOp⟩, hA⟩, hB⟩, hO⟩, hC⟩
    simp only [Option.some.injEq] at hm; subst hm
    have haT := hinvT.arithFields.resolve_right (by simp [hArT])
    have haF := hinvF.arithFields.resolve_right (by simp [hArF])
    refine ⟨hStT, hStF, hArT, hArF, ?_, ?_, ?_⟩
    · refine ⟨by simp [hinvT.slotsSz], by simp [hinvT.slotsSz], ?_, Or.inl ?_,
        fun hs => by simp [hStT] at hs⟩
      · intro k hk hwr
        rw [arr_getD_ofFn _ k false (hinvT.slotsSz ▸ hk), Bool.or_eq_false_iff] at hwr
        have hT := hinvT.unwrittenInit k hk hwr.1
        have hF := hinvF.unwrittenInit k hk hwr.2
        have hb : (stT.slots.getD k SymVal.unk == stF.slots.getD k SymVal.unk) = true := by
          rw [hT, hF]; exact symVal_beq_self _
        rw [arr_getD_ofFn _ k SymVal.unk (hinvT.slotsSz ▸ hk)]
        dsimp only [joinSymVal]; rw [hb]; simp [hT]
      · refine ⟨hArT, haT.2.1, haT.2.2.1, haT.2.2.2.1, haT.2.2.2.2.1, haT.2.2.2.2.2.1, hStT,
          fun k => ?_⟩
        by_cases hk : k < stT.slots.size
        · rw [arr_getD_ofFn _ k SymVal.unk hk]; dsimp only
          rcases joinSymVal_cases len (stT.slots.getD k .unk) (stF.slots.getD k .unk) with
            heq | ⟨_, heq⟩ | ⟨ptr, l, _, _, _, heq⟩ | ⟨ptr, _, _, heq⟩ <;>
            rw [heq] <;> first | exact haT.2.2.2.2.2.2.2 k | exact ⟨by simp, by simp⟩
        · rw [arr_getD_ge (by simp; omega)]; exact ⟨by simp, by simp⟩
    · exact ⟨fun x hx => by simp [hx], fun h => by simp [hArT] at h,
        fun h => by simp [hStT] at h, fun k hk => by
          by_cases hkN : k < ns
          · rw [arr_getD_ofFn _ k false (hinvT.slotsSz ▸ hkN)]; simp [hk]
          · rw [arr_getD_ge (by rw [hinvT.writtenSz]; omega)] at hk; cases hk⟩
    · exact ⟨fun x hx => by simp [hx], fun h => by simp [hArF] at h,
        fun h => by simp [hStF] at h, fun k hk => by
          by_cases hkN : k < ns
          · rw [arr_getD_ofFn _ k false (hinvT.slotsSz ▸ hkN)]; simp [hk]
          · rw [arr_getD_ge (by rw [hinvF.writtenSz]; omega)] at hk; cases hk⟩

private theorem symStateRel_merge_arm {ns : Nat} {sIdx len : Slot} {f0 : List UInt64} {m0 : Mem 64}
    {stArm stOther stM : SymState} {s : AVM.State} (isTrueArm : Bool)
    (hinvM : StaticInv ns stM)
    (hm : mergeSymStates len (if isTrueArm then stArm else stOther)
      (if isTrueArm then stOther else stArm) = some stM)
    (hrel : SymStateRel ns sIdx f0 m0 stArm s)
    (hcond : if isTrueArm then AVM.frameGet f0 sIdx < AVM.frameGet f0 len
             else ¬ (AVM.frameGet f0 sIdx < AVM.frameGet f0 len)) :
    SymStateRel ns sIdx f0 m0 stM s := by
  have hmUn := hm; unfold mergeSymStates at hmUn
  cases isTrueArm
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmUn hcond
    split at hmUn
    · cases hmUn
    · rename_i hneg
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not,
        ← Bool.eq_false_iff] at hneg
      rcases hneg with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hStO, hStA⟩, hArO⟩, hArA⟩, hSzS⟩, hSzW⟩, hOp⟩, hA⟩, hB⟩, hO⟩, hC⟩
      simp only [Option.some.injEq] at hmUn; subst hmUn
      have hSz : stOther.slots.size = ns := hSzS ▸ hrel.static.slotsSz
      refine ⟨hinvM, hrel.fLen, hrel.f0Len, fun k hk => ?_, fun _ => ?_,
        fun hs => False.elim (by rw [show _ = stOther.stored from rfl, hStO] at hs; cases hs),
        fun ha => False.elim (by rw [show _ = stOther.arithDone from rfl, hArO] at ha; cases ha)⟩
      · dsimp only
        rw [arr_getD_ofFn _ k SymVal.unk (hSz ▸ hk)]; dsimp only
        have hmK := hrel.slotMatch k hk
        rcases joinSymVal_cases len (stOther.slots.getD k SymVal.unk)
            (stArm.slots.getD k SymVal.unk) with
          heq | ⟨hbeq, heq⟩ | ⟨ptr, l, _, hA0, _, heq⟩ | ⟨ptr, _, hA0, heq⟩ <;> rw [heq]
        · trivial
        · have heq' := symVal_eq_of_beq hbeq
          rw [← heq'] at hmK
          have ha := (hrel.static.arithFields.resolve_right (by simp [hArA])).2.2.2.2.2.2.2 k
          cases hsk : stOther.slots.getD k .unk <;> simp only [hsk] at hmK ⊢
          · trivial
          all_goals first | exact absurd hsk (heq' ▸ ha.1) | exact absurd hsk (heq' ▸ ha.2) |
            (simpa [evalSymVal, hArO] using hmK)
        · rw [hA0] at hmK
          obtain ⟨v, hev, hfg⟩ := hmK
          simp only [evalSymVal, Option.some.injEq] at hev
          exact ⟨0, by simp [evalSymVal, readLimbMem64, hcond], hev ▸ hfg⟩
        · rw [hA0] at hmK
          obtain ⟨v, hev, hfg⟩ := hmK
          simp only [evalSymVal, Option.some.injEq] at hev
          exact ⟨0, by simp [evalSymVal, readLimbMem64, hcond], hev ▸ hfg⟩
      · exact hrel.memBeforeStore hStA
  · simp only [↓reduceIte] at hmUn hcond
    split at hmUn
    · cases hmUn
    · rename_i hneg
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not,
        ← Bool.eq_false_iff] at hneg
      rcases hneg with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hStA, hStO⟩, hArA⟩, hArO⟩, hSzS⟩, hSzW⟩, hOp⟩, hA⟩, hB⟩, hO⟩, hC⟩
      simp only [Option.some.injEq] at hmUn; subst hmUn
      have hSz : stArm.slots.size = ns := hrel.static.slotsSz
      refine ⟨hinvM, hrel.fLen, hrel.f0Len, fun k hk => ?_, fun _ => ?_,
        fun hs => False.elim (by rw [show _ = stArm.stored from rfl, hStA] at hs; cases hs),
        fun ha => False.elim (by rw [show _ = stArm.arithDone from rfl, hArA] at ha; cases ha)⟩
      · dsimp only
        rw [arr_getD_ofFn _ k SymVal.unk (hSz ▸ hk)]; dsimp only
        have hmK := hrel.slotMatch k hk
        rcases joinSymVal_cases len (stArm.slots.getD k SymVal.unk)
            (stOther.slots.getD k SymVal.unk) with
          heq | ⟨_, heq⟩ | ⟨ptr, l, hA0, _, hlEq, heq⟩ | ⟨ptr, hA0, _, heq⟩ <;> rw [heq]
        · trivial
        · have ha := (hrel.static.arithFields.resolve_right (by simp [hArA])).2.2.2.2.2.2.2 k
          cases hsk : stArm.slots.getD k .unk <;> simp only [hsk] at hmK ⊢
          · trivial
          all_goals first | exact absurd hsk ha.1 | exact absurd hsk ha.2 |
            (simpa [evalSymVal, hArA] using hmK)
        · rw [hA0, hlEq] at hmK; exact hmK
        · rw [hA0] at hmK
          simp only [evalSymVal, readLimbMem64, hcond, ↓reduceIte] at hmK ⊢
          exact hmK
      · exact hrel.memBeforeStore hStA

private theorem scanArmUntilJmp_props {ns : Nat} {sIdx len : Slot} {armKind : Bool}
    {fnEntry : Nat} {slice : Array Instr} :
    ∀ fuel cur st mergeOff st',
      StaticInv ns st →
      scanArmUntilJmp fnEntry slice sIdx len armKind fuel cur st = some (mergeOff, st') →
      StaticInv ns st' ∧ mergeOff < slice.size ∧ SymMono st st' := by
  intro fuel
  induction fuel with
  | zero => intro cur st _ _ _ h; cases h
  | succ f ih =>
    intro cur st mergeOff st' hinv hscan
    unfold scanArmUntilJmp at hscan
    split at hscan
    · cases hscan
    · split at hscan
      · dsimp only at hscan; split at hscan
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hscan
          obtain ⟨rfl, rfl⟩ := hscan; exact ⟨hinv, hc.1, symMono_refl _⟩
        · cases hscan
      · cases hscan
    · split at hscan
      · cases hscan
      · rename_i st1 hs
        have hp1 : SymMono st st1 := by
          have p := stepSymSimple_preserves hs
          exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
        obtain ⟨hi, hm, hmo⟩ := ih (cur + 1) st1 mergeOff st' (staticInv_stepSimple hinv hs) hscan
        exact ⟨hi, hm, symMono_trans hp1 hmo⟩

private theorem scanArmToMerge_props {ns : Nat} {sIdx len : Slot} {armKind : Bool}
    {fnEntry mergeOff : Nat} {slice : Array Instr} :
    ∀ fuel cur st st',
      StaticInv ns st →
      scanArmToMerge fnEntry slice sIdx len armKind mergeOff fuel cur st = some st' →
      StaticInv ns st' ∧ SymMono st st' := by
  intro fuel
  induction fuel with
  | zero => intro cur st _ _ h; cases h
  | succ f ih =>
    intro cur st st' hinv hscan
    unfold scanArmToMerge at hscan
    split at hscan
    · simp only [Option.some.injEq] at hscan; subst hscan; exact ⟨hinv, symMono_refl _⟩
    · split at hscan
      · split at hscan
        · cases hscan
        · split at hscan
          · simp only [Option.some.injEq] at hscan; subst hscan; exact ⟨hinv, symMono_refl _⟩
          · cases hscan
        · split at hscan
          · cases hscan
          · rename_i st1 hs
            have hp1 : SymMono st st1 := by
              have p := stepSymSimple_preserves hs; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
            obtain ⟨hi, hmo⟩ := ih (cur + 1) st1 st' (staticInv_stepSimple hinv hs) hscan
            exact ⟨hi, symMono_trans hp1 hmo⟩
      · cases hscan

private theorem scanArmUntilJmp_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx len : Slot} {armKind : Bool} {f0 : List UInt64} {m0 : Mem 64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hcond : armKind = true → AVM.frameGet f0 sIdx < AVM.frameGet f0 len) :
    ∀ fuel cur st s mergeOff st',
      scanArmUntilJmp fn.entry.toNat slice sIdx len armKind fuel cur st = some (mergeOff, st') →
      SymStateRel ns sIdx f0 m0 st s → s.pc = fn.entry.toNat + cur →
      StaticInv ns st' ∧ mergeOff < slice.size ∧ SymMono st st' ∧
        ((∃ k, (∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
            TrapExplained st'.loadsDone st' sIdx f0 m0) ∨
          (∃ k s', (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
            s'.pc = fn.entry.toNat + mergeOff ∧
            s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
            SymStateRel ns sIdx f0 m0 st' s')) := by
  intro fuel
  induction fuel with
  | zero => intro cur st s _ _ h; cases h
  | succ f ih =>
    intro cur st s mergeOff st' hscan hrel hpc
    unfold scanArmUntilJmp at hscan
    split at hscan
    · cases hscan
    · rename_i mergePc hget
      split at hscan
      · rename_i hle
        dsimp only at hscan
        split at hscan
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hscan
          obtain ⟨rfl, rfl⟩ := hscan
          have hcur : cur < slice.size := getElem?_some_lt hget
          have hstep : AVM.step P s =
              .next { s with pc := fn.entry.toNat + (mergePc.toNat - fn.entry.toNat) } := by
            unfold AVM.step; rw [hpc, hcode cur hcur, hget]
            dsimp only [Instr.sem, AVM.dstep]
            rw [Nat.add_sub_of_le hle]
          refine ⟨hrel.static, hc.1, symMono_refl _,
            Or.inr ⟨1, { s with pc := fn.entry.toNat + (mergePc.toNat - fn.entry.toNat) },
              ?_, rfl, rfl, rfl, symStateRel_withPc _ hrel⟩⟩
          intro r; rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep]
        · cases hscan
      · cases hscan
    · rename_i ins _ hget
      split at hscan
      · cases hscan
      · rename_i st1 hs
        have hp1 : SymMono st st1 := by
          have p := stepSymSimple_preserves hs; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
        have hcur : cur < slice.size := getElem?_some_lt hget
        have hcL : ∀ l, (if armKind then some len else none) = some l →
            AVM.frameGet f0 sIdx < AVM.frameGet f0 l := by
          intro l hl; cases armKind <;> simp at hl; subst hl; exact hcond rfl
        obtain ⟨_, _, hres⟩ := stepSymSimple_exec hcode hcur hget hs hrel hpc hcL
        obtain ⟨hi', hmOff, hmRest⟩ := scanArmUntilJmp_props f (cur + 1) st1 mergeOff st'
          (staticInv_stepSimple hrel.static hs) hscan
        refine ⟨hi', hmOff, symMono_trans hp1 hmRest, ?_⟩
        rcases hres with ⟨htr, hexp⟩ | ⟨s1, hstep, hpc1, hstk1, hrc1, hrel1⟩
        · left; refine ⟨0, fun r => ?_, liftTrapExplained hmRest hexp⟩
          rw [show 0 + 1 + r = r + 1 by omega]; dsimp only [AVM.run]; rw [htr]
        · obtain ⟨_, _, _, hrest⟩ := ih (cur + 1) st1 s1 mergeOff st' hscan hrel1 hpc1
          rcases hrest with ⟨k2, htr2, hexp2⟩ | ⟨k2, s2, hrun2, hpc2, hstk2, hrc2, hrel2⟩
          · left; refine ⟨1 + k2, fun r => ?_, hexp2⟩
            have h1 : ∀ t, AVM.run P (1 + t) s = AVM.run P t s1 := fun t => by
              rw [Nat.add_comm 1 t]; dsimp only [AVM.run]; rw [hstep]
            rw [show (1 + k2) + 1 + r = 1 + (k2 + 1 + r) by omega, h1]
            exact htr2 r
          · right; exact ⟨1 + k2, s2, avm_run_step_next hstep hrun2, hpc2,
              hstk2.trans hstk1, hrc2.trans hrc1, hrel2⟩

private theorem scanArmToMerge_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx len : Slot} {armKind : Bool} {mergeOff : Nat} {f0 : List UInt64} {m0 : Mem 64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hcond : armKind = true → AVM.frameGet f0 sIdx < AVM.frameGet f0 len) :
    ∀ fuel cur st s st',
      scanArmToMerge fn.entry.toNat slice sIdx len armKind mergeOff fuel cur st = some st' →
      SymStateRel ns sIdx f0 m0 st s → s.pc = fn.entry.toNat + cur →
      StaticInv ns st' ∧ SymMono st st' ∧
        ((∃ k, (∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
            TrapExplained st'.loadsDone st' sIdx f0 m0) ∨
          (∃ k s', (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
            s'.pc = fn.entry.toNat + mergeOff ∧
            s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
            SymStateRel ns sIdx f0 m0 st' s')) := by
  intro fuel
  induction fuel with
  | zero => intro cur st s _ h; cases h
  | succ f ih =>
    intro cur st s st' hscan hrel hpc
    unfold scanArmToMerge at hscan
    split at hscan
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq] at hscan; subst hscan
      exact ⟨hrel.static, symMono_refl _, Or.inr ⟨0, s, fun _ => by simp, hpc, rfl, rfl, hrel⟩⟩
    · split at hscan
      · split at hscan
        · cases hscan
        · rename_i mergePc hget
          split at hscan
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            simp only [Option.some.injEq] at hscan; subst hscan
            have hcur : cur < slice.size := getElem?_some_lt hget
            have hstep : AVM.step P s = .next { s with pc := fn.entry.toNat + mergeOff } := by
              unfold AVM.step; rw [hpc, hcode cur hcur, hget]; dsimp only [Instr.sem, AVM.dstep]
              rw [← hc.2, Nat.add_sub_of_le hc.1]
            refine ⟨hrel.static, symMono_refl _,
              Or.inr ⟨1, { s with pc := fn.entry.toNat + mergeOff },
                ?_, rfl, rfl, rfl, symStateRel_withPc _ hrel⟩⟩
            intro r; rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep]
          · cases hscan
        · rename_i ins _ hget
          split at hscan
          · cases hscan
          · rename_i st1 hs
            have hp1 : SymMono st st1 := by
              have p := stepSymSimple_preserves hs; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
            have hcur : cur < slice.size := getElem?_some_lt hget
            have hcL : ∀ l, (if armKind then some len else none) = some l →
                AVM.frameGet f0 sIdx < AVM.frameGet f0 l := by
              intro l hl; cases armKind <;> simp at hl; subst hl; exact hcond rfl
            obtain ⟨_, _, hres⟩ := stepSymSimple_exec hcode hcur hget hs hrel hpc hcL
            obtain ⟨hi', hmRest⟩ := scanArmToMerge_props f (cur + 1) st1 st'
              (staticInv_stepSimple hrel.static hs) hscan
            refine ⟨hi', symMono_trans hp1 hmRest, ?_⟩
            rcases hres with ⟨htr, hexp⟩ | ⟨s1, hstep, hpc1, hstk1, hrc1, hrel1⟩
            · left; refine ⟨0, fun r => ?_, liftTrapExplained hmRest hexp⟩
              rw [show 0 + 1 + r = r + 1 by omega]; dsimp only [AVM.run]; rw [htr]
            · obtain ⟨_, _, hrest⟩ := ih (cur + 1) st1 s1 st' hscan hrel1 hpc1
              rcases hrest with ⟨k2, htr2, hexp2⟩ | ⟨k2, s2, hrun2, hpc2, hstk2, hrc2, hrel2⟩
              · left; refine ⟨1 + k2, fun r => ?_, hexp2⟩
                have h1 : ∀ t, AVM.run P (1 + t) s = AVM.run P t s1 := fun t => by
                  rw [Nat.add_comm 1 t]; dsimp only [AVM.run]; rw [hstep]
                rw [show (1 + k2) + 1 + r = 1 + (k2 + 1 + r) by omega, h1]
                exact htr2 r
              · right; exact ⟨1 + k2, s2, avm_run_step_next hstep hrun2, hpc2,
                  hstk2.trans hstk1, hrc2.trans hrc1, hrel2⟩
      · cases hscan

private theorem matchDiamondBranch?_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx len : Slot} {firstIsTrue : Bool} {secondOff cur : Nat}
    {f0 : List UInt64} {m0 : Mem 64} {st : SymState} {s : AVM.State} {ins : Instr}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hcur : cur < slice.size) (hins : slice[cur]? = some ins)
    (hmatch : matchDiamondBranch? fn.entry.toNat slice.size sIdx st ins =
      some (len, firstIsTrue, secondOff))
    (hrel : SymStateRel ns sIdx f0 m0 st s) (hpc : s.pc = fn.entry.toNat + cur) :
    secondOff < slice.size ∧
      AVM.step P s = .next { s with
        pc := fn.entry.toNat +
          (if decide (AVM.frameGet f0 sIdx < AVM.frameGet f0 len) == firstIsTrue
           then cur + 1 else secondOff) } := by
  have hstep : AVM.step P s = AVM.dstep P ins.sem s := by
    unfold AVM.step; rw [hpc, hcode cur hcur, hins]
  unfold matchDiamondBranch? at hmatch
  split at hmatch
  · rename_i a b truePc
    split at hmatch
    · rename_i hpre; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
      split at hmatch
      · rename_i len' hvb
        dsimp only at hmatch
        split at hmatch
        · rename_i hlt
          simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
          rcases hmatch with ⟨hLen, rfl, rfl⟩
          rw [hLen] at hvb
          have hva : st.slots.getD a.toNat .unk = .init sIdx := symVal_eq_of_beq hpre.1
          obtain ⟨_, vA, hevA, hfgA⟩ := symVal_get_eq hrel hva (by simp)
          obtain ⟨_, vB, hevB, hfgB⟩ := symVal_get_eq hrel hvb (by simp)
          have hvA : AVM.frameGet f0 sIdx = vA := by simpa [evalSymVal] using hevA
          have hvB : AVM.frameGet f0 len = vB := by simpa [evalSymVal] using hevB
          refine ⟨hlt, ?_⟩
          rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; rw [hfgA, hfgB, ← hvA, ← hvB]
          by_cases hc : AVM.frameGet f0 sIdx < AVM.frameGet f0 len
          · simp [hc, Nat.add_sub_of_le hpre.2]
          · simp [hc, hpc, Nat.add_assoc]
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · rename_i a b falsePc
    split at hmatch
    · rename_i hpre; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
      split at hmatch
      · rename_i len' hvb
        dsimp only at hmatch
        split at hmatch
        · rename_i hlt
          simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
          rcases hmatch with ⟨hLen, rfl, rfl⟩
          rw [hLen] at hvb
          have hva : st.slots.getD a.toNat .unk = .init sIdx := symVal_eq_of_beq hpre.1
          obtain ⟨_, vA, hevA, hfgA⟩ := symVal_get_eq hrel hva (by simp)
          obtain ⟨_, vB, hevB, hfgB⟩ := symVal_get_eq hrel hvb (by simp)
          have hvA : AVM.frameGet f0 sIdx = vA := by simpa [evalSymVal] using hevA
          have hvB : AVM.frameGet f0 len = vB := by simpa [evalSymVal] using hevB
          refine ⟨hlt, ?_⟩
          rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; rw [hfgA, hfgB, ← hvA, ← hvB]
          by_cases hc : AVM.frameGet f0 sIdx < AVM.frameGet f0 len
          · have hge : ¬ (AVM.frameGet f0 sIdx ≥ AVM.frameGet f0 len) := UInt64.not_le.mpr hc
            simp [hc, hge, hpc, Nat.add_assoc]
          · have hge : AVM.frameGet f0 sIdx ≥ AVM.frameGet f0 len := UInt64.not_lt.mp hc
            simp [hc, hge, Nat.add_sub_of_le hpre.2]
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · rename_i cSlot truePc
    split at hmatch
    · rename_i len' si hcnd
      split at hmatch
      · rename_i hpre; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
        dsimp only at hmatch
        split at hmatch
        · rename_i hlt
          simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
          rcases hmatch with ⟨hLen, rfl, rfl⟩
          rw [hLen, hpre.1] at hcnd
          obtain ⟨_, vC, hevC, hfgC⟩ := symVal_get_eq hrel hcnd (by simp)
          have hvC : (if AVM.frameGet f0 sIdx < AVM.frameGet f0 len then (1 : UInt64) else 0) =
              vC := by
            simpa [evalSymVal] using hevC
          refine ⟨hlt, ?_⟩
          rw [hstep]; dsimp only [Instr.sem, AVM.dstep]; rw [hfgC, ← hvC]
          by_cases hc : AVM.frameGet f0 sIdx < AVM.frameGet f0 len
          · simp [hc, Nat.add_sub_of_le hpre.2]
          · simp [hc, hpc, Nat.add_assoc]
        · cases hmatch
      · cases hmatch
    · cases hmatch
  · cases hmatch

public theorem evalLoopBody_props {ns : Nat} {sIdx : Slot} {stopOff fnEntry : Nat}
    {slice : Array Instr} (stopAtExact : Bool := false) :
    ∀ fuel cur st stF,
      StaticInv ns st →
      evalLoopBody fnEntry slice sIdx stopOff stopAtExact fuel cur st = some stF →
      StaticInv ns stF ∧ SymMono st stF := by
  intro fuel
  induction fuel with
  | zero => intro cur st _ _ h; cases h
  | succ f ih =>
    intro cur st stF hinv hbody
    unfold evalLoopBody at hbody
    by_cases hhit : (stopAtExact && cur == stopOff) = true
    · simp only [hhit, ↓reduceIte, Option.some.injEq] at hbody
      subst hbody; exact ⟨hinv, symMono_refl _⟩
    · have hhitF : (stopAtExact && cur == stopOff) = false := Bool.eq_false_iff.mpr hhit
      by_cases hpast : (stopAtExact && stopOff < cur) = true
      · simp [hhitF, hpast] at hbody
      · have hpastF : (stopAtExact && stopOff < cur) = false := Bool.eq_false_iff.mpr hpast
        simp only [hhitF, hpastF, Bool.false_eq_true, ↓reduceIte] at hbody
        split at hbody
        · cases hbody
        · split at hbody
          · simp only [Option.some.injEq] at hbody; subst hbody; exact ⟨hinv, symMono_refl _⟩
          · cases hbody
        · rename_i ins _ hget
          cases hdm : matchDiamondBranch? fnEntry slice.size sIdx st ins with
          | none =>
            simp only [hdm] at hbody
            cases hs : stepSymSimple sIdx none st ins with
            | none => simp [hs] at hbody
            | some st1 =>
              simp only [hs] at hbody
              have hp1 : SymMono st st1 := by
                have p := stepSymSimple_preserves hs; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
              obtain ⟨hiF, hmF⟩ := ih (cur + 1) st1 stF (staticInv_stepSimple hinv hs) hbody
              exact ⟨hiF, symMono_trans hp1 hmF⟩
          | some p =>
            obtain ⟨len, firstIsTrue, secondOff⟩ := p
            simp only [hdm] at hbody
            by_cases hpre : (!st.stored && !st.arithDone && decide (cur + 1 < secondOff)) = true
            · simp only [hpre, ↓reduceIte] at hbody
              cases hs1 : scanArmUntilJmp fnEntry slice sIdx len firstIsTrue slice.size
                  (cur + 1) st with
              | none => simp [hs1] at hbody
              | some p1 =>
                obtain ⟨mergeOff, st1⟩ := p1
                simp only [hs1] at hbody
                cases hs2 : scanArmToMerge fnEntry slice sIdx len (!firstIsTrue)
                    mergeOff slice.size secondOff st with
                | none => simp [hs2] at hbody
                | some st2 =>
                  simp only [hs2] at hbody
                  cases hm : mergeSymStates len (if firstIsTrue then st1 else st2)
                      (if firstIsTrue then st2 else st1) with
                  | none => simp [hm] at hbody
                  | some stM =>
                    simp only [hm] at hbody
                    obtain ⟨hi1, _, hm1⟩ := scanArmUntilJmp_props slice.size (cur + 1) st mergeOff
                      st1 hinv hs1
                    obtain ⟨hi2, hm2⟩ :=
                      scanArmToMerge_props slice.size secondOff st st2 hinv hs2
                    have hiT : StaticInv ns (if firstIsTrue then st1 else st2) := by
                      cases firstIsTrue; exact hi2; exact hi1
                    have hiF0 : StaticInv ns (if firstIsTrue then st2 else st1) := by
                      cases firstIsTrue; exact hi1; exact hi2
                    obtain ⟨_, _, _, _, hiM, hmMT, hmMF⟩ := mergeSymStates_props hiT hiF0 hm
                    have hmM : SymMono st stM := by
                      cases firstIsTrue
                      · exact symMono_trans hm2 hmMT
                      · exact symMono_trans hm1 hmMT
                    obtain ⟨hiF, hmF⟩ := ih mergeOff stM stF hiM hbody
                    exact ⟨hiF, symMono_trans hmM hmF⟩
            · have hf :
                  (!st.stored && !st.arithDone && decide (cur + 1 < secondOff)) = false :=
                Bool.eq_false_iff.mpr hpre
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hbody; cases hbody

public theorem evalLoopBody_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {stopOff : Nat} (stopAtExact : Bool := false)
    {f0 : List UInt64} {m0 : Mem 64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?) :
    ∀ fuel cur st s stF,
      evalLoopBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stF →
      SymStateRel ns sIdx f0 m0 st s → s.pc = fn.entry.toNat + cur →
      StaticInv ns stF ∧ SymMono st stF ∧
        ((∃ k, (∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
            TrapExplained stF.loadsDone stF sIdx f0 m0) ∨
          (∃ k s', (stopAtExact = false → 0 < k) ∧
            (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
            s'.pc = fn.entry.toNat + stopOff ∧
            s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
            SymStateRel ns sIdx f0 m0 stF s')) := by
  intro fuel
  induction fuel with
  | zero => intro cur st s _ h; cases h
  | succ f ih =>
    intro cur st s stF hbody hrel hpc
    unfold evalLoopBody at hbody
    by_cases hhit : (stopAtExact && cur == stopOff) = true
    · simp only [hhit, ↓reduceIte, Option.some.injEq] at hbody
      subst hbody
      have hcurEq : cur = stopOff := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hhit; exact hhit.2
      have hrotT : stopAtExact = true := by
        simp only [Bool.and_eq_true] at hhit; exact hhit.1
      refine ⟨hrel.static, symMono_refl _,
        Or.inr ⟨0, s, fun hf => by simp [hrotT] at hf, fun _ => by rw [Nat.zero_add],
          by rw [hpc, hcurEq], rfl, rfl, hrel⟩⟩
    · have hhitF : (stopAtExact && cur == stopOff) = false := Bool.eq_false_iff.mpr hhit
      by_cases hpast : (stopAtExact && stopOff < cur) = true
      · simp [hhitF, hpast] at hbody
      · have hpastF : (stopAtExact && stopOff < cur) = false := Bool.eq_false_iff.mpr hpast
        simp only [hhitF, hpastF, Bool.false_eq_true, ↓reduceIte] at hbody
        split at hbody
        · cases hbody
        · rename_i tgtPc hget
          split at hbody
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            simp only [Option.some.injEq] at hbody; subst hbody
            have hcur : cur < slice.size := getElem?_some_lt hget
            have hstep : AVM.step P s = .next { s with pc := fn.entry.toNat + stopOff } := by
              unfold AVM.step; rw [hpc, hcode cur hcur, hget]; dsimp only [Instr.sem, AVM.dstep]
              rw [← hc.2, Nat.add_sub_of_le hc.1.2]
            refine ⟨hrel.static, symMono_refl _,
              Or.inr ⟨1, { s with pc := fn.entry.toNat + stopOff },
                fun _ => by omega, ?_, rfl, rfl, rfl, symStateRel_withPc _ hrel⟩⟩
            intro r; rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep]
          · cases hbody
        · rename_i ins _ hget
          have hcur : cur < slice.size := getElem?_some_lt hget
          cases hdm : matchDiamondBranch? fn.entry.toNat slice.size sIdx st ins with
          | none =>
            simp only [hdm] at hbody
            cases hs : stepSymSimple sIdx none st ins with
            | none => simp [hs] at hbody
            | some st1 =>
              simp only [hs] at hbody
              have hp1 : SymMono st st1 := by
                have p := stepSymSimple_preserves hs; exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
              obtain ⟨hiF, hmRest⟩ := evalLoopBody_props stopAtExact f (cur + 1) st1 stF
                (staticInv_stepSimple hrel.static hs) hbody
              refine ⟨hiF, symMono_trans hp1 hmRest, ?_⟩
              obtain ⟨_, _, hres⟩ :=
                stepSymSimple_exec hcode hcur hget hs hrel hpc (fun _ h => by cases h)
              rcases hres with ⟨htr, hexp⟩ | ⟨s1, hstep, hpc1, hstk1, hrc1, hrel1⟩
              · left; refine ⟨0, fun r => ?_, liftTrapExplained hmRest hexp⟩
                rw [show 0 + 1 + r = r + 1 by omega]; dsimp only [AVM.run]; rw [htr]
              · obtain ⟨_, _, hrest⟩ := ih (cur + 1) st1 s1 stF hbody hrel1 hpc1
                rcases hrest with ⟨k2, htr2, hexp2⟩ |
                    ⟨k2, s2, hk2, hrun2, hpc2, hstk2, hrc2, hrel2⟩
                · left; refine ⟨1 + k2, fun r => ?_, hexp2⟩
                  have h1 : ∀ t, AVM.run P (1 + t) s = AVM.run P t s1 := fun t => by
                    rw [Nat.add_comm 1 t]; dsimp only [AVM.run]; rw [hstep]
                  rw [show (1 + k2) + 1 + r = 1 + (k2 + 1 + r) by omega, h1]
                  exact htr2 r
                · right; exact ⟨1 + k2, s2, fun _ => by omega,
                    avm_run_step_next hstep hrun2, hpc2, hstk2.trans hstk1, hrc2.trans hrc1, hrel2⟩
          | some p =>
            obtain ⟨len, firstIsTrue, secondOff⟩ := p
            simp only [hdm] at hbody
            split at hbody
            · cases hs1 : scanArmUntilJmp fn.entry.toNat slice sIdx len firstIsTrue slice.size
                  (cur + 1) st with
              | none => simp [hs1] at hbody
              | some p1 =>
                obtain ⟨mergeOff, st1⟩ := p1
                simp only [hs1] at hbody
                cases hs2 : scanArmToMerge fn.entry.toNat slice sIdx len (!firstIsTrue)
                    mergeOff slice.size secondOff st with
                | none => simp [hs2] at hbody
                | some st2 =>
                  simp only [hs2] at hbody
                  cases hm : mergeSymStates len (if firstIsTrue then st1 else st2)
                      (if firstIsTrue then st2 else st1) with
                  | none => simp [hm] at hbody
                  | some stM =>
                    simp only [hm] at hbody
                    obtain ⟨hi1, _, hm1⟩ := scanArmUntilJmp_props slice.size (cur + 1) st mergeOff
                      st1 hrel.static hs1
                    obtain ⟨hi2, hm2⟩ :=
                      scanArmToMerge_props slice.size secondOff st st2 hrel.static hs2
                    have hiT : StaticInv ns (if firstIsTrue then st1 else st2) := by
                      cases firstIsTrue; exact hi2; exact hi1
                    have hiF0 : StaticInv ns (if firstIsTrue then st2 else st1) := by
                      cases firstIsTrue; exact hi1; exact hi2
                    obtain ⟨_, _, _, _, hiM, hmMT, hmMF⟩ := mergeSymStates_props hiT hiF0 hm
                    have hmM : SymMono st stM := by
                      cases firstIsTrue
                      · exact symMono_trans hm2 hmMT
                      · exact symMono_trans hm1 hmMT
                    obtain ⟨hiF, hmRest⟩ := evalLoopBody_props stopAtExact f mergeOff stM stF
                      hiM hbody
                    refine ⟨hiF, symMono_trans hmM hmRest, ?_⟩
                    obtain ⟨_, hbr⟩ := matchDiamondBranch?_exec hcode hcur hget hdm hrel hpc
                    by_cases hdir :
                        (decide (AVM.frameGet f0 sIdx < AVM.frameGet f0 len) == firstIsTrue) = true
                    · have hcond1 : firstIsTrue = true →
                          AVM.frameGet f0 sIdx < AVM.frameGet f0 len := by
                        intro hf; rw [hf] at hdir; simpa using hdir
                      have hcond1' : if firstIsTrue then AVM.frameGet f0 sIdx < AVM.frameGet f0 len
                          else ¬ (AVM.frameGet f0 sIdx < AVM.frameGet f0 len) := by
                        cases firstIsTrue <;> simp at hdir ⊢ <;> exact hdir
                      have hstep1 :
                          AVM.step P s = .next { s with pc := fn.entry.toNat + (cur + 1) } := by
                        simpa [hdir] using hbr
                      obtain ⟨_, _, _, hres1⟩ := scanArmUntilJmp_exec hcode hcond1 slice.size
                        (cur + 1) st { s with pc := fn.entry.toNat + (cur + 1) } mergeOff st1
                        hs1 (symStateRel_withPc _ hrel) rfl
                      rcases hres1 with ⟨k1, htr1, hexp1⟩ |
                          ⟨k1, sM, hrun1, hpcM, hstk1, hrc1, hrel1⟩
                      · left
                        have hmToF : SymMono st1 stF := by
                          have hm1M : SymMono st1 stM := by
                            cases firstIsTrue; exact hmMF; exact hmMT
                          exact symMono_trans hm1M hmRest
                        refine ⟨1 + k1, fun r => ?_, liftTrapExplained hmToF hexp1⟩
                        have h1 : ∀ t,
                            AVM.run P (1 + t) s =
                              AVM.run P t { s with pc := fn.entry.toNat + (cur + 1) } :=
                          fun t => by rw [Nat.add_comm 1 t]; dsimp only [AVM.run]; rw [hstep1]
                        rw [show (1 + k1) + 1 + r = 1 + (k1 + 1 + r) by omega, h1]
                        exact htr1 r
                      · have hmMerge' : mergeSymStates len (if firstIsTrue then st1 else st2)
                            (if firstIsTrue then st2 else st1) = some stM := hm
                        have hrelM : SymStateRel ns sIdx f0 m0 stM sM :=
                          symStateRel_merge_arm firstIsTrue hiM hmMerge' hrel1 hcond1'
                        obtain ⟨_, _, hrest⟩ := ih mergeOff stM sM stF hbody hrelM hpcM
                        rcases hrest with ⟨k2, htr2, hexp2⟩ |
                            ⟨k2, s2, hk2, hrun2, hpc2, hstk2, hrc2, hrel2⟩
                        · left; refine ⟨(1 + k1) + k2, fun r => ?_, hexp2⟩
                          exact avm_run_compose_trap (avm_run_step_next hstep1 hrun1) htr2 r
                        · right; refine ⟨(1 + k1) + k2, s2, fun _ => by omega,
                            avm_run_compose (avm_run_step_next hstep1 hrun1) hrun2, hpc2,
                            hstk2.trans hstk1, hrc2.trans hrc1, hrel2⟩
                    · have hdirF :
                          (decide (AVM.frameGet f0 sIdx < AVM.frameGet f0 len) == firstIsTrue) =
                            false :=
                        Bool.eq_false_iff.mpr hdir
                      have hcond2 : (!firstIsTrue) = true →
                          AVM.frameGet f0 sIdx < AVM.frameGet f0 len := by
                        intro hf; cases firstIsTrue <;> simp at hf hdirF ⊢; exact hdirF
                      have hcond2' : if (!firstIsTrue) then
                            AVM.frameGet f0 sIdx < AVM.frameGet f0 len
                          else ¬ (AVM.frameGet f0 sIdx < AVM.frameGet f0 len) := by
                        cases firstIsTrue <;> simp at hdirF ⊢ <;> exact hdirF
                      have hstep2 :
                          AVM.step P s = .next { s with pc := fn.entry.toNat + secondOff } := by
                        simpa [hdirF] using hbr
                      obtain ⟨_, _, hres2⟩ := scanArmToMerge_exec hcode hcond2 slice.size
                        secondOff st { s with pc := fn.entry.toNat + secondOff } st2
                        hs2 (symStateRel_withPc _ hrel) rfl
                      rcases hres2 with ⟨k1, htr1, hexp1⟩ |
                          ⟨k1, sM, hrun1, hpcM, hstk1, hrc1, hrel2⟩
                      · left
                        have hmToF : SymMono st2 stF := by
                          have hm2M : SymMono st2 stM := by
                            cases firstIsTrue; exact hmMT; exact hmMF
                          exact symMono_trans hm2M hmRest
                        refine ⟨1 + k1, fun r => ?_, liftTrapExplained hmToF hexp1⟩
                        have h1 : ∀ t,
                            AVM.run P (1 + t) s =
                              AVM.run P t { s with pc := fn.entry.toNat + secondOff } :=
                          fun t => by rw [Nat.add_comm 1 t]; dsimp only [AVM.run]; rw [hstep2]
                        rw [show (1 + k1) + 1 + r = 1 + (k1 + 1 + r) by omega, h1]
                        exact htr1 r
                      · have hmMerge' : mergeSymStates len (if (!firstIsTrue) then st2 else st1)
                            (if (!firstIsTrue) then st1 else st2) = some stM := by
                          cases firstIsTrue <;> exact hm
                        have hrelM : SymStateRel ns sIdx f0 m0 stM sM :=
                          symStateRel_merge_arm (!firstIsTrue) hiM hmMerge' hrel2 hcond2'
                        obtain ⟨_, _, hrest⟩ := ih mergeOff stM sM stF hbody hrelM hpcM
                        rcases hrest with ⟨k2, htr2, hexp2⟩ |
                            ⟨k2, s2, hk2, hrun2, hpc2, hstk2, hrc2, hrel2⟩
                        · left; refine ⟨(1 + k1) + k2, fun r => ?_, hexp2⟩
                          exact avm_run_compose_trap (avm_run_step_next hstep2 hrun1) htr2 r
                        · right; refine ⟨(1 + k1) + k2, s2, fun _ => by omega,
                            avm_run_compose (avm_run_step_next hstep2 hrun1) hrun2, hpc2,
                            hstk2.trans hstk1, hrc2.trans hrc1, hrel2⟩
            · cases hbody

private theorem scanMovBridge_mov_step {sIdx d a : Slot} {st st' : SymState}
    (ha : a.toNat < st.slots.size)
    (hset : st.setSlot d st.slots[a.toNat] = some st') :
    stepSymSimple sIdx none st (.mov d a) = some st' := by
  unfold stepSymSimple
  have hget : st.slots.getD a.toNat .unk = st.slots[a.toNat] := by simp [Array.getD, ha]
  simp only [ha, ↓reduceIte, hget, hset]

private theorem evalSymVal_setSlot_unch {st st' : SymState} {d : Slot} {sv1 sv : SymVal}
    {sIdx : Slot} {f0 : List UInt64} {m0 : Mem 64}
    (hset : st.setSlot d sv1 = some st') :
    evalSymVal st' sIdx f0 m0 sv = evalSymVal st sIdx f0 m0 sv := by
  unfold SymState.setSlot at hset
  split at hset
  · simp only [Option.some.injEq] at hset; subst hset; cases sv <;> rfl
  · cases hset

private theorem symMono_setSlot {st st' : SymState} {d : Slot} {sv : SymVal}
    (hset : st.setSlot d sv = some st') : SymMono st st' := by
  have hst' : d.toNat < st.slots.size ∧ st.slots.size = st.written.size ∧
      st' = { st with
        slots := st.slots.set! d.toNat sv
        written := st.written.set! d.toNat true } := by
    unfold SymState.setSlot at hset
    by_cases h : (d.toNat < st.slots.size && st.slots.size == st.written.size) = true
    · simp only [h, ↓reduceIte, Option.some.injEq] at hset
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨h.1, h.2, hset.symm⟩
    · simp [h] at hset
  obtain ⟨hd, hsz, rfl⟩ := hst'
  have hdW : d.toNat < st.written.size := hsz ▸ hd
  refine ⟨fun x hx => hx, fun ha => ⟨ha, rfl, rfl, rfl, rfl⟩, fun hs => ⟨hs, rfl⟩, fun k hk => ?_⟩
  have hopt : (st.written.set! d.toNat true)[k]? =
      if d.toNat = k then some true else st.written[k]? := by
    simp only [Array.set!, Array.getElem?_setIfInBounds, hdW, ↓reduceIte]
  have hgd : ∀ (a : Array Bool) (i : Nat), a.getD i false = a[i]?.getD false := fun a i => by
    by_cases h : i < a.size <;> simp [Array.getD, h]
  rw [hgd (st.written.set! d.toNat true) k, hopt]
  rw [hgd st.written k] at hk
  by_cases hkd : d.toNat = k
  · simp [hkd]
  · simpa [hkd] using hk

public theorem scanMovBridge_props {ns : Nat} {fnEntry : Nat} {slice : Array Instr} :
    ∀ fuel cur st tgtOff st',
      StaticInv ns st →
      scanMovBridge fnEntry slice fuel cur st = some (tgtOff, st') →
      StaticInv ns st' ∧ SymMono st st' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f ih =>
    intro cur st tgtOff st' hinv hbr
    unfold scanMovBridge at hbr
    split at hbr
    · rename_i tgtPc _; split at hbr
      · dsimp only at hbr; split at hbr
        · simp only [Option.some.injEq, Prod.mk.injEq] at hbr
          obtain ⟨_, rfl⟩ := hbr; exact ⟨hinv, symMono_refl _⟩
        · cases hbr
      · cases hbr
    · rename_i d a _; split at hbr
      · rename_i ha; split at hbr
        · cases hbr
        · rename_i st1 hset
          have hset' : st.setSlot d st.slots[a.toNat] = some st1 := hset
          have hs := scanMovBridge_mov_step (sIdx := 0) ha hset'
          have hm1 := symMono_setSlot hset'
          obtain ⟨hi', hm'⟩ := ih (cur + 1) st1 tgtOff st' (staticInv_stepSimple hinv hs) hbr
          exact ⟨hi', symMono_trans hm1 hm'⟩
      · cases hbr
    · cases hbr

public theorem scanMovBridge_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {f0 : List UInt64} {m0 : Mem 64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?) :
    ∀ fuel cur st s tgtOff st',
      scanMovBridge fn.entry.toNat slice fuel cur st = some (tgtOff, st') →
      SymStateRel ns sIdx f0 m0 st s → s.pc = fn.entry.toNat + cur →
      StaticInv ns st' ∧ SymMono st st' ∧
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = fn.entry.toNat + tgtOff ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
          SymStateRel ns sIdx f0 m0 st' s' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f ih =>
    intro cur st s tgtOff st' hbr hrel hpc
    unfold scanMovBridge at hbr
    split at hbr
    · rename_i tgtPc hget
      have hcur : cur < slice.size := getElem?_some_lt hget
      split at hbr
      · rename_i hle; dsimp only at hbr; split at hbr
        · simp only [Option.some.injEq, Prod.mk.injEq] at hbr
          obtain ⟨htgt, rfl⟩ := hbr
          have hstep : AVM.step P s = .next { s with pc := fn.entry.toNat + tgtOff } := by
            unfold AVM.step; rw [hpc, hcode cur hcur, hget]; dsimp only [Instr.sem, AVM.dstep]
            rw [← htgt, Nat.add_sub_of_le hle]
          refine ⟨hrel.static, symMono_refl _, 1, { s with pc := fn.entry.toNat + tgtOff },
            by omega, ?_, rfl, rfl, rfl, symStateRel_withPc _ hrel⟩
          intro r; rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep]
        · cases hbr
      · cases hbr
    · rename_i d a hget
      have hcur : cur < slice.size := getElem?_some_lt hget
      split at hbr
      · rename_i ha; split at hbr
        · cases hbr
        · rename_i st1 hset
          have hset' : st.setSlot d st.slots[a.toNat] = some st1 := hset
          have hs := scanMovBridge_mov_step (sIdx := sIdx) ha hset'
          have hm1 := symMono_setSlot hset'
          let val := AVM.frameGet s.frame a
          let s1 : AVM.State :=
            { s with pc := fn.entry.toNat + (cur + 1), frame := AVM.frameSet s.frame d val }
          have hstep : AVM.step P s = .next s1 := by
            unfold AVM.step; rw [hpc, hcode cur hcur, hget]
            dsimp only [Instr.sem, AVM.dstep]; simp only [s1, val, hpc, Nat.add_assoc]; rfl
          have hst1S : StaticInv ns st1 := staticInv_stepSimple hrel.static hs
          have hgetD : st.slots.getD a.toNat .unk = st.slots[a.toNat] := by simp [Array.getD, ha]
          have hsetD : st.setSlot d (st.slots.getD a.toNat .unk) = some st1 := by
            rw [hgetD]; exact hset'
          have heval : st.slots.getD a.toNat .unk ≠ .unk →
              evalSymVal st1 sIdx f0 m0 (st.slots.getD a.toNat .unk) = some val := by
            intro hne
            obtain ⟨_, v, hev, hfg⟩ := symVal_get_eq hrel rfl hne
            rw [evalSymVal_setSlot_unch hsetD, hev]; exact congrArg some hfg.symm
          have hrel1 : SymStateRel ns sIdx f0 m0 st1 s1 :=
            symStateRel_withPc (fn.entry.toNat + (cur + 1))
              (symStateRel_setSlot hrel hsetD hst1S heval)
          obtain ⟨hi', hm', k2, s2, hk2, hrun2, hpc2, hstk2, hrc2, hrel2⟩ :=
            ih (cur + 1) st1 s1 tgtOff st' hbr hrel1 rfl
          exact ⟨hi', symMono_trans hm1 hm', 1 + k2, s2, by omega,
            avm_run_step_next hstep hrun2, hpc2, hstk2, hrc2, hrel2⟩
      · cases hbr
    · cases hbr

private theorem matchRotLatch_props {fnEntry : Nat} {slice : Array Instr} {hdr latch : Nat}
    {linfo : RotLatchInfo} (hm : matchRotLatch? fnEntry slice hdr latch = some linfo) :
    linfo.bodyOff = hdr ∧ linfo.latchOff = latch ∧ linfo.sIdx ≠ linfo.sLim := by
  unfold matchRotLatch? at hm
  split at hm
  · split at hm
    · split at hm
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
        simp only [Option.some.injEq] at hm; subst hm; exact ⟨rfl, rfl, hc.1.2⟩
      · cases hm
    · split at hm <;> try cases hm
      split at hm
      · split at hm <;> try cases hm
        rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
        dsimp only at hm; split at hm
        · split at hm <;>
            (dsimp only at hm; simp only [Option.some.injEq] at hm
             subst hm; exact ⟨rfl, rfl, hc.1.1.2⟩)
        · cases hm
      · cases hm
    · cases hm
  · cases hm

public theorem findRotLatchAux_sound {fnEntry : Nat} {slice : Array Instr} {hdr : Nat} :
    ∀ fuel cur linfo,
      findRotLatchAux fnEntry slice hdr fuel cur = some linfo →
      matchRotLatch? fnEntry slice hdr linfo.latchOff = some linfo := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ f ih =>
    intro cur linfo hf
    unfold findRotLatchAux at hf
    cases hm : matchRotLatch? fnEntry slice hdr cur with
    | some l2 =>
      simp only [hm, Option.some.injEq] at hf; subst hf
      rw [(matchRotLatch_props hm).2.1]; exact hm
    | none => simp only [hm] at hf; exact ih (cur + 1) linfo hf

public theorem stepRotLatchSym_props {ns fnEntry : Nat} {slice : Array Instr} {hdr : Nat}
    {linfo : RotLatchInfo} {stBody stBack stExit : SymState}
    (hm : matchRotLatch? fnEntry slice hdr linfo.latchOff = some linfo)
    (hinv : StaticInv ns stBody)
    (hsym : stepRotLatchSym fnEntry slice linfo stBody = some (stBack, stExit)) :
    linfo.bodyOff = hdr ∧
      StaticInv ns stBack ∧ SymMono stBody stBack ∧
      StaticInv ns stExit ∧ SymMono stBody stExit := by
  have hb := (matchRotLatch_props hm).1
  unfold stepRotLatchSym at hsym
  by_cases hij : linfo.isIncJlt = true
  · simp only [hij, ↓reduceIte] at hsym
    split at hsym
    · cases hset : stBody.setSlot linfo.sIdx (.nextIdx linfo.sIdx) with
      | none => simp [hset] at hsym
      | some stNext =>
        simp only [hset, Option.some.injEq, Prod.mk.injEq] at hsym
        obtain ⟨rfl, rfl⟩ := hsym
        exact ⟨hb, staticInv_setSlot hinv hset (Or.inr ⟨by simp, by simp⟩), symMono_setSlot hset,
          staticInv_setSlot hinv hset (Or.inr ⟨by simp, by simp⟩), symMono_setSlot hset⟩
    · cases hsym
  · have hijF : linfo.isIncJlt = false := Bool.eq_false_iff.mpr hij
    simp only [hijF, Bool.false_eq_true, ↓reduceIte] at hsym
    cases hcmp : linfo.hCmp? with
    | none => simp [hcmp] at hsym
    | some hc =>
      simp only [hcmp] at hsym
      split at hsym
      · cases hset : stBody.setSlot hc .unk with
        | none => simp [hset] at hsym
        | some stCmp =>
          simp only [hset] at hsym
          have hinvC := staticInv_setSlot hinv hset (Or.inr ⟨by simp, by simp⟩)
          have hmC := symMono_setSlot hset
          cases hbBr : scanMovBridge fnEntry slice 6 linfo.backOff stCmp with
          | none => simp [hbBr] at hsym
          | some pb =>
            obtain ⟨bTgt, stB⟩ := pb
            simp only [hbBr] at hsym
            split at hsym
            · cases hsym
            · obtain ⟨hiB, hmCB⟩ := scanMovBridge_props 6 linfo.backOff stCmp bTgt stB hinvC hbBr
              by_cases hex : linfo.exitBridge = true
              · simp only [hex, ↓reduceIte] at hsym
                cases heBr : scanMovBridge fnEntry slice 6 (linfo.latchOff + 2) stCmp with
                | none => simp [heBr] at hsym
                | some pe =>
                  obtain ⟨eTgt, stE⟩ := pe
                  simp only [heBr] at hsym
                  split at hsym
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hsym
                    obtain ⟨rfl, rfl⟩ := hsym
                    obtain ⟨hiE, hmCE⟩ :=
                      scanMovBridge_props 6 (linfo.latchOff + 2) stCmp eTgt stE hinvC heBr
                    exact ⟨hb, hiB, symMono_trans hmC hmCB, hiE, symMono_trans hmC hmCE⟩
                  · cases hsym
              · have hexF : linfo.exitBridge = false := Bool.eq_false_iff.mpr hex
                simp only [hexF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at hsym
                obtain ⟨rfl, rfl⟩ := hsym
                exact ⟨hb, hiB, symMono_trans hmC hmCB, hinvC, hmC⟩
      · cases hsym

public theorem stepRotLatch_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns hdr : Nat} {linfo : RotLatchInfo} {f0 : List UInt64} {m0 : Mem 64}
    {stBody stBack stExit : SymState} {s : AVM.State}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hm : matchRotLatch? fn.entry.toNat slice hdr linfo.latchOff = some linfo)
    (hsym : stepRotLatchSym fn.entry.toNat slice linfo stBody = some (stBack, stExit))
    (hrel : SymStateRel ns linfo.sIdx f0 m0 stBody s)
    (hpc : s.pc = fn.entry.toNat + linfo.latchOff)
    (hlim : stBody.slots.getD linfo.sLim.toNat .unk = .init linfo.sLim) :
    (AVM.frameGet f0 linfo.sIdx + 1 < AVM.frameGet f0 linfo.sLim →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = fn.entry.toNat + hdr ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
        SymStateRel ns linfo.sIdx f0 m0 stBack s') ∧
    (¬ (AVM.frameGet f0 linfo.sIdx + 1 < AVM.frameGet f0 linfo.sLim) →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = fn.entry.toNat + linfo.exitOff ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
        SymStateRel ns linfo.sIdx f0 m0 stExit s') := by
  rcases linfo with ⟨sIdx, sLim, nIdx, hCmp?, bodyOff, latchOff, backOff, exitOff, isIncJlt,
    exitBridge⟩
  dsimp only at hrel hpc hlim hsym hm ⊢
  obtain ⟨_, vLim, hevLim, hfgLim⟩ := symVal_get_eq hrel hlim (by simp)
  have hvLim : AVM.frameGet f0 sLim = vLim := by simpa [evalSymVal] using hevLim
  have hsLimEq : AVM.frameGet s.frame sLim = AVM.frameGet f0 sLim := by rw [hfgLim, hvLim]
  unfold matchRotLatch? at hm
  split at hm
  · rename_i hleLatch
    split at hm
    · rename_i si sl bPc hget
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hc
        simp only [Option.some.injEq] at hm
        injection hm with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        subst h1 h2 h3 h4 h5 h7 h8 h9 h10
        have hlatchLt : latchOff < slice.size := getElem?_some_lt hget
        unfold stepRotLatchSym at hsym
        simp only [↓reduceIte] at hsym
        split at hsym
        · rename_i hsi
          cases hset : stBody.setSlot si (.nextIdx si) with
          | none => simp [hset] at hsym
          | some stNext =>
            simp only [hset, Option.some.injEq, Prod.mk.injEq] at hsym
            obtain ⟨rfl, rfl⟩ := hsym
            have hsiEq : stBody.slots.getD si.toNat .unk = .init si := by
              have hsi' : (stBody.slots.getD si.toNat .unk == .init si) = true := hsi
              cases hv : stBody.slots.getD si.toNat .unk
              all_goals first
                | (rw [hv] at hsi'; exact congrArg SymVal.init (beq_iff_eq.mp hsi'))
                | (rw [hv] at hsi'; exact False.elim (Bool.false_ne_true hsi'))
            obtain ⟨_, vIdx, hevIdx, hfgIdx⟩ := symVal_get_eq hrel hsiEq (by simp)
            have hvIdx : AVM.frameGet f0 si = vIdx := by simpa [evalSymVal] using hevIdx
            have hsIdxEq : AVM.frameGet s.frame si = AVM.frameGet f0 si := by rw [hfgIdx, hvIdx]
            let vi := AVM.frameGet f0 si + 1
            let f1 := AVM.frameSet s.frame si vi
            have hlimF1 : AVM.frameGet f1 sl = AVM.frameGet f0 sl := by
              rw [frameGet_frameSet_ne vi (slot_toNat_ne_of_ne hc.1.2), hsLimEq]
            have hstep : AVM.step P s = .next { s with
                pc := if vi < AVM.frameGet f0 sl then fn.entry.toNat + hdr
                  else fn.entry.toNat + (latchOff + 1),
                frame := f1 } := by
              unfold AVM.step; rw [hpc, hcode _ hlatchLt, hget]
              dsimp only [Instr.sem, AVM.dstep]; simp only [hsIdxEq, hpc]
              change AVM.StepResult.next { s with
                pc := if vi < AVM.frameGet f1 sl then bPc.toNat
                  else (fn.entry.toNat + latchOff) + 1,
                frame := f1 } = _
              rw [hlimF1, ← hc.1.1.2, Nat.add_sub_of_le hc.1.1.1]
              by_cases hlt : vi < AVM.frameGet f0 sl <;> simp [hlt, Nat.add_assoc]
            have hinvN := staticInv_setSlot hrel.static hset (Or.inr ⟨by simp, by simp⟩)
            have hrel1 : SymStateRel ns si f0 m0 stNext { s with frame := f1 } :=
              symStateRel_setSlot hrel hset hinvN (fun _ => by simp [evalSymVal, vi])
            constructor
            · intro hlt
              refine ⟨1, { s with pc := fn.entry.toNat + hdr, frame := f1 }, by omega,
                fun r => ?_, rfl, rfl, rfl, symStateRel_withPc _ hrel1⟩
              rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep]; simp [vi, hlt]
            · intro hnlt
              refine ⟨1, { s with pc := fn.entry.toNat + (latchOff + 1), frame := f1 }, by omega,
                fun r => ?_, rfl, rfl, rfl, symStateRel_withPc _ hrel1⟩
              rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep]; simp [vi, hnlt]
        · cases hsym
      · cases hm
    · rename_i hc ni sl hget
      split at hm <;> try cases hm
      split at hm
      · rename_i nIdx0 sIdx0 jSlot backPc hgetM1 hgetP1
        split at hm <;> try cases hm
        rename_i hc2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hc2
        dsimp only at hm
        split at hm
        · rename_i hbrOk
          simp only [Option.some.injEq] at hm
          injection hm with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          subst h1 h2 h3 h4 h5 h7 h9
          have hlatchLt : latchOff < slice.size := getElem?_some_lt hget
          have hlatchP1 : latchOff + 1 < slice.size := getElem?_some_lt hgetP1
          unfold stepRotLatchSym at hsym
          simp only [Bool.false_eq_true, ↓reduceIte] at hsym
          split at hsym
          · rename_i hni
            cases hsetC : stBody.setSlot hc .unk with
            | none => simp [hsetC] at hsym
            | some stCmp =>
              simp only [hsetC] at hsym
              cases hbBr : scanMovBridge fn.entry.toNat slice 6
                  (backPc.toNat - fn.entry.toNat) stCmp with
              | none => simp [hbBr] at hsym
              | some pb =>
                obtain ⟨bTgt, stB⟩ := pb
                simp only [hbBr] at hsym
                split at hsym
                · cases hsym
                · rename_i hbt
                  have hbtEq : bTgt = hdr := by simpa using hbt
                  have hniEq : stBody.slots.getD ni.toNat .unk = .nextIdx sIdx0 := by
                    have hni' : (stBody.slots.getD ni.toNat .unk == .nextIdx sIdx0) = true := hni
                    cases hv : stBody.slots.getD ni.toNat .unk
                    all_goals first
                      | (rw [hv] at hni'; exact congrArg SymVal.nextIdx (beq_iff_eq.mp hni'))
                      | (rw [hv] at hni'; exact False.elim (Bool.false_ne_true hni'))
                  obtain ⟨_, vNi, hevNi, hfgNi⟩ := symVal_get_eq hrel hniEq (by simp)
                  have hvNi : AVM.frameGet f0 sIdx0 + 1 = vNi := by simpa [evalSymVal] using hevNi
                  have hsNiEq : AVM.frameGet s.frame ni = AVM.frameGet f0 sIdx0 + 1 := by
                    rw [hfgNi, hvNi]
                  let cval : UInt64 :=
                    if AVM.frameGet f0 sIdx0 + 1 < AVM.frameGet f0 sl then 1 else 0
                  let s1 : AVM.State := { s with
                    pc := fn.entry.toNat + (latchOff + 1),
                    frame := AVM.frameSet s.frame hc cval }
                  have hstep1 : AVM.step P s = .next s1 := by
                    unfold AVM.step; rw [hpc, hcode _ hlatchLt, hget]
                    dsimp only [Instr.sem, AVM.dstep]; unfold evalCmp evalCmpBool
                    simp [s1, cval, hsNiEq, hsLimEq, hpc, Nat.add_assoc]
                  have hhcLt : hc.toNat < s.frame.length := by
                    rw [hrel.fLen, ← hrel.static.slotsSz]
                    unfold SymState.setSlot at hsetC
                    split at hsetC
                    · rename_i hcs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
                      exact hcs.1
                    · cases hsetC
                  have hinvC := staticInv_setSlot hrel.static hsetC (Or.inr ⟨by simp, by simp⟩)
                  have hrel1 : SymStateRel ns sIdx0 f0 m0 stCmp s1 :=
                    symStateRel_withPc (fn.entry.toNat + (latchOff + 1))
                      (symStateRel_setSlot hrel hsetC hinvC (fun h => absurd rfl h))
                  have hfgC : AVM.frameGet s1.frame hc = cval :=
                    frameGet_frameSet_self cval hhcLt
                  have hbrTgt : AVM.step P s1 = .next { s1 with
                      pc := if AVM.frameGet f0 sIdx0 + 1 < AVM.frameGet f0 sl then
                          fn.entry.toNat + (backPc.toNat - fn.entry.toNat)
                        else fn.entry.toNat + (latchOff + 2) } := by
                    unfold AVM.step; dsimp only [s1]
                    rw [hcode _ hlatchP1, hgetP1]; dsimp only [Instr.sem, AVM.dstep]
                    rw [hc2.1.1.1.2, hfgC]
                    by_cases hlt : AVM.frameGet f0 sIdx0 + 1 < AVM.frameGet f0 sl
                    · have hne0 : ((1 : UInt64) != 0) = true := rfl
                      simp [cval, hlt, hne0, Nat.add_sub_of_le hc2.2]
                    · simp [cval, hlt, show fn.entry.toNat + (latchOff + 1) + 1 =
                        fn.entry.toNat + (latchOff + 2) by omega]
                  cases hx : scanMovBridgeTarget fn.entry.toNat slice 6 (latchOff + 2) with
                  | none =>
                    simp only [hx] at h8 h10
                    obtain rfl := h8
                    obtain rfl := h10
                    simp only [Bool.false_eq_true, ↓reduceIte,
                      Option.some.injEq, Prod.mk.injEq] at hsym ⊢
                    obtain ⟨rfl, rfl⟩ := hsym
                    constructor
                    · intro hlt
                      have hstep2 : AVM.step P s1 = .next
                          { s1 with pc := fn.entry.toNat + (backPc.toNat - fn.entry.toNat) } := by
                        simpa [hlt] using hbrTgt
                      have hrel2 := symStateRel_withPc
                        (fn.entry.toNat + (backPc.toNat - fn.entry.toNat)) hrel1
                      obtain ⟨_, _, kb, sB, hkb, hrunB, hpcB, hstkB, hrcB, hrelB⟩ :=
                        scanMovBridge_exec hcode 6 (backPc.toNat - fn.entry.toNat)
                          stCmp _ bTgt stB hbBr hrel2 rfl
                      refine ⟨2 + kb, sB, by omega, fun r => ?_, hbtEq ▸ hpcB,
                        hstkB, hrcB, hrelB⟩
                      rw [show (2 + kb) + r = 1 + (1 + (kb + r)) by omega]
                      rw [Nat.add_comm 1 (1 + (kb + r))]; dsimp only [AVM.run]; rw [hstep1]
                      rw [Nat.add_comm 1 (kb + r)]; dsimp only [AVM.run]; rw [hstep2]
                      exact hrunB r
                    · intro hnlt
                      have hstep2 : AVM.step P s1 = .next
                          { s1 with pc := fn.entry.toNat + (latchOff + 2) } := by
                        simpa [hnlt] using hbrTgt
                      have hrel2 := symStateRel_withPc (fn.entry.toNat + (latchOff + 2)) hrel1
                      refine ⟨2, { s1 with pc := fn.entry.toNat + (latchOff + 2) }, by omega,
                        fun r => ?_, rfl, rfl, rfl, hrel2⟩
                      rw [show 2 + r = 1 + (1 + r) by omega]
                      rw [Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hstep1]
                      rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hstep2]
                  | some eo =>
                    simp only [hx] at h8 h10
                    obtain rfl := h8
                    obtain rfl := h10
                    simp only [↓reduceIte] at hsym ⊢
                    cases hbEx : scanMovBridge fn.entry.toNat slice 6 (latchOff + 2) stCmp with
                    | none => simp [hbEx] at hsym
                    | some pe =>
                      obtain ⟨eTgt, stE⟩ := pe
                      simp only [hbEx] at hsym
                      split at hsym
                      · rename_i heEo
                        simp only [Option.some.injEq, Prod.mk.injEq] at hsym
                        obtain ⟨rfl, rfl⟩ := hsym
                        have heEq : eTgt = eo := by simpa using heEo
                        constructor
                        · intro hlt
                          have hstep2 : AVM.step P s1 = .next
                              { s1 with
                                pc := fn.entry.toNat + (backPc.toNat - fn.entry.toNat) } := by
                            simpa [hlt] using hbrTgt
                          have hrel2 := symStateRel_withPc
                            (fn.entry.toNat + (backPc.toNat - fn.entry.toNat)) hrel1
                          obtain ⟨_, _, kb, sB, hkb, hrunB, hpcB, hstkB, hrcB, hrelB⟩ :=
                            scanMovBridge_exec hcode 6 (backPc.toNat - fn.entry.toNat)
                              stCmp _ bTgt stB hbBr hrel2 rfl
                          refine ⟨2 + kb, sB, by omega, fun r => ?_, hbtEq ▸ hpcB,
                            hstkB, hrcB, hrelB⟩
                          rw [show (2 + kb) + r = 1 + (1 + (kb + r)) by omega]
                          rw [Nat.add_comm 1 (1 + (kb + r))]; dsimp only [AVM.run]; rw [hstep1]
                          rw [Nat.add_comm 1 (kb + r)]; dsimp only [AVM.run]; rw [hstep2]
                          exact hrunB r
                        · intro hnlt
                          have hstep2 : AVM.step P s1 = .next
                              { s1 with pc := fn.entry.toNat + (latchOff + 2) } := by
                            simpa [hnlt] using hbrTgt
                          have hrel2 := symStateRel_withPc (fn.entry.toNat + (latchOff + 2)) hrel1
                          obtain ⟨_, _, ke, sE, hke, hrunE, hpcE, hstkE, hrcE, hrelE⟩ :=
                            scanMovBridge_exec hcode 6 (latchOff + 2)
                              stCmp _ eTgt stE hbEx hrel2 rfl
                          refine ⟨2 + ke, sE, by omega, fun r => ?_, heEq ▸ hpcE,
                            hstkE, hrcE, hrelE⟩
                          rw [show (2 + ke) + r = 1 + (1 + (ke + r)) by omega]
                          rw [Nat.add_comm 1 (1 + (ke + r))]; dsimp only [AVM.run]; rw [hstep1]
                          rw [Nat.add_comm 1 (ke + r)]; dsimp only [AVM.run]; rw [hstep2]
                          exact hrunE r
                      · cases hsym
          · cases hsym
        · cases hm
      · cases hm
    · cases hm
  · cases hm

public structure SymFieldsEq (s1 s2 : SymState) : Prop where
  arithDone : s1.arithDone = s2.arithDone
  stored : s1.stored = s2.stored
  arithOp : s1.arithOp = s2.arithOp
  srcA : s1.srcA? = s2.srcA?
  srcB : s1.srcB? = s2.srcB?
  sOut : s1.sOut? = s2.sOut?
  sCarry : s1.sCarry? = s2.sCarry?
  loadsDone : s1.loadsDone = s2.loadsDone

private theorem setSlot_fields {st st' : SymState} {d : Slot} {sv : SymVal}
    (h : st.setSlot d sv = some st') : SymFieldsEq st' st := by
  unfold SymState.setSlot at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

private theorem symFieldsEq_trans {a b c : SymState}
    (h1 : SymFieldsEq a b) (h2 : SymFieldsEq b c) : SymFieldsEq a c :=
  ⟨h1.arithDone.trans h2.arithDone, h1.stored.trans h2.stored, h1.arithOp.trans h2.arithOp,
   h1.srcA.trans h2.srcA, h1.srcB.trans h2.srcB, h1.sOut.trans h2.sOut,
   h1.sCarry.trans h2.sCarry, h1.loadsDone.trans h2.loadsDone⟩

private theorem scanMovBridge_fields {fnEntry : Nat} {slice : Array Instr} :
    ∀ fuel cur st tgt st',
      scanMovBridge fnEntry slice fuel cur st = some (tgt, st') → SymFieldsEq st' st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ f ih =>
    intro cur st tgt st' h
    unfold scanMovBridge at h
    split at h
    · split at h
      · dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases h
      · cases h
    · split at h
      · split at h
        · cases h
        · rename_i st1 hset
          exact symFieldsEq_trans (ih _ _ _ _ h) (setSlot_fields hset)
      · cases h
    · cases h

public theorem stepRotLatchSym_fields {fnEntry : Nat} {slice : Array Instr}
    {linfo : RotLatchInfo} {stBody stBack stExit : SymState}
    (h : stepRotLatchSym fnEntry slice linfo stBody = some (stBack, stExit)) :
    SymFieldsEq stBack stBody ∧ SymFieldsEq stExit stBody := by
  unfold stepRotLatchSym at h
  by_cases hij : linfo.isIncJlt = true
  · simp only [hij, ↓reduceIte] at h
    split at h
    · cases hset : stBody.setSlot linfo.sIdx (.nextIdx linfo.sIdx) with
      | none => simp [hset] at h
      | some stNext =>
        simp only [hset, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨setSlot_fields hset, setSlot_fields hset⟩
    · cases h
  · have hijF : linfo.isIncJlt = false := Bool.eq_false_iff.mpr hij
    simp only [hijF, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : linfo.hCmp? with
    | none => simp [hc] at h
    | some cmpS =>
      simp only [hc] at h
      split at h
      · cases hset : stBody.setSlot cmpS .unk with
        | none => simp [hset] at h
        | some stCmp =>
          simp only [hset] at h
          have hfCmp := setSlot_fields hset
          cases hbB : scanMovBridge fnEntry slice 6 linfo.backOff stCmp with
          | none => simp [hbB] at h
          | some pb =>
            simp only [hbB] at h
            split at h
            · cases h
            · have hfB := symFieldsEq_trans (scanMovBridge_fields 6 _ _ _ _ hbB) hfCmp
              by_cases hex : linfo.exitBridge = true
              · simp only [hex, ↓reduceIte] at h
                cases hbE : scanMovBridge fnEntry slice 6 (linfo.latchOff + 2) stCmp with
                | none => simp [hbE] at h
                | some pe =>
                  simp only [hbE] at h
                  split at h
                  · simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    exact ⟨hfB, symFieldsEq_trans (scanMovBridge_fields 6 _ _ _ _ hbE) hfCmp⟩
                  · cases h
              · have hexF : linfo.exitBridge = false := Bool.eq_false_iff.mpr hex
                simp only [hexF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h; exact ⟨hfB, hfCmp⟩
      · cases h

end LeanQbe.T.FastInterp
