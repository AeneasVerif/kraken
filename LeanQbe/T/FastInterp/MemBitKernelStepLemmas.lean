/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemBitKernelBase
meta import Lean.Elab.Tactic

/-!
# Per-Instruction Symbolic Execution Lemmas for `MemBitKernel`

Shard 2 of the `MemBitKernel` soundness proof: pointer/indexed-4 resolution, register/arithmetic/
bitwise/memory/scan single-instruction execution lemmas, and `stepBitSym_exec`.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

private meta def isAuxMatcherName : Lean.Name → Bool
  | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn_"
  | _ => false

private meta def isStuckRec (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const (.str _ s) _ => s == "rec" || s == "casesOn" || s == "recOn"
  | _ => false

private meta def deltaHead? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let .const nm us := e.getAppFn | return none
  let some ci := (← Lean.getEnv).find? nm | return none
  if !ci.hasValue then return none
  return some ((ci.instantiateValueLevelParams! us).beta e.getAppArgs)

private meta def stepAuxMatcher? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let mut cur := e
  for _ in [:3] do
    let .const nm _ := cur.getAppFn | break
    if !isAuxMatcherName nm then break
    let some next ← deltaHead? cur | return none
    cur ← Lean.Meta.whnfCore next
  if cur == e || isStuckRec cur then return none
  return some cur

private meta def reduceMatchHead (e : Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.Meta.withConfig (fun c => { c with beta := true, zeta := false, iota := true }) do
    let mut cur := e
    if let .const nm _ := cur.getAppFn then
      if !isAuxMatcherName nm then
        if let some e1 ← deltaHead? cur then
          cur ← Lean.Meta.whnfCore e1
    for _ in [:4] do
      let some next ← stepAuxMatcher? cur | break
      cur := next
    return cur

local syntax (name := unfoldOp) "unfold_op" ("at" ident)? : tactic

@[local tactic unfoldOp]
private meta def evalUnfoldOp : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    if stx[1].isNone then
      let some (α, lhs, rhs) := (← g.getType).eq? | throwError "expected equality"
      let newTgt := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
        (← reduceMatchHead lhs) (← reduceMatchHead rhs)
      let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newTgt (← g.getTag)
      g.assign m
      Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]
    else
      let fvarId ← Lean.Elab.Tactic.getFVarId stx[1][1]
      let ty ← Lean.instantiateMVars (← fvarId.getType)
      let some (α, lhs, rhs) := ty.eq? | throwError "expected equality hypothesis"
      let newTy := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
        (← reduceMatchHead lhs) (← reduceMatchHead rhs)
      let g' ← g.replaceLocalDeclDefEq fvarId newTy
      Lean.Elab.Tactic.replaceMainGoal [g']

private theorem if_true_eq {α : Type _} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by split <;> first | rfl | exact absurd hp ‹_›

private theorem if_false_eq {α : Type _} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by split <;> first | rfl | exact absurd ‹_› hp

private theorem opt_none_ne_some {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) :
    P := by cases h

/-! ## 1. Register, Arithmetic & Bitwise Step Lemmas -/

private abbrev BitRegStepOut (P : Prog) (ns : Nat) (sIdx : Slot)
    (hi0 hi mem0 mem : ByteArray) (hmem0 : mem0.size < USize.size)
    (st' : BitSymState) (pc : USize) : Prop :=
  ∃ hi' mem', BitSteps P pc hi mem (pc + 1) hi' mem' ∧
    BitSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem'

private theorem invSlot_val {ns : Nat} {sIdx idx : Slot} {hi0 mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {v : UInt64}
    (h : BitSymValSem ns sIdx hi0 mem0 hmem0 (.inv (.slot idx)) v) : v = bGetSlotD hi0 idx := by
  unfold BitSymValSem evalInvD evalInvExpr getSlotOptD at h; exact (Option.some.inj h.2).symm

private theorem exec_bit_addM_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a b : Slot} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.addM d a b mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  unfold_op at hstep; dsimp only at hstep
  have goAdd : ∀ {sv}, a.toNat < ns → b.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv ((bGetSlotD hi a + bGetSlotD hi b) &&& mask) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hbLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1,
       bSlotOk_of_lt hnsHi haLt, bSlotOk_of_lt hnsHi hbLt⟩
      (fun _ _ hhi' => by
        dsimp only [bVmStep0, VM.stepSafeAux]
        rw [← bGetSlotD_eq (bSlotOk_of_lt hnsHi haLt) hhi',
          ← bGetSlotD_eq (bSlotOk_of_lt hnsHi hbLt) hhi'])
  have doPtr : ∀ (s1 s2 : Slot) (eB : InvExpr) (w : MemWidth) (idx : Slot) (off? : Option InvExpr)
      (off32 : Bool), mask = 0xffffffffffffffff → st.slots.getD s1.toNat .unk = .inv eB →
      st.slots.getD s2.toNat .unk = .byteOff w idx off? off32 →
      (s1 = a ∧ s2 = b ∨ s1 = b ∧ s2 = a) →
      st.setSlot d (.ptrAddr w idx { base := eB, off? := off?, off32 := off32, disp := 0 }) =
        some st' → BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun s1 s2 eB w idx off? off32 hmEq h1 h2 hor hset => by
      have h1L : s1.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [h1]; intro h; cases h)
      have h2L : s2.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [h2]; intro h; cases h)
      have hS1 := hinv.sem s1 h1L; rw [h1] at hS1; have hS2 := hinv.sem s2 h2L; rw [h2] at hS2
      have hab : a.toNat < ns ∧ b.toNat < ns ∧
          bGetSlotD hi a + bGetSlotD hi b = bGetSlotD hi s1 + bGetSlotD hi s2 := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1L, h2L, rfl⟩
        · exact ⟨h2L, h1L, UInt64.add_comm ..⟩
      refine goAdd hab.1 hab.2.1 hset ?_; rw [hmEq, u64_and_all1, hab.2.2]
      cases off? with
      | none =>
        exact ⟨hS2.1, ⟨hS1.1, fun _ h => by cases h⟩, by
          unfold evalBitAddrD evalBitAddr; dsimp only; rw [hS1.2, hS2.2]; simp⟩
      | some eO =>
        obtain ⟨hidxL, heO, o, hoE, hv2⟩ := hS2
        exact ⟨hidxL, ⟨hS1.1, fun _ h => by cases h; exact heO⟩, by
          unfold evalBitAddrD evalBitAddr; dsimp only; rw [hS1.2, hoE, hv2]; simp⟩
  have doOffArm : ∀ (s1 s2 : Slot) (eO : InvExpr) (sI : Slot) (off32 : Bool),
      mask = (if off32 then 0xffffffff else 0xffffffffffffffff) →
      st.slots.getD s1.toNat .unk = .inv eO → st.slots.getD s2.toNat .unk = .inv (.slot sI) →
      (s1 = a ∧ s2 = b ∨ s1 = b ∧ s2 = a) →
      (if (sI == sIdx && eO != .slot sIdx) = true
        then st.setSlot d (.offIdx sIdx (some eO) off32) else none) = some st' →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun s1 s2 eO sI off32 hmEq h1 h2 hor hs => by
      by_cases hc : (sI == sIdx && eO != .slot sIdx) = true; rotate_left; simp [hc] at hs
      simp only [hc, ↓reduceIte] at hs
      have hsi : sI = sIdx := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc).1; subst sI
      have h1L : s1.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [h1]; intro h; cases h)
      have h2L : s2.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [h2]; intro h; cases h)
      have hS1 := hinv.sem s1 h1L; rw [h1] at hS1; have hS2 := hinv.sem s2 h2L; rw [h2] at hS2
      have hv2 : bGetSlotD hi s2 = bGetSlotD hi0 sIdx := invSlot_val hS2
      have hab : a.toNat < ns ∧ b.toNat < ns ∧
          bGetSlotD hi a + bGetSlotD hi b = bGetSlotD hi s1 + bGetSlotD hi0 sIdx := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1L, h2L, by rw [hv2]⟩
        · exact ⟨h2L, h1L, by rw [UInt64.add_comm, hv2]⟩
      refine goAdd hab.1 hab.2.1 hs ⟨hS2.1, hS1.1, bGetSlotD hi s1, hS1.2, ?_⟩
      rw [hab.2.2, hmEq]; cases off32 <;> simp [u64_and_all1]
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · rw [if_true_eq hm64] at hstep; have hmEq := beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk <;>
      (rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
    · rename_i eA
      cases hvb : st.slots.getD b.toNat .unk <;>
        (rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      · rename_i eB
        cases eB with
        | slot sB =>
          unfold_op at hstep
          exact doOffArm a b eA sB false hmEq hva hvb (Or.inl ⟨rfl, rfl⟩) hstep
        | _ =>
          cases eA <;> unfold_op at hstep <;> try (cases hstep; done)
          rename_i sA
          exact doOffArm b a _ sA false hmEq hvb hva (Or.inr ⟨rfl, rfl⟩) hstep
      · rename_i w idx off? off32
        exact doPtr a b eA w idx off? off32 hmEq hva hvb (Or.inl ⟨rfl, rfl⟩) hstep
    · rename_i w idx off? off32
      cases hvb : st.slots.getD b.toNat .unk <;>
        (rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      rename_i eB
      exact doPtr b a eB w idx off? off32 hmEq hvb hva (Or.inr ⟨rfl, rfl⟩) hstep
  · rw [if_false_eq hm64] at hstep
    by_cases hm32 : (mask == 0xffffffff) = true; rotate_left
    · rw [if_false_eq hm32] at hstep; cases hstep
    rw [if_true_eq hm32] at hstep; have hmEq := beq_iff_eq.mp hm32
    cases hva : st.slots.getD a.toNat .unk <;>
      (rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
    rename_i eA
    cases hvb : st.slots.getD b.toNat .unk <;>
      (rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
    rename_i eB
    cases eB with
    | slot sB =>
      unfold_op at hstep
      exact doOffArm a b eA sB true hmEq hva hvb (Or.inl ⟨rfl, rfl⟩) hstep
    | _ =>
      cases eA <;> unfold_op at hstep <;> try (cases hstep; done)
      rename_i sA
      exact doOffArm b a _ sA true hmEq hvb hva (Or.inr ⟨rfl, rfl⟩) hstep

private theorem exec_bit_addI_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addI d a imm mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.addI d a imm mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  unfold_op at hstep
  have goAI : ∀ {sv}, a.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv ((bGetSlotD hi a + imm) &&& mask) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, bSlotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [bVmStep0, VM.stepSafeAux]
        rw [← bGetSlotD_eq (bSlotOk_of_lt hnsHi haLt) hhi'])
  have goInvAddI : ∀ {e}, st.slots.getD a.toNat .unk = .inv e →
      (match e with
       | .slot idx => if idx != sIdx then st.setSlot d (.inv (.addI (.slot idx) imm mask)) else none
       | _ => st.setSlot d (.inv (.addI e imm mask))) = some st' →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun {e} hv hs => by
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    cases e with
    | slot idx =>
      by_cases hne : (idx != sIdx) = true; rotate_left; simp [hne] at hs
      simp only [hne, ↓reduceIte] at hs; exact goAI haLt hs ⟨hA.1, evalInvD_addI hA.2⟩
    | _ => exact goAI haLt hs ⟨hA.1, evalInvD_addI hA.2⟩
  by_cases hinc : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
  · rw [if_true_eq hinc] at hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hinc; obtain ⟨rfl, hm⟩ := hinc
    cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
    case inv e =>
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      cases e <;> unfold_op at hstep
      case slot idx =>
        by_cases hiq : (idx == sIdx) = true
        · rw [if_true_eq hiq] at hstep
          have hvA : bGetSlotD hi a = bGetSlotD hi0 idx := by
            unfold BitSymValSem evalInvD evalInvExpr getSlotOptD at hA
            exact (Option.some.inj hA.2).symm
          have hstepEq : (bGetSlotD hi0 idx + 1) &&& mask =
              stepMemIdx (mask == 0xffffffff) (bGetSlotD hi0 idx) := by
            rcases hm with rfl | rfl; · unfold stepMemIdx; rw [u64_and_all1]; rfl
            · rfl
          exact goAI haLt hstep ⟨hA.1, by rw [hvA, hstepEq]⟩
        · rw [if_false_eq hiq] at hstep
          exact goAI haLt hstep ⟨hA.1, evalInvD_addI hA.2⟩
      all_goals exact goAI haLt hstep ⟨hA.1, evalInvD_addI hA.2⟩
    all_goals cases hstep
  · rw [if_false_eq hinc] at hstep
    by_cases hm64 : (mask == 0xffffffffffffffff) = true
    · rw [if_true_eq hm64] at hstep; have hmEq := beq_iff_eq.mp hm64
      cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
      case ptrAddr w idx addr =>
        have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
        have hA := hinv.sem a haLt; rw [hv] at hA
        refine goAI haLt hstep ⟨hA.1, hA.2.1, ?_⟩
        rw [hmEq, u64_and_all1]; exact evalBitAddrD_add_disp hA.2.2
      case inv e => exact goInvAddI hv (by cases e <;> unfold_op at hstep <;> exact hstep)
      all_goals cases hstep
    · rw [if_false_eq hm64] at hstep
      cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
      case inv e => exact goInvAddI hv (by cases e <;> unfold_op at hstep <;> exact hstep)
      all_goals cases hstep

private theorem exec_bit_mulI_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .mulI d a imm mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.mulI d a imm mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  unfold_op at hstep
  have goMul : ∀ {sv}, a.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv ((bGetSlotD hi a * imm) &&& mask) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, bSlotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [bVmStep0, VM.stepSafeAux]
        rw [← bGetSlotD_eq (bSlotOk_of_lt hnsHi haLt) hhi'])
  by_cases hscale : (mask == 0xffffffffffffffff && (imm == 4 || imm == 8)) = true
  · rw [if_true_eq hscale] at hstep
    dsimp only at hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hscale
    obtain ⟨rfl, himm⟩ := hscale
    let w : MemWidth := if imm == 4 then .w4 else .w8
    have hmulSh : ∀ x : UInt64, (x * imm) &&& 0xffffffffffffffff = x <<< w.shift.toUInt64 := by
      intro x; rw [u64_and_all1]; rcases himm with rfl | rfl
      · exact u64_mul4_eq_shl2 x
      · exact u64_mul8_eq_shl3 x
    cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
    case inv e =>
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      cases e <;> unfold_op at hstep
      case slot idx =>
        by_cases hiq : (idx == sIdx) = true
        · rw [if_true_eq hiq] at hstep
          exact goMul haLt hstep ⟨hA.1, by rw [hmulSh, invSlot_val hA]⟩
        · rw [if_false_eq hiq] at hstep
          exact goMul haLt hstep ⟨hA.1, evalInvD_mulI hA.2⟩
      all_goals exact goMul haLt hstep ⟨hA.1, evalInvD_mulI hA.2⟩
    case offIdx idx off? off32 =>
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      exact goMul haLt hstep (by
        rw [hmulSh]; cases off? with
        | none => exact ⟨hA.1, by rw [hA.2]⟩
        | some _ => obtain ⟨h1, h2, o, h3, h4⟩ := hA; exact ⟨h1, h2, o, h3, by rw [h4]⟩)
    all_goals cases hstep
  · rw [if_false_eq hscale] at hstep
    cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
    case inv e =>
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      cases e <;> unfold_op at hstep
      case slot idx =>
        by_cases hne : (idx != sIdx) = true; rotate_left
        · rw [if_false_eq hne] at hstep; cases hstep
        rw [if_true_eq hne] at hstep; exact goMul haLt hstep ⟨hA.1, evalInvD_mulI hA.2⟩
      all_goals exact goMul haLt hstep ⟨hA.1, evalInvD_mulI hA.2⟩
    all_goals cases hstep

private theorem exec_bit_trunc_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .trunc d a mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.trunc d a mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have goTr : ∀ {sv}, a.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv (bGetSlotD hi a &&& mask) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, bSlotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [bVmStep0, VM.stepSafeAux]
        rw [← bGetSlotD_eq (bSlotOk_of_lt hnsHi haLt) hhi'])
  unfold_op at hstep
  cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
  case loaded w src =>
    by_cases hm : (mask == w.loadMask) = true; rotate_left
    · rw [if_false_eq hm] at hstep; cases hstep
    rw [if_true_eq hm] at hstep; have hmEq := beq_iff_eq.mp hm
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA; obtain ⟨aS, hAE, hfitA, hvA⟩ := hA
    exact goTr haLt hstep ⟨aS, hAE, hfitA, by rw [hvA, hmEq, loadWidthBA_mask]⟩
  case bitUnaryVal w bop src m =>
    cases w <;> unfold_op at hstep
    case w8 =>
      by_cases hm : (mask == 0xffffffffffffffff) = true; rotate_left
      · rw [if_false_eq hm] at hstep; cases hstep
      rw [if_true_eq hm] at hstep; have hmEq := beq_iff_eq.mp hm
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA; obtain ⟨aS, mV, hAE, hmE, hfitA, hvA⟩ := hA
      exact goTr haLt hstep ⟨aS, mV, hAE, hmE, hfitA, by rw [hmEq, u64_and_all1, hvA]⟩
    all_goals cases hstep
  case bitBinaryVal w bop sA sB =>
    by_cases hm : (mask == w.loadMask) = true; rotate_left
    · rw [if_false_eq hm] at hstep; cases hstep
    rw [if_true_eq hm] at hstep; have hmEq := beq_iff_eq.mp hm
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA; obtain ⟨aA, aB, hAE, hBE, hfitA, hfitB, hvA⟩ := hA
    have hmaskOp : evalBitOp bop (loadWidthBA w mem0 aA.toUSize hfitA hmem0)
        (loadWidthBA w mem0 aB.toUSize hfitB hmem0) &&& w.loadMask =
        evalBitOp bop (loadWidthBA w mem0 aA.toUSize hfitA hmem0)
          (loadWidthBA w mem0 aB.toUSize hfitB hmem0) := by
      have h1 := loadWidthBA_mask hfitA hmem0; have h2 := loadWidthBA_mask hfitB hmem0
      cases bop <;> dsimp only [evalBitOp] <;> apply UInt64.toNat.inj <;>
        simp only [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_xor] <;>
        apply Nat.eq_of_testBit_eq <;> intro bit <;>
        have t1 := congrArg (fun x => x.toNat.testBit bit) h1 <;>
        have t2 := congrArg (fun x => x.toNat.testBit bit) h2 <;>
        simp only [UInt64.toNat_and, Nat.testBit_and] at t1 t2 <;>
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
        cases hmb : w.loadMask.toNat.testBit bit <;> rw [hmb] at t1 t2 <;>
          simp only [Bool.and_false, Bool.and_true] at t1 t2 ⊢ <;> simp_all
    exact goTr haLt hstep ⟨aA, aB, hAE, hBE, hfitA, hfitB, by rw [hvA, hmEq, hmaskOp]⟩
  all_goals cases hstep

private theorem exec_bit_shlI_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {amt : UInt8} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .shlI d a amt mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.shlI d a amt mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  unfold_op at hstep
  by_cases hm : (mask == 0xffffffffffffffff) = true; rotate_left
  · rw [if_false_eq hm] at hstep; cases hstep
  rw [if_true_eq hm] at hstep; dsimp only at hstep; have hmEq := beq_iff_eq.mp hm
  have hwCases : ∃ w : MemWidth, amt = w.shift ∧
      (match st.slots.getD a.toNat .unk with
       | .inv (.slot idx) =>
         if idx == sIdx then st.setSlot d (.byteOff w idx none false) else none
       | .offIdx idx off? off32 => st.setSlot d (.byteOff w idx off? off32)
       | _ => none) = some st' := by
    by_cases h2 : (amt == 2) = true
    · rw [if_true_eq h2] at hstep; unfold_op at hstep; exact ⟨.w4, beq_iff_eq.mp h2, hstep⟩
    · rw [if_false_eq h2] at hstep
      by_cases h3 : (amt == 3) = true
      · rw [if_true_eq h3] at hstep; unfold_op at hstep
        exact ⟨.w8, beq_iff_eq.mp h3, hstep⟩
      · rw [if_false_eq h3] at hstep; cases hstep
  obtain ⟨w, rfl, hinner⟩ := hwCases
  have goShl : ∀ {sv}, a.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv (bGetSlotD hi a <<< w.shift.toUInt64) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hset hsem =>
    bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, bSlotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [bVmStep0, VM.stepSafeAux]
        rw [← bGetSlotD_eq (bSlotOk_of_lt hnsHi haLt) hhi', hmEq, u64_and_all1])
  cases hv : st.slots.getD a.toNat .unk <;> simp only [hv] at hinner
  case inv e =>
    cases e <;> simp only at hinner
    case slot idx =>
      by_cases hiq : (idx == sIdx) = true; rotate_left; simp [hiq] at hinner
      simp only [hiq, ↓reduceIte] at hinner
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      exact goShl haLt hinner ⟨hA.1, by rw [invSlot_val hA]⟩
    all_goals cases hinner
  case offIdx idx off? off32 =>
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    exact goShl haLt hinner (by
      cases off? with
      | none => exact ⟨hA.1, by rw [hA.2]⟩
      | some _ => obtain ⟨h1, h2, o, h3, h4⟩ := hA; exact ⟨h1, h2, o, h3, by rw [h4]⟩)
  all_goals cases hinner

private theorem exec_bit_subI_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .subI d a imm mask)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st (.subI d a imm mask) = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  unfold_op at hstep
  cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
  case inv e =>
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hv] at hA
    have goSub : st.setSlot d (.inv (.subI e imm mask)) = some st' →
        BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun hset =>
      bitSymInv_reg_step (v := (bGetSlotD hi a - imm) &&& mask) hns hhi0 hpc hcode rfl hinv hset
        ⟨hA.1, evalInvD_subI hA.2⟩
        ⟨bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1, bSlotOk_of_lt hnsHi haLt⟩
        (fun _ _ hhi' => by
          dsimp only [bVmStep0, VM.stepSafeAux]
          rw [← bGetSlotD_eq (bSlotOk_of_lt hnsHi haLt) hhi'])
    cases e <;> unfold_op at hstep
    case slot idx =>
      by_cases hne : (idx != sIdx) = true; rotate_left
      · rw [if_false_eq hne] at hstep; cases hstep
      rw [if_true_eq hne] at hstep; exact goSub hstep
    all_goals exact goSub hstep
  all_goals cases hstep

private theorem exec_bit_binop_step {P : Prog} {ns : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {bop : BitOp} {d a b : Slot} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinsEq : ins = (match bop with
      | .and => .and d a b | .or => .or d a b | .xor => .xor d a b))
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hb : stepBitBinOp bop st d a b = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  unfold stepBitBinOp at hb; split at hb; · cases hb
  dsimp only at hb
  have hcr : isCallOrRet ins = false := by subst hinsEq; cases bop <;> rfl
  have goBin : ∀ {sv}, a.toNat < ns → b.toNat < ns → st.setSlot d sv = some st' →
      BitSymValSem ns sIdx hi0 mem0 hmem0 sv (evalBitOp bop (bGetSlotD hi a) (bGetSlotD hi b)) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun haLt hbLt hset hsem => by
    have hd := bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hset).1
    subst hinsEq
    obtain ⟨hins', haux'⟩ := mkBitOp_vm (P := P) (pc := pc) (bop := bop)
      hd (bSlotOk_of_lt hnsHi haLt) (bSlotOk_of_lt hnsHi hbLt) hmem hhi
    exact bitSymInv_reg_step hns hhi0 hpc hcode hcr hinv hset hsem hins' (fun _ _ _ => haux')
  cases hva : st.slots.getD a.toNat .unk <;> cases hvb : st.slots.getD b.toNat .unk <;>
    simp only [hva, hvb] at hb
  case loaded.inv w src mask =>
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hva]; intro h; cases h)
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hvb]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    obtain ⟨addrA, haEv, hfitA, hvA⟩ := hA
    exact goBin haLt hbLt hb ⟨addrA, bGetSlotD hi b, haEv, hB.2, hfitA, by rw [hvA]⟩
  case inv.loaded mask w src =>
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hva]; intro h; cases h)
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hvb]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    obtain ⟨addrB, hbEv, hfitB, hvB⟩ := hB
    exact goBin haLt hbLt hb ⟨addrB, bGetSlotD hi a, hbEv, hA.2, hfitB, by rw [hvB, evalBitOp_comm]⟩
  case loaded.loaded wA srcA wB srcB =>
    by_cases hw : (wA == wB) = true; rotate_left; simp [hw] at hb
    simp only [hw, ↓reduceIte] at hb; cases memWidth_eq_of_beq hw
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hva]; intro h; cases h)
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hvb]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    obtain ⟨aA, hAE, hfitA, hvA⟩ := hA; obtain ⟨aB, hBE, hfitB, hvB⟩ := hB
    exact goBin haLt hbLt hb ⟨aA, aB, hAE, hBE, hfitA, hfitB, by rw [hvA, hvB]⟩
  all_goals cases hb

private theorem exec_bit_immop_step {P : Prog} {ns : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {bop : BitOp} {d a : Slot} {imm : UInt64} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinsEq : ins = (match bop with
      | .and => .andI d a imm | .or => .orI d a imm | .xor => .xorI d a imm))
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hb : stepBitImmOp bop st d a imm = some st') :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  unfold_op at hb; split at hb; · cases hb
  cases hva : st.slots.getD a.toNat .unk <;> (rw [hva] at hb; unfold_op at hb)
  case loaded w src =>
    have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hva]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; obtain ⟨aS, hAE, hfitA, hvA⟩ := hA
    have hd := bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hb).1
    have ha := bSlotOk_of_lt hnsHi haLt; subst hinsEq
    cases bop <;>
      exact bitSymInv_reg_step (v := evalBitOp _ (bGetSlotD hi a) imm)
        hns hhi0 hpc hcode rfl hinv hb ⟨aS, imm, hAE, rfl, hfitA, by rw [hvA]⟩ ⟨hd, ha⟩
        (fun _ _ hhi' => by
          dsimp only [bVmStep0, VM.stepSafeAux, evalBitOp]; rw [← bGetSlotD_eq ha hhi'])
  all_goals cases hb

/-! ## 3. Memory Load & Store Step Lemmas -/

private def mkLdPtrInstr (w : MemWidth) (d a : Slot) (mask : UInt64) : Instr :=
  match w with | .w4 => .ld4 d a mask | _ => .ld8 d a mask

private theorem exec_bit_mkLdPtr {P : Prog} {hi mem : ByteArray}
    {hmem : mem.size < USize.size} {hhi : hi.size < USize.size} {pc : USize}
    {w : MemWidth} {d a : Slot} {mask aVal : UInt64} {ins : Instr}
    (hw : w = .w4 ∨ w = .w8) (hinsEq : ins = mkLdPtrInstr w d a mask)
    (haEq : bGetSlotD hi a = aVal) (hfit : aVal.toUSize.toNat + w.bytes ≤ mem.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
      bVmStep0 P pc hi mem hmem hhi ins hins =
        .next (pc + 1) (Frame.set hi d
          (loadWidthBA w mem aVal.toUSize hfit hmem &&& mask) hd hhi) mem ⟨[], [], 0, 0⟩ := by
  have ha' : (Frame.get hi a ha hhi).toUSize = aVal.toUSize :=
    congrArg UInt64.toUSize ((bGetSlotD_eq ha hhi).symm.trans haEq)
  rcases hw with rfl | rfl <;> subst hinsEq <;> dsimp only [mkLdPtrInstr]
  · refine ⟨⟨hd, ha, fun _ _ => memWidth_w4_fit ha' hfit⟩, ?_⟩
    dsimp only [bVmStep0, VM.stepSafeAux, loadWidthBA]
    rw [bLd4_off_congr _ (memWidth_w4_fit rfl hfit) ha']
  · refine ⟨⟨hd, ha, fun _ _ => memWidth_w8_fit ha' hfit⟩, ?_⟩
    dsimp only [bVmStep0, VM.stepSafeAux, loadWidthBA]
    rw [bLd8_off_congr _ (memWidth_w8_fit rfl hfit) ha']

private theorem exec_bit_ld_ptr_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st ins = some st')
    (hinvLdOk : ∀ sP disp, (sP, disp) ∈ st'.invLoads →
      (evalInvD hi0 mem0 hmem0 (.load8 sP disp)).isSome = true)
    (helemLdOk : ∀ wL srcL a, (wL, srcL) ∈ st'.elemLoads →
      evalBitAddrD wL srcL hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem0.size)
    (hld : (∃ d a m, ins = .ld4 d a m) ∨ (∃ d a m, ins = .ld8 d a m)) :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have doElemPtr : ∀ {w d a} {mask : UInt64} {addr} (hw : w = .w4 ∨ w = .w8),
      mask = w.loadMask → ins = mkLdPtrInstr w d a mask →
      st.stored = false → resolveBitPtr? w (st.slots.getD a.toNat .unk) = some (sIdx, addr) →
      ({ st with elemLoads := (w, addr) :: st.elemLoads }).setSlot d (.loaded w addr) = some st' →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun {w d a mask addr} hw hmask hinsEq hstF hr hs => by
    have haLt : a.toNat < ns :=
      hinv.slotsSz ▸ bitSymVal_lt_ns (fun hu => by rw [hu] at hr; cases hr)
    have hsemA := resolveBitPtr?_sem hr (hinv.sem a haLt)
    have hsp := bitSetSlot_props (st := { st with elemLoads := (w, addr) :: st.elemLoads }) hszSt hs
    have hmemL : (w, addr) ∈ st'.elemLoads := by rw [hsp.2.2.2.2.2.2.1]; exact List.mem_cons_self
    have hfit0 : (bGetSlotD hi a).toUSize.toNat + w.bytes ≤ mem0.size :=
      helemLdOk w addr (bGetSlotD hi a) hmemL hsemA.2.2
    have hmEq : mem = mem0 := hinv.memInv.1 hstF
    obtain ⟨hins', haux'⟩ := exec_bit_mkLdPtr (hmem := hmem) (hhi := hhi) (pc := pc)
      (aVal := bGetSlotD hi a) hw hinsEq rfl (hmEq ▸ hfit0) (bSlotOk_of_lt hnsHi hsp.1)
      (bSlotOk_of_lt hnsHi haLt)
    have hvEq : loadWidthBA w mem (bGetSlotD hi a).toUSize (hmEq ▸ hfit0) hmem &&& mask =
        loadWidthBA w mem0 (bGetSlotD hi a).toUSize hfit0 hmem0 := by
      subst hmEq hmask; exact loadWidthBA_mask hfit0 hmem0
    have hcr : isCallOrRet ins = false := by subst hinsEq; rcases hw with rfl | rfl <;> rfl
    exact bitSymInv_reg_step hns hhi0 hpc hcode hcr hinv hs
      ⟨bGetSlotD hi a, hsemA.2.2, hfit0, hvEq⟩ hins' (fun _ _ _ => haux')
  rcases hld with ⟨d, a, mask, rfl⟩ | ⟨d, a, mask, rfl⟩
  · unfold_op at hstep
    by_cases hc : (!st.stored && !st.scanned && mask == 0xffffffff) = true
    rotate_left; · rw [if_false_eq hc] at hstep; cases hstep
    rw [if_true_eq hc] at hstep
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc; obtain ⟨⟨hstF, _⟩, rfl⟩ := hc
    cases hr : resolveBitPtr? .w4 (st.slots.getD a.toNat .unk) <;>
      (rw [hr] at hstep; unfold_op at hstep)
    case some p =>
      rcases p with ⟨idx, addr⟩
      unfold_op at hstep; dsimp only at hstep
      by_cases hiq : (idx == sIdx) = true; rotate_left
      · rw [dite_eq_right_of_eq_false (eq_false hiq)] at hstep; cases hstep
      rw [dite_eq_left_of_eq_true (eq_true hiq)] at hstep; cases beq_iff_eq.mp hiq
      exact doElemPtr (Or.inl rfl) rfl rfl hstF hr hstep
    case none => cases hstep
  · unfold_op at hstep
    by_cases hc : (!st.stored && !st.scanned && mask == 0xffffffffffffffff) = true
    rotate_left; · rw [if_false_eq hc] at hstep; cases hstep
    rw [if_true_eq hc] at hstep
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc; obtain ⟨⟨hstF, _⟩, rfl⟩ := hc
    have hmEq : mem = mem0 := hinv.memInv.1 hstF
    cases hr : resolveBitPtr? .w8 (st.slots.getD a.toNat .unk) <;>
      (rw [hr] at hstep; unfold_op at hstep)
    case some p =>
      rcases p with ⟨idx, addr⟩
      unfold_op at hstep; dsimp only at hstep
      by_cases hiq : (idx == sIdx) = true; rotate_left
      · rw [dite_eq_right_of_eq_false (eq_false hiq)] at hstep; cases hstep
      rw [dite_eq_left_of_eq_true (eq_true hiq)] at hstep; cases beq_iff_eq.mp hiq
      exact doElemPtr (Or.inr rfl) rfl rfl hstF hr hstep
    case none =>
      cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
      case inv e =>
        cases e <;> unfold_op at hstep
        case slot sPtr =>
          by_cases hne : (sPtr != sIdx) = true; rotate_left
          · rw [if_false_eq hne] at hstep; cases hstep
          rw [if_true_eq hne] at hstep
          have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
          have hA := hinv.sem a haLt; rw [hv] at hA
          have hvA : bGetSlotD hi a = bGetSlotD hi0 sPtr := invSlot_val hA
          have hsp := bitSetSlot_props (st := { st with invLoads := (sPtr, 0) :: st.invLoads })
            hszSt hstep
          have hisSome := hinvLdOk sPtr 0 (by rw [hsp.2.2.2.2.2.2.2.1]; exact List.mem_cons_self)
          cases hEv : evalInvD hi0 mem0 hmem0 (.load8 sPtr 0) with
          | none => simp [hEv] at hisSome
          | some vLd =>
            obtain ⟨bV, hbG, hfitL, hvLdEq⟩ := evalInvExpr_load8_fit hEv
            cases (Option.some.inj hbG).symm
            have hadd0 : bGetSlotD hi0 sPtr + 0 = bGetSlotD hi0 sPtr := by simp
            have hfit0 : (bGetSlotD hi a).toUSize.toNat + MemWidth.w8.bytes ≤ mem0.size := by
              rw [hvA]; rw [hadd0] at hfitL; change _ + 8 ≤ _; omega
            obtain ⟨hins', haux'⟩ := exec_bit_mkLdPtr (hmem := hmem) (hhi := hhi) (pc := pc)
              (w := .w8) (aVal := bGetSlotD hi a) (Or.inr rfl) rfl rfl (hmEq ▸ hfit0)
              (bSlotOk_of_lt hnsHi hsp.1) (bSlotOk_of_lt hnsHi haLt)
            have hvEq : loadWidthBA .w8 mem (bGetSlotD hi a).toUSize (hmEq ▸ hfit0) hmem &&&
                0xffffffffffffffff = vLd := by
              subst hmEq; rw [u64_and_all1, hvLdEq]; unfold loadWidthBA
              exact bLd8_off_congr _ hfitL (congrArg UInt64.toUSize (hvA.trans hadd0.symm))
            exact bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep
              ⟨hA.1, by rw [hvEq]; exact hEv⟩ hins' (fun _ _ _ => haux')
        all_goals cases hstep
      all_goals cases hstep

private theorem exec_bit_ld_idx_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st ins = some st')
    (hinvLdOk : ∀ sP disp, (sP, disp) ∈ st'.invLoads →
      (evalInvD hi0 mem0 hmem0 (.load8 sP disp)).isSome = true)
    (helemLdOk : ∀ wL srcL a, (wL, srcL) ∈ st'.elemLoads →
      evalBitAddrD wL srcL hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem0.size)
    (hld : (∃ d b i disp m, ins = .ld4x d b i disp m) ∨
           (∃ d b disp m, ins = .ld8d d b disp m)) :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  rcases hld with ⟨d, b, i, disp, mask, rfl⟩ | ⟨d, b, disp, mask, rfl⟩
  · unfold_op at hstep
    by_cases hc : (!st.stored && !st.scanned && mask == 0xffffffff) = true
    rotate_left; · rw [if_false_eq hc] at hstep; cases hstep
    rw [if_true_eq hc] at hstep
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc; obtain ⟨⟨hstF, _⟩, rfl⟩ := hc
    have hmEq : mem = mem0 := hinv.memInv.1 hstF
    cases hr : resolveBitIndexed4? st b i disp <;> (rw [hr] at hstep; unfold_op at hstep)
    case some p =>
      rcases p with ⟨idx, addr⟩
      unfold_op at hstep; dsimp only at hstep
      by_cases hiq : (idx == sIdx) = true; rotate_left
      · rw [dite_eq_right_of_eq_false (eq_false hiq)] at hstep; cases hstep
      rw [dite_eq_left_of_eq_true (eq_true hiq)] at hstep; cases beq_iff_eq.mp hiq
      obtain ⟨hbLt, hiLt, _, _, hAE⟩ := resolveBitIndexed4?_sem hinv hr
      have hsp := bitSetSlot_props (st := { st with elemLoads := (.w4, addr) :: st.elemLoads })
        hszSt hstep
      let aVal := bGetSlotD hi b + (bGetSlotD hi i <<< 2) + disp
      have hfit0 : aVal.toUSize.toNat + MemWidth.w4.bytes ≤ mem0.size :=
        helemLdOk .w4 addr aVal (by rw [hsp.2.2.2.2.2.2.1]; exact List.mem_cons_self) hAE
      have hb := bSlotOk_of_lt hnsHi hbLt; have hi' := bSlotOk_of_lt hnsHi hiLt
      have haEq : (Frame.get hi b hb hhi + (Frame.get hi i hi' hhi <<< 2) + disp).toUSize =
          aVal.toUSize :=
        congrArg UInt64.toUSize (by rw [← bGetSlotD_eq hb hhi, ← bGetSlotD_eq hi' hhi])
      refine bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep ⟨aVal, hAE, hfit0, rfl⟩
        ⟨bSlotOk_of_lt hnsHi hsp.1, hb, hi', fun _ _ _ => memWidth_w4_fit haEq (hmEq ▸ hfit0)⟩
        (fun _ _ _ => ?_)
      dsimp only [bVmStep0, VM.stepSafeAux, loadWidthBA]; subst hmEq
      rw [bLd4_off_congr _ (memWidth_w4_fit rfl hfit0) haEq]
      have hm := loadWidthBA_mask hfit0 hmem0
      dsimp only [loadWidthBA, MemWidth.loadMask] at hm; rw [hm]
    case none => cases hstep
  · unfold_op at hstep
    by_cases hc : (!st.stored && !st.scanned && mask == 0xffffffffffffffff) = true
    rotate_left; · rw [if_false_eq hc] at hstep; cases hstep
    rw [if_true_eq hc] at hstep
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc; obtain ⟨⟨hstF, _⟩, rfl⟩ := hc
    have hmEq : mem = mem0 := hinv.memInv.1 hstF
    cases hr : resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) <;>
      (rw [hr] at hstep; unfold_op at hstep)
    case some p =>
      rcases p with ⟨idx, addr⟩
      unfold_op at hstep; dsimp only at hstep
      by_cases hiq : (idx == sIdx) = true; rotate_left
      · rw [dite_eq_right_of_eq_false (eq_false hiq)] at hstep; cases hstep
      rw [dite_eq_left_of_eq_true (eq_true hiq)] at hstep; cases beq_iff_eq.mp hiq
      have hbLt : b.toNat < ns :=
        hinv.slotsSz ▸ bitSymVal_lt_ns (fun hu => by rw [hu] at hr; cases hr)
      have hsemB := resolveBitPtr?_sem hr (hinv.sem b hbLt)
      let addr' := { addr with disp := addr.disp + disp }
      have hAE' : evalBitAddrD .w8 addr' hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) =
          some (bGetSlotD hi b + disp) := evalBitAddrD_add_disp hsemB.2.2
      have hsp := bitSetSlot_props (st := { st with elemLoads := (.w8, addr') :: st.elemLoads })
        hszSt hstep
      let aVal := bGetSlotD hi b + disp
      have hfit0 : aVal.toUSize.toNat + MemWidth.w8.bytes ≤ mem0.size :=
        helemLdOk .w8 addr' aVal (by rw [hsp.2.2.2.2.2.2.1]; exact List.mem_cons_self) hAE'
      have hb := bSlotOk_of_lt hnsHi hbLt
      have haEq : (Frame.get hi b hb hhi + disp).toUSize = aVal.toUSize :=
        congrArg UInt64.toUSize (by rw [← bGetSlotD_eq hb hhi])
      refine bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep ⟨aVal, hAE', hfit0, rfl⟩
        ⟨bSlotOk_of_lt hnsHi hsp.1, hb, fun _ _ => memWidth_w8_fit haEq (hmEq ▸ hfit0)⟩
        (fun _ _ _ => ?_)
      dsimp only [bVmStep0, VM.stepSafeAux, loadWidthBA]; subst hmEq
      rw [bLd8_off_congr _ (memWidth_w8_fit rfl hfit0) haEq, u64_and_all1]
    case none =>
      cases hv : st.slots.getD b.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
      case inv e =>
        cases e <;> unfold_op at hstep
        case slot sPtr =>
          by_cases hne : (sPtr != sIdx) = true; rotate_left
          · rw [if_false_eq hne] at hstep; cases hstep
          rw [if_true_eq hne] at hstep
          have hbLt : b.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
          have hB := hinv.sem b hbLt; rw [hv] at hB
          have hvB : bGetSlotD hi b = bGetSlotD hi0 sPtr := invSlot_val hB
          have hsp := bitSetSlot_props (st := { st with invLoads := (sPtr, disp) :: st.invLoads })
            hszSt hstep
          have hisSome := hinvLdOk sPtr disp (by rw [hsp.2.2.2.2.2.2.2.1]; exact List.mem_cons_self)
          cases hEv : evalInvD hi0 mem0 hmem0 (.load8 sPtr disp) with
          | none => simp [hEv] at hisSome
          | some vLd =>
            obtain ⟨bV, hbG, hfitL, hvLdEq⟩ := evalInvExpr_load8_fit hEv
            cases (Option.some.inj hbG).symm
            have hb := bSlotOk_of_lt hnsHi hbLt
            have haEq : (Frame.get hi b hb hhi + disp).toUSize =
                (bGetSlotD hi0 sPtr + disp).toUSize :=
              congrArg UInt64.toUSize (by rw [← bGetSlotD_eq hb hhi, hvB])
            refine bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep ⟨hB.1, hEv⟩
              ⟨bSlotOk_of_lt hnsHi hsp.1, hb, fun _ _ => by rw [haEq, hmEq]; exact hfitL⟩
              (fun _ _ _ => ?_)
            dsimp only [bVmStep0, VM.stepSafeAux]; subst hmEq
            rw [bLd8_off_congr _ hfitL haEq, u64_and_all1, ← hvLdEq]
        all_goals cases hstep
      all_goals cases hstep

private theorem exec_bit_doStore {P : Prog} {ns : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    {w : MemWidth} {dstIdx : Slot} {dstAddr : BitAddrSpec} {vSlot : Slot} {aVal : UInt64}
    (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hdstOk : ∀ w dst op a, st.stored = false → st'.stored = true →
      st'.width? = some w → st'.dstAddr? = some dst → st'.op? = some op →
      evalBitAddrD w dst hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem0.size)
    (haEv : evalBitAddrD w dstAddr hi0 mem0 hmem0 (bGetSlotD hi0 dstIdx) = some aVal)
    (hst : stepBitStore sIdx st w dstIdx dstAddr vSlot = some st')
    (hcr : isCallOrRet ins = false)
    (hvm : ∀ (_ : vSlot.toNat < ns) (hfit : aVal.toUSize.toNat + w.bytes ≤ mem.size)
       (hmem' : mem.size < USize.size) (hhi' : hi.size < USize.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        bVmStep0 P pc hi mem hmem' hhi' ins hins =
          .next (pc + 1) hi (storeWidthBA w mem aVal.toUSize (bGetSlotD hi vSlot) hfit hmem')
            ⟨[], [], 0, 0⟩) :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  unfold stepBitStore at hst
  split at hst; · cases hst
  rename_i hc; simp only [Bool.or_eq_true, bne_iff_ne] at hc
  have hstF : st.stored = false := by cases h : st.stored <;> simp_all
  have hscF : st.scanned = false := by cases h : st.scanned <;> simp_all
  have hdiEq : dstIdx = sIdx := by
    by_cases h : dstIdx = sIdx
    · exact h
    · exact False.elim (hc (Or.inr h))
  subst dstIdx
  dsimp only at hst
  have hmEq : mem = mem0 := hinv.memInv.1 hstF
  have hvVal : ∃ op : MemBitOp,
        st' = BitSymState.mk st.slots st.written st.writtenPreScan st.elemLoads st.invLoads
          true st.scanned (some w) (some dstAddr) (some op) ∧
        vSlot.toNat < ns ∧
        evalBitOpResD w op sIdx hi0 mem0 hmem0 = some (bGetSlotD hi vSlot) := by
    cases hv : st.slots.getD vSlot.toNat .unk <;> simp only [hv] at hst
    case loaded w' src =>
      by_cases hw : (w' == w) = true; rotate_left; simp [hw] at hst
      simp only [hw, ↓reduceIte, Option.some.injEq] at hst; cases memWidth_eq_of_beq hw
      have hvLt : vSlot.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hS := hinv.sem vSlot hvLt; rw [hv] at hS
      obtain ⟨aS, hAE, hfitS, hvS⟩ := hS
      exact ⟨.memcpy src, hst.symm, hvLt, by
        unfold evalBitOpResD; dsimp only; rw [hAE]; dsimp only; simp only [hfitS, ↓reduceDIte, hvS]⟩
    case bitUnaryVal w' bop src mask =>
      by_cases hw : (w' == w) = true; rotate_left; simp [hw] at hst
      simp only [hw, ↓reduceIte, Option.some.injEq] at hst; cases memWidth_eq_of_beq hw
      have hvLt : vSlot.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hS := hinv.sem vSlot hvLt; rw [hv] at hS
      obtain ⟨aS, mVal, hAE, hmE, hfitS, hvS⟩ := hS
      exact ⟨.bitUnary bop src mask, hst.symm, hvLt, by
        unfold evalBitOpResD; dsimp only; rw [hAE, hmE]; dsimp only
        simp only [hfitS, ↓reduceDIte, hvS]⟩
    case bitBinaryVal w' bop srcA srcB =>
      by_cases hw : (w' == w) = true; rotate_left; simp [hw] at hst
      simp only [hw, ↓reduceIte, Option.some.injEq] at hst; cases memWidth_eq_of_beq hw
      have hvLt : vSlot.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hS := hinv.sem vSlot hvLt; rw [hv] at hS
      obtain ⟨aA, aB, hAE, hBE, hfitA, hfitB, hvS⟩ := hS
      exact ⟨.bitBinary bop srcA srcB, hst.symm, hvLt, by
        unfold evalBitOpResD; dsimp only; rw [hAE, hBE]; dsimp only
        simp only [hfitA, hfitB, ↓reduceDIte, hvS]⟩
    all_goals cases hst
  obtain ⟨op, hst'Eq, hvLt, hresEq⟩ := hvVal
  have hfit0 : aVal.toUSize.toNat + w.bytes ≤ mem0.size :=
    hdstOk w dstAddr op aVal hstF (by rw [hst'Eq]) (by rw [hst'Eq]) (by rw [hst'Eq])
      (by rw [hst'Eq]) haEv
  obtain ⟨hins', hstep'⟩ := hvm hvLt (hmEq ▸ hfit0) hmem hhi
  subst hst'Eq
  have hmemEq' : storeWidthBA w mem aVal.toUSize (bGetSlotD hi vSlot) (hmEq ▸ hfit0) hmem =
      storeWidthBA w mem0 aVal.toUSize (bGetSlotD hi vSlot) hfit0 hmem0 := by subst hmEq; rfl
  refine ⟨hi, _, .one hpc hmem hhi hcode hcr hins' hstep',
    hinv.slotsSz, hinv.wrSz, hinv.wrPreSz, hinv.hiSz,
    (storeWidthBA_size ..).trans hinv.memSz,
    hinv.unwr, hinv.unwrPre, hinv.sem,
    ⟨(fun hf => by cases hf),
     fun _ => ⟨hscF, w, dstAddr, op, aVal, bGetSlotD hi vSlot, rfl, rfl, rfl, haEv, hresEq,
       hfit0, hmemEq'⟩⟩,
    fun ht => absurd ht (by simp [hscF])⟩

private theorem exec_bit_st_step {P : Prog} {ns fnEntry sliceSz : Nat} {sIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fnEntry sliceSz sIdx st ins = some st')
    (hdstOk : ∀ w dst op a, st.stored = false → st'.stored = true →
      st'.width? = some w → st'.dstAddr? = some dst → st'.op? = some op →
      evalBitAddrD w dst hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem0.size)
    (hst : (∃ v a, ins = .st4 v a) ∨ (∃ v a, ins = .st8 v a) ∨
           (∃ v b i disp, ins = .st4x v b i disp) ∨ (∃ v b disp, ins = .st8d v b disp)) :
    BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have doPtrSt : ∀ {w v a} (hw : w = .w4 ∨ w = .w8),
      ins = (match w with | .w4 => .st4 v a | _ => .st8 v a) →
      (match resolveBitPtr? w (st.slots.getD a.toNat .unk) with
       | some (idx, addr) => stepBitStore sIdx st w idx addr v
       | none => none) = some st' →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun {w v a} hw hinsEq hs => by
    cases hr : resolveBitPtr? w (st.slots.getD a.toNat .unk) <;> simp only [hr] at hs
    case some p =>
      rcases p with ⟨idx, addr⟩
      have haLt : a.toNat < ns :=
        hinv.slotsSz ▸ bitSymVal_lt_ns (fun hu => by rw [hu] at hr; cases hr)
      have hsemA := resolveBitPtr?_sem hr (hinv.sem a haLt)
      have ha := bSlotOk_of_lt hnsHi haLt
      have hcr : isCallOrRet ins = false := by subst hinsEq; rcases hw with rfl | rfl <;> rfl
      refine exec_bit_doStore hhi0 hpc hcode hinv hdstOk hsemA.2.2 hs hcr
        (fun hvLt hfit hmem' hhi' => ?_)
      have hv := bSlotOk_of_lt hnsHi hvLt
      have ha' : (Frame.get hi a ha hhi').toUSize = (bGetSlotD hi a).toUSize :=
        congrArg UInt64.toUSize (bGetSlotD_eq ha hhi').symm
      rcases hw with rfl | rfl <;> subst hinsEq
      · refine ⟨⟨hv, ha, fun _ _ => memWidth_w4_fit ha' hfit⟩, ?_⟩
        dsimp only [bVmStep0, VM.stepSafeAux, storeWidthBA]
        simp only [Bool.false_eq_true, ↓reduceDIte]
        rw [← bGetSlotD_eq hv hhi', bSt4_off_congr _ (memWidth_w4_fit rfl hfit) ha']
      · refine ⟨⟨hv, ha, fun _ _ => memWidth_w8_fit ha' hfit⟩, ?_⟩
        dsimp only [bVmStep0, VM.stepSafeAux, storeWidthBA]
        simp only [Bool.false_eq_true, ↓reduceDIte]
        rw [← bGetSlotD_eq hv hhi', bSt8_off_congr _ (memWidth_w8_fit rfl hfit) ha']
    case none => cases hs
  rcases hst with ⟨v, a, rfl⟩ | ⟨v, a, rfl⟩ | ⟨v, b, i, disp, rfl⟩ | ⟨v, b, disp, rfl⟩
  · exact doPtrSt (Or.inl rfl) rfl hstep
  · exact doPtrSt (Or.inr rfl) rfl hstep
  · unfold_op at hstep
    cases hr : resolveBitIndexed4? st b i disp <;> (rw [hr] at hstep; unfold_op at hstep)
    case some p =>
      rcases p with ⟨idx, addr⟩
      unfold_op at hstep
      obtain ⟨hbLt, hiLt, _, _, hAE⟩ := resolveBitIndexed4?_sem hinv hr
      have hb := bSlotOk_of_lt hnsHi hbLt; have hi' := bSlotOk_of_lt hnsHi hiLt
      exact exec_bit_doStore hhi0 hpc hcode hinv hdstOk hAE hstep rfl
        (fun hvLt hfit hmem' hhi' => by
          have hv := bSlotOk_of_lt hnsHi hvLt
          have ha' : (Frame.get hi b hb hhi' + (Frame.get hi i hi' hhi' <<< 2) + disp).toUSize =
              (bGetSlotD hi b + (bGetSlotD hi i <<< 2) + disp).toUSize :=
            congrArg UInt64.toUSize (by rw [← bGetSlotD_eq hb hhi', ← bGetSlotD_eq hi' hhi'])
          refine ⟨⟨hv, hb, hi', fun _ _ _ => memWidth_w4_fit ha' hfit⟩, ?_⟩
          dsimp only [bVmStep0, VM.stepSafeAux, storeWidthBA]
          simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [← bGetSlotD_eq hv hhi', bSt4_off_congr _ (memWidth_w4_fit rfl hfit) ha'])
    case none => cases hstep
  · unfold_op at hstep
    cases hr : resolveBitPtr? .w8 (st.slots.getD b.toNat .unk) <;>
      (rw [hr] at hstep; unfold_op at hstep)
    case some p =>
      rcases p with ⟨idx, addr⟩
      unfold_op at hstep
      have hbLt : b.toNat < ns :=
        hinv.slotsSz ▸ bitSymVal_lt_ns (fun hu => by rw [hu] at hr; cases hr)
      have hsemB := resolveBitPtr?_sem hr (hinv.sem b hbLt)
      let addr' := { addr with disp := addr.disp + disp }
      have hAE' : evalBitAddrD .w8 addr' hi0 mem0 hmem0 (bGetSlotD hi0 idx) =
          some (bGetSlotD hi b + disp) := evalBitAddrD_add_disp hsemB.2.2
      have hb := bSlotOk_of_lt hnsHi hbLt
      exact exec_bit_doStore hhi0 hpc hcode hinv hdstOk hAE' hstep rfl
        (fun hvLt hfit hmem' hhi' => by
          have hv := bSlotOk_of_lt hnsHi hvLt
          have ha' : (Frame.get hi b hb hhi' + disp).toUSize = (bGetSlotD hi b + disp).toUSize :=
            congrArg UInt64.toUSize (by rw [← bGetSlotD_eq hb hhi'])
          refine ⟨⟨hv, hb, fun _ _ => memWidth_w8_fit ha' hfit⟩, ?_⟩
          dsimp only [bVmStep0, VM.stepSafeAux, storeWidthBA]
          simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [← bGetSlotD_eq hv hhi', bSt8_off_congr _ (memWidth_w8_fit rfl hfit) ha'])
    case none => cases hstep

/-! ## 4. Early-Exit Scan Branch Step Lemmas & Unified `stepBitSym_exec` -/

private abbrev BitScanStepOut (P : Prog) (fn : FnInfo) (ns : Nat) (sIdx : Slot)
    (hi0 hi mem0 mem : ByteArray) (hmem0 : mem0.size < USize.size)
    (st' : BitSymState) (pc : USize) : Prop :=
  (∃ hi' mem', BitSteps P pc hi mem (pc + 1) hi' mem' ∧
    BitSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem') ∨
  (st'.scanned = true ∧ st'.stored = false ∧
    ∃ w' pred' arr' arg' fOff a' v' argV' pcF,
      st'.width? = some w' ∧ st'.op? = some (.bitScan pred' arr' arg' fOff) ∧
      evalBitAddrD w' arr' hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a' ∧
      evalInvD hi0 mem0 hmem0 arg' = some argV' ∧
      (∃ hfit : a'.toUSize.toNat + w'.bytes ≤ mem0.size,
        v' = loadWidthBA w' mem0 a'.toUSize hfit hmem0) ∧
      evalBitScanPred pred' v' argV' = true ∧
      pcF.toNat = fn.entry.toNat + fOff ∧
      BitSteps P pc hi mem pcF hi mem0 ∧
      ∀ s : Slot, s.toNat < ns → st'.writtenPreScan.getD s.toNat false = false →
        bGetSlotD hi s = bGetSlotD hi0 s)

private theorem exec_bit_doScan {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    {w : MemWidth} {pred : BitScanPred} {arr : BitAddrSpec} {arg : InvExpr}
    {tgtPc : UInt32} {aVal vVal argVal : UInt64}
    (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (haEv : evalBitAddrD w arr hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some aVal)
    (hargEv : evalInvD hi0 mem0 hmem0 arg = some argVal)
    (hvLd : ∃ hfit : aVal.toUSize.toNat + w.bytes ≤ mem0.size,
      vVal = loadWidthBA w mem0 aVal.toUSize hfit hmem0)
    (hsc : stepBitScanBranch fn.entry.toNat slice.size st w pred arr arg tgtPc = some st')
    (hcr : isCallOrRet ins = false)
    (hvm : ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
      bVmStep0 P pc hi mem (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) ins hins =
        .next (if evalBitScanPred pred vVal argVal then tgtPc.toUSize else pc + 1)
          hi mem ⟨[], [], 0, 0⟩) :
    BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  unfold stepBitScanBranch at hsc
  split at hsc; · cases hsc
  rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  have hstF : st.stored = false := by cases h : st.stored <;> simp_all
  have hscF : st.scanned = false := by cases h : st.scanned <;> simp_all
  have hle : fn.entry.toNat ≤ tgtPc.toNat := by omega
  dsimp only at hsc; split at hsc; rotate_left; cases hsc
  injection hsc with hst'Eq; subst hst'Eq
  have hmEq : mem = mem0 := hinv.memInv.1 hstF
  obtain ⟨hins', hstep'⟩ := hvm
  cases hpr : evalBitScanPred pred vVal argVal with
  | true =>
    right; rw [hpr] at hstep'; simp only [↓reduceIte] at hstep'
    refine ⟨rfl, hstF, w, pred, arr, arg, tgtPc.toNat - fn.entry.toNat, aVal, vVal, argVal,
      tgtPc.toUSize, rfl, rfl, haEv, hargEv, hvLd, hpr,
      by rw [UInt32.toNat_toUSize]; omega,
      by subst hmEq; exact .one hpc hmem hhi hcode hcr hins' hstep',
      hinv.unwrPre hscF⟩
  | false =>
    left; rw [hpr] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte] at hstep'
    refine ⟨hi, mem, .one hpc hmem hhi hcode hcr hins' hstep',
      hinv.slotsSz, hinv.wrSz, hinv.wrPreSz, hinv.hiSz, hinv.memSz,
      hinv.unwr, (fun h => by cases h), hinv.sem,
      ⟨(fun _ => hmEq), fun h => absurd h (by simp [hstF])⟩,
      fun _ => ⟨hstF, hmEq, w, pred, arr, arg, tgtPc.toNat - fn.entry.toNat,
        aVal, vVal, argVal, rfl, rfl, rfl, haEv, hargEv, hvLd, hpr⟩⟩

private theorem exec_bit_scan_step {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fn.entry.toNat slice.size sIdx st ins = some st')
    (hbr : (∃ a imm t, ins = .jneI a imm t) ∨ (∃ a imm t, ins = .jeqI a imm t) ∨
           (∃ a imm t, ins = .jtst a imm t) ∨ (∃ a imm t, ins = .jntst a imm t) ∨
           (∃ a b t, ins = .jeq a b t) ∨ (∃ a b t, ins = .jne a b t)) :
    BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have doLoaded : ∀ {a w arr pred arg tgtPc},
      st.slots.getD a.toNat .unk = .loaded w arr →
      stepBitScanBranch fn.entry.toNat slice.size st w pred arr arg tgtPc = some st' →
      ∀ {argVal}, evalInvD hi0 mem0 hmem0 arg = some argVal → isCallOrRet ins = false →
      (∀ (aS : UInt64) (hfitA : aS.toUSize.toNat + w.bytes ≤ mem0.size) (ha : Frame.SlotOk hi a),
        bGetSlotD hi a = loadWidthBA w mem0 aS.toUSize hfitA hmem0 →
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          bVmStep0 P pc hi mem (hinv.memSz.symm ▸ hmem0) hhi ins hins =
            .next (if evalBitScanPred pred (loadWidthBA w mem0 aS.toUSize hfitA hmem0) argVal
              then tgtPc.toUSize else pc + 1) hi mem ⟨[], [], 0, 0⟩) →
      BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun {a w arr pred arg tgtPc} hv hsc {argVal} hargE hcr hvm => by
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      obtain ⟨aS, hAE, hfitA, hvA⟩ := hA
      exact exec_bit_doScan hhi0 hpc hcode hinv hAE hargE ⟨hfitA, rfl⟩ hsc hcr
        (hvm aS hfitA (bSlotOk_of_lt hnsHi haLt) hvA)
  have doAnd : ∀ {a w arr mask pred tgtPc},
      st.slots.getD a.toNat .unk = .bitUnaryVal w .and arr mask →
      stepBitScanBranch fn.entry.toNat slice.size st w pred arr mask tgtPc = some st' →
      isCallOrRet ins = false →
      (∀ (aS mV : UInt64) (hfitA : aS.toUSize.toNat + w.bytes ≤ mem0.size)
          (ha : Frame.SlotOk hi a),
        bGetSlotD hi a = evalBitOp .and (loadWidthBA w mem0 aS.toUSize hfitA hmem0) mV →
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          bVmStep0 P pc hi mem (hinv.memSz.symm ▸ hmem0) hhi ins hins =
            .next (if evalBitScanPred pred (loadWidthBA w mem0 aS.toUSize hfitA hmem0) mV
              then tgtPc.toUSize else pc + 1) hi mem ⟨[], [], 0, 0⟩) →
      BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun {a w arr mask pred tgtPc} hv hsc hcr hvm => by
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      obtain ⟨aS, mV, hAE, hmE, hfitA, hvA⟩ := hA
      exact exec_bit_doScan hhi0 hpc hcode hinv hAE hmE ⟨hfitA, rfl⟩ hsc hcr
        (hvm aS mV hfitA (bSlotOk_of_lt hnsHi haLt) hvA)
  have doImm : ∀ {a imm pred tgtPc}, isCallOrRet ins = false →
      (match st.slots.getD a.toNat .unk with
       | .loaded w arr =>
         stepBitScanBranch fn.entry.toNat slice.size st w pred arr (.const imm) tgtPc
       | _ => none) = some st' →
      (∀ (w : MemWidth) (aS : UInt64) (hfitA : aS.toUSize.toNat + w.bytes ≤ mem0.size)
          (ha : Frame.SlotOk hi a),
        bGetSlotD hi a = loadWidthBA w mem0 aS.toUSize hfitA hmem0 →
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          bVmStep0 P pc hi mem (hinv.memSz.symm ▸ hmem0) hhi ins hins =
            .next (if evalBitScanPred pred (loadWidthBA w mem0 aS.toUSize hfitA hmem0) imm
              then tgtPc.toUSize else pc + 1) hi mem ⟨[], [], 0, 0⟩) →
      BitScanStepOut P fn ns sIdx hi0 hi mem0 mem hmem0 st' pc :=
    fun {a imm pred tgtPc} hcr hs hvm => by
    cases hv : st.slots.getD a.toNat .unk <;> simp only [hv] at hs
    case loaded w arr => exact doLoaded hv hs rfl hcr (hvm w)
    all_goals cases hs
  rcases hbr with ⟨a, imm, tgtPc, rfl⟩ | ⟨a, imm, tgtPc, rfl⟩ | ⟨a, imm, tgtPc, rfl⟩ |
    ⟨a, imm, tgtPc, rfl⟩ | ⟨a, b, tgtPc, rfl⟩ | ⟨a, b, tgtPc, rfl⟩
  · by_cases himm : imm = 0
    · subst himm; unfold_op at hstep
      cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
      case bitUnaryVal w bop arr mask =>
        cases bop <;> unfold_op at hstep
        case and =>
          exact doAnd hv hstep rfl fun _ _ _ ha hvA => ⟨ha, by
            dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
            rw [← bGetSlotD_eq ha hhi, hvA]; dsimp only [evalBitOp]; simp only [bne_iff_ne]⟩
        all_goals cases hstep
      case loaded w arr =>
        exact doLoaded hv hstep rfl rfl fun _ _ ha hvA => ⟨ha, by
          dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← bGetSlotD_eq ha hhi, hvA]; simp only [bne_iff_ne]⟩
      all_goals cases hstep
    · unfold_op at hstep; rw [dite_eq_right_of_eq_false (eq_false himm)] at hstep
      exact doImm rfl hstep fun _ _ _ ha hvA =>
        ⟨ha, by dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
                rw [← bGetSlotD_eq ha hhi, hvA]; simp only [bne_iff_ne]⟩
  · by_cases himm : imm = 0
    · subst himm; unfold_op at hstep
      cases hv : st.slots.getD a.toNat .unk <;> (rw [hv] at hstep; unfold_op at hstep)
      case bitUnaryVal w bop arr mask =>
        cases bop <;> unfold_op at hstep
        case and =>
          exact doAnd hv hstep rfl fun _ _ _ ha hvA => ⟨ha, by
            dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
            rw [← bGetSlotD_eq ha hhi, hvA]; dsimp only [evalBitOp]; simp only [beq_iff_eq]⟩
        all_goals cases hstep
      case loaded w arr =>
        exact doLoaded hv hstep rfl rfl fun _ _ ha hvA => ⟨ha, by
          dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← bGetSlotD_eq ha hhi, hvA]; simp only [beq_iff_eq]⟩
      all_goals cases hstep
    · unfold_op at hstep; rw [dite_eq_right_of_eq_false (eq_false himm)] at hstep
      exact doImm rfl hstep fun _ _ _ ha hvA =>
        ⟨ha, by dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
                rw [← bGetSlotD_eq ha hhi, hvA]; simp only [beq_iff_eq]⟩
  · unfold_op at hstep
    exact doImm rfl hstep fun _ _ _ ha hvA => ⟨ha, by
      dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
      rw [← bGetSlotD_eq ha hhi, hvA]; simp only [bne_iff_ne]⟩
  · unfold_op at hstep
    exact doImm rfl hstep fun _ _ _ ha hvA => ⟨ha, by
      dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
      rw [← bGetSlotD_eq ha hhi, hvA]; simp only [beq_iff_eq]⟩
  · unfold_op at hstep
    cases hva : st.slots.getD a.toNat .unk <;>
      (rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
    · rename_i arg
      cases hvb : st.slots.getD b.toNat .unk <;>
        (rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      rename_i w arr
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hva]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      exact doLoaded hvb hstep hA.2 rfl fun aS hfitA hb hvB =>
        ⟨⟨bSlotOk_of_lt hnsHi haLt, hb⟩, by
          dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← bGetSlotD_eq (bSlotOk_of_lt hnsHi haLt) hhi, ← bGetSlotD_eq hb hhi, hvB]
          by_cases h : bGetSlotD hi a = loadWidthBA w mem0 aS.toUSize hfitA hmem0
          · simp [h]
          · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]⟩
    · rename_i w arr
      cases hvb : st.slots.getD b.toNat .unk <;>
        (rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      rename_i arg
      have hbLt : b.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hvb]; intro h; cases h)
      have hB := hinv.sem b hbLt; rw [hvb] at hB
      exact doLoaded hva hstep hB.2 rfl fun _ _ ha hvA =>
        ⟨⟨ha, bSlotOk_of_lt hnsHi hbLt⟩, by
          dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← bGetSlotD_eq ha hhi, ← bGetSlotD_eq (bSlotOk_of_lt hnsHi hbLt) hhi, hvA]
          simp only [beq_iff_eq]⟩
  · unfold_op at hstep
    cases hva : st.slots.getD a.toNat .unk <;>
      (rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
    · rename_i arg
      cases hvb : st.slots.getD b.toNat .unk <;>
        (rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      rename_i w arr
      have haLt : a.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hva]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      exact doLoaded hvb hstep hA.2 rfl fun _ _ hb hvB =>
        ⟨⟨bSlotOk_of_lt hnsHi haLt, hb⟩, by
          dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← bGetSlotD_eq (bSlotOk_of_lt hnsHi haLt) hhi, ← bGetSlotD_eq hb hhi, hvB]
          simp only [bne_iff_ne, ne_comm]⟩
    · rename_i w arr
      cases hvb : st.slots.getD b.toNat .unk <;>
        (rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      rename_i arg
      have hbLt : b.toNat < ns := hinv.slotsSz ▸ bitSymVal_lt_ns (by rw [hvb]; intro h; cases h)
      have hB := hinv.sem b hbLt; rw [hvb] at hB
      exact doLoaded hva hstep hB.2 rfl fun _ _ ha hvA =>
        ⟨⟨ha, bSlotOk_of_lt hnsHi hbLt⟩, by
          dsimp only [bVmStep0, VM.stepSafeAux, evalBitScanPred]
          rw [← bGetSlotD_eq ha hhi, ← bGetSlotD_eq (bSlotOk_of_lt hnsHi hbLt) hhi, hvA]
          simp only [bne_iff_ne]⟩

public theorem stepBitSym_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {st st' : BitSymState} {pc : USize} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepBitSym fn.entry.toNat slice.size sIdx st ins = some st')
    (hinvLdOk : ∀ sP disp, (sP, disp) ∈ st'.invLoads →
      (evalInvD hi0 mem0 hmem0 (.load8 sP disp)).isSome = true)
    (helemLdOk : ∀ wL srcL a, (wL, srcL) ∈ st'.elemLoads →
      evalBitAddrD wL srcL hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem0.size)
    (hdstOk : ∀ w dst op a, st.stored = false → st'.stored = true →
      st'.width? = some w → st'.dstAddr? = some dst → st'.op? = some op →
      evalBitAddrD w dst hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem0.size) :
    (∃ hi' mem', BitSteps P pc hi mem (pc + 1) hi' mem' ∧
      BitSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem') ∨
    (st'.scanned = true ∧ st'.stored = false ∧
      ∃ w pred arr arg fOff a v argVal pcF,
        st'.width? = some w ∧ st'.op? = some (.bitScan pred arr arg fOff) ∧
        evalBitAddrD w arr hi0 mem0 hmem0 (bGetSlotD hi0 sIdx) = some a ∧
        evalInvD hi0 mem0 hmem0 arg = some argVal ∧
        (∃ hfit : a.toUSize.toNat + w.bytes ≤ mem0.size,
          v = loadWidthBA w mem0 a.toUSize hfit hmem0) ∧
        evalBitScanPred pred v argVal = true ∧
        pcF.toNat = fn.entry.toNat + fOff ∧
        BitSteps P pc hi mem pcF hi mem0 ∧
        ∀ s : Slot, s.toNat < ns → st'.writtenPreScan.getD s.toNat false = false →
          bGetSlotD hi s = bGetSlotD hi0 s) := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
  have goMov : ∀ {d a}, isCallOrRet ins = false →
      (if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk) else none) =
        some st' →
      (∀ (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a),
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          ∀ (hmem : mem.size < USize.size) (hhi' : hi.size < USize.size),
            bVmStep0 P pc hi mem hmem hhi' ins hins =
              .next (pc + 1) (Frame.set hi d (bGetSlotD hi a) hd hhi') mem ⟨[], [], 0, 0⟩) →
      BitRegStepOut P ns sIdx hi0 hi mem0 mem hmem0 st' pc := fun {d a} hcr hs hvm => by
    by_cases haLt : a.toNat < st.slots.size; rotate_left; simp [haLt] at hs
    simp only [haLt, ↓reduceIte] at hs; rw [hinv.slotsSz] at haLt
    have ha := bSlotOk_of_lt hnsHi haLt
    have hd := bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hs).1
    obtain ⟨hins', haux'⟩ := hvm hd ha
    exact bitSymInv_reg_step hns hhi0 hpc hcode hcr hinv hs (hinv.sem a haLt) hins'
      (fun _ hmem hhi' => haux' hmem hhi')
  cases ins with
  | mov d a =>
    left; exact goMov rfl hstep fun hd ha => ⟨⟨hd, ha⟩, fun _ hhi' => by
      dsimp only [bVmStep0, VM.stepSafeAux]; rw [← bGetSlotD_eq ha hhi']⟩
  | zext d a =>
    left; exact goMov rfl hstep fun hd ha => ⟨⟨hd, ha⟩, fun _ hhi' => by
      dsimp only [bVmStep0, VM.stepSafeAux]; rw [← bGetSlotD_eq ha hhi']⟩
  | movI d imm =>
    left; unfold_op at hstep
    exact bitSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep ⟨trivial, rfl⟩
      (bSlotOk_of_lt hnsHi (bitSetSlot_props hszSt hstep).1) (fun _ _ _ => rfl)
  | trunc _ _ _ => left; exact exec_bit_trunc_step hns hhi0 hpc hcode hinv hstep
  | shlI _ _ _ _ => left; exact exec_bit_shlI_step hns hhi0 hpc hcode hinv hstep
  | mulI _ _ _ _ => left; exact exec_bit_mulI_step hns hhi0 hpc hcode hinv hstep
  | subI _ _ _ _ => left; exact exec_bit_subI_step hns hhi0 hpc hcode hinv hstep
  | addM _ _ _ _ => left; exact exec_bit_addM_step hns hhi0 hpc hcode hinv hstep
  | addI _ _ _ _ => left; exact exec_bit_addI_step hns hhi0 hpc hcode hinv hstep
  | and _ _ _ | or _ _ _ | xor _ _ _ =>
    left; exact exec_bit_binop_step hns hhi0 hpc hcode rfl hinv hstep
  | andI _ _ _ | orI _ _ _ | xorI _ _ _ =>
    left; exact exec_bit_immop_step hns hhi0 hpc hcode rfl hinv hstep
  | ld4 d a m =>
    left; exact exec_bit_ld_ptr_step hns hhi0 hpc hcode hinv hstep hinvLdOk helemLdOk
      (Or.inl ⟨d, a, m, rfl⟩)
  | ld8 d a m =>
    left; exact exec_bit_ld_ptr_step hns hhi0 hpc hcode hinv hstep hinvLdOk helemLdOk
      (Or.inr ⟨d, a, m, rfl⟩)
  | ld4x d b i disp m =>
    left; exact exec_bit_ld_idx_step hns hhi0 hpc hcode hinv hstep hinvLdOk helemLdOk
      (Or.inl ⟨d, b, i, disp, m, rfl⟩)
  | ld8d d b disp m =>
    left; exact exec_bit_ld_idx_step hns hhi0 hpc hcode hinv hstep hinvLdOk helemLdOk
      (Or.inr ⟨d, b, disp, m, rfl⟩)
  | st4 v a =>
    left; exact exec_bit_st_step hns hhi0 hpc hcode hinv hstep hdstOk (Or.inl ⟨v, a, rfl⟩)
  | st8 v a =>
    left; exact exec_bit_st_step hns hhi0 hpc hcode hinv hstep hdstOk (Or.inr (Or.inl ⟨v, a, rfl⟩))
  | st4x v b i disp =>
    left; exact exec_bit_st_step hns hhi0 hpc hcode hinv hstep hdstOk
      (Or.inr (Or.inr (Or.inl ⟨v, b, i, disp, rfl⟩)))
  | st8d v b disp =>
    left; exact exec_bit_st_step hns hhi0 hpc hcode hinv hstep hdstOk
      (Or.inr (Or.inr (Or.inr ⟨v, b, disp, rfl⟩)))
  | jneI a imm t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep (Or.inl ⟨a, imm, t, rfl⟩)
  | jeqI a imm t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep (Or.inr (Or.inl ⟨a, imm, t, rfl⟩))
  | jtst a imm t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep
      (Or.inr (Or.inr (Or.inl ⟨a, imm, t, rfl⟩)))
  | jntst a imm t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, imm, t, rfl⟩))))
  | jeq a b t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, t, rfl⟩)))))
  | jne a b t =>
    exact exec_bit_scan_step hns hhi0 hpc hcode hinv hstep
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, t, rfl⟩)))))
  | _ => exact opt_none_ne_some hstep

/-! ## 2. Zero-Alloc `runMemBitCore` & `execMemBitKernelHi` Refinement Lemmas -/

private theorem withCheck1_eq {α : Type} {sz1 sz2 : UInt64} (hsz : sz1 = sz2) (w : MemWidth)
    (idx0 nU64 base off disp : UInt64) (hasOff off32 : Bool)
    (f1 : (s : UInt64) → checkAddrRangeU64 sz1 w idx0 nU64 base off disp hasOff off32 = some s →
      Option α)
    (f2 : (s : UInt64) → checkAddrRangeU64 sz2 w idx0 nU64 base off disp hasOff off32 = some s →
      Option α)
    (hf : ∀ s h1 h2, f1 s h1 = f2 s h2) :
    withCheckAddrRangeU64 sz1 w idx0 nU64 base off disp hasOff off32 (fun _ => none) f1 =
      match h : checkAddrRangeU64 sz2 w idx0 nU64 base off disp hasOff off32 with
      | none => none
      | some s => f2 s h := by
  subst hsz
  rw [withCheckAddrRangeU64_dite_eq]
  split
  · rename_i hL
    split
    · rfl
    · rename_i s hR; rw [hL] at hR; cases hR
  · rename_i s hL
    split
    · rename_i hR; rw [hL] at hR; cases hR
    · rename_i s' hR; rw [hL] at hR; cases Option.some.inj hR
      exact hf s hL hL

private theorem withCheck2_eq {α : Type} {sz1 sz2 : UInt64} (hsz : sz1 = sz2) (w : MemWidth)
    (idx0 nU64 b1 o1 d1 : UInt64) (ho1 o32_1 : Bool)
    (b2 o2 d2 : UInt64) (ho2 o32_2 : Bool)
    (f1 : (s1 s2 : UInt64) →
      checkAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 = some s1 →
      checkAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 = some s2 → Option α)
    (f2 : (s1 s2 : UInt64) →
      checkAddrRangeU64 sz2 w idx0 nU64 b1 o1 d1 ho1 o32_1 = some s1 →
      checkAddrRangeU64 sz2 w idx0 nU64 b2 o2 d2 ho2 o32_2 = some s2 → Option α)
    (hf : ∀ s1 s2 h1a h2a h1b h2b, f1 s1 s2 h1a h2a = f2 s1 s2 h1b h2b) :
    withCheckAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 (fun _ => none)
        (fun s1 h1 => withCheckAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 (fun _ => none)
          (fun s2 h2 => f1 s1 s2 h1 h2)) =
      match h1 : checkAddrRangeU64 sz2 w idx0 nU64 b1 o1 d1 ho1 o32_1,
            h2 : checkAddrRangeU64 sz2 w idx0 nU64 b2 o2 d2 ho2 o32_2 with
      | some s1, some s2 => f2 s1 s2 h1 h2
      | _, _ => none := by
  subst hsz
  rw [withCheckAddrRangeU64_dite_eq]
  split
  · rename_i hL
    split
    · rename_i s1 s2 hR _
      rw [hL] at hR; cases hR
    · rfl
  · rename_i s1 hL1
    rw [withCheckAddrRangeU64_dite_eq]
    split
    · rename_i hL2
      split
      · rename_i s1' s2 hR1 hR2
        rw [hL2] at hR2; cases hR2
      · rfl
    · rename_i s2 hL2
      split
      · rename_i s1' s2' hR1 hR2
        rw [hL1] at hR1; rw [hL2] at hR2
        cases Option.some.inj hR1; cases Option.some.inj hR2
        exact hf s1 s2 hL1 hL2 hL1 hL2
      · exfalso; simp_all

private theorem withCheck3_eq {α : Type} {sz1 sz2 : UInt64} (hsz : sz1 = sz2) (w : MemWidth)
    (idx0 nU64 b1 o1 d1 : UInt64) (ho1 o32_1 : Bool)
    (b2 o2 d2 : UInt64) (ho2 o32_2 : Bool)
    (b3 o3 d3 : UInt64) (ho3 o32_3 : Bool)
    (f1 : (s1 s2 s3 : UInt64) →
      checkAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 = some s1 →
      checkAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 = some s2 →
      checkAddrRangeU64 sz1 w idx0 nU64 b3 o3 d3 ho3 o32_3 = some s3 → Option α)
    (f2 : (s1 s2 s3 : UInt64) →
      checkAddrRangeU64 sz2 w idx0 nU64 b1 o1 d1 ho1 o32_1 = some s1 →
      checkAddrRangeU64 sz2 w idx0 nU64 b2 o2 d2 ho2 o32_2 = some s2 →
      checkAddrRangeU64 sz2 w idx0 nU64 b3 o3 d3 ho3 o32_3 = some s3 → Option α)
    (hf : ∀ s1 s2 s3 h1a h2a h3a h1b h2b h3b, f1 s1 s2 s3 h1a h2a h3a = f2 s1 s2 s3 h1b h2b h3b) :
    withCheckAddrRangeU64 sz1 w idx0 nU64 b1 o1 d1 ho1 o32_1 (fun _ => none)
        (fun s1 h1 => withCheckAddrRangeU64 sz1 w idx0 nU64 b2 o2 d2 ho2 o32_2 (fun _ => none)
          (fun s2 h2 => withCheckAddrRangeU64 sz1 w idx0 nU64 b3 o3 d3 ho3 o32_3 (fun _ => none)
            (fun s3 h3 => f1 s1 s2 s3 h1 h2 h3))) =
      match h1 : checkAddrRangeU64 sz2 w idx0 nU64 b1 o1 d1 ho1 o32_1,
            h2 : checkAddrRangeU64 sz2 w idx0 nU64 b2 o2 d2 ho2 o32_2,
            h3 : checkAddrRangeU64 sz2 w idx0 nU64 b3 o3 d3 ho3 o32_3 with
      | some s1, some s2, some s3 => f2 s1 s2 s3 h1 h2 h3
      | _, _, _ => none := by
  subst hsz
  rw [withCheckAddrRangeU64_dite_eq]
  split
  · rename_i hL1
    split
    · rename_i s1 s2 s3 hR1 _ _
      rw [hL1] at hR1; cases hR1
    · rfl
  · rename_i s1 hL1
    rw [withCheckAddrRangeU64_dite_eq]
    split
    · rename_i hL2
      split
      · rename_i s1' s2 s3 _ hR2 _
        rw [hL2] at hR2; cases hR2
      · rfl
    · rename_i s2 hL2
      rw [withCheckAddrRangeU64_dite_eq]
      split
      · rename_i hL3
        split
        · rename_i s1' s2' s3 _ _ hR3
          rw [hL3] at hR3; cases hR3
        · rfl
      · rename_i s3 hL3
        split
        · rename_i s1' s2' s3' hR1 hR2 hR3
          rw [hL1] at hR1; rw [hL2] at hR2; rw [hL3] at hR3
          cases Option.some.inj hR1; cases Option.some.inj hR2; cases Option.some.inj hR3
          exact hf s1 s2 s3 hL1 hL2 hL3 hL1 hL2 hL3
        · exfalso; simp_all

private theorem runMemBitCoreLim_eq (desc : MemBitKernelDesc) (getSlot : Slot → Option UInt64)
    (mem : ByteArray) (hmem : mem.size < USize.size) (i0 limVal : UInt64) :
    withComputeTripCount i0 limVal desc.inclusive desc.idx32 desc.isRotated (fun _ => none)
      (fun nU64 iEnd =>
        if nU64 == 0 then some (MemBitExit.done, i0, mem)
        else
          let byteLen := nU64 <<< desc.width.shift.toUInt64
          let stepU := desc.width.bytes.toUSize
          match desc.op with
          | .bitScan pred arr arg _ =>
            match evalBitAddrSpec? getSlot mem hmem arr, evalInvExpr getSlot mem hmem arg with
            | some (arrBase, arrOff), some argVal =>
              withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 arrBase arrOff
                  arr.disp arr.off?.isSome arr.off32 (fun _ => none) fun arrStart harr =>
                have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                  checkAddrRangeU64_fitU hmem harr
                have hremU := bit_rem_lt_usize hmem hfitA
                have hUszA := bit_start_toUSize hmem hfitA
                let left := membitScanLoopUSize desc.width pred argVal arrStart.toUSize stepU
                  nU64.toUSize mem hmem (memWidth_bytes_toUSize _) (hUszA ▸ hremU.2 ▸ hfitA)
                if left == 0 then some (MemBitExit.done, iEnd, mem)
                else some (MemBitExit.found, i0 + (nU64 - left.toUInt64), mem)
            | _, _ => none
          | .memcpy src =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem src with
              | some (dstBase, dstOff), some (srcBase, srcOff) =>
                withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                  withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
                      src.disp src.off?.isSome src.off32 (fun _ => none) fun srcStart hsrc =>
                    if checkNoOverlapU64 dstStart srcStart byteLen &&
                        bitAddrDisjRange getSlot dstStart byteLen dst &&
                        bitAddrDisjRange getSlot dstStart byteLen src then
                      if dstStart == srcStart then some (MemBitExit.done, iEnd, mem)
                      else
                        have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fitU hmem hdst
                        have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fitU hmem hsrc
                        have hremU := bit_rem_lt_usize hmem hfitD
                        have hUszD := bit_start_toUSize hmem hfitD
                        have hUszS := bit_start_toUSize hmem hfitS
                        some (MemBitExit.done, iEnd, membitCpyLoopUSize desc.width dstStart.toUSize
                          srcStart.toUSize stepU nU64.toUSize mem hmem (memWidth_bytes_toUSize _)
                          (hUszD ▸ hremU.2 ▸ hfitD) (hUszS ▸ hremU.2 ▸ hfitS))
                    else none
              | _, _ => none
          | .bitUnary op src mask =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem src,
                    evalInvExpr getSlot mem hmem mask with
              | some (dstBase, dstOff), some (srcBase, srcOff), some maskVal =>
                withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                  withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
                      src.disp src.off?.isSome src.off32 (fun _ => none) fun srcStart hsrc =>
                    if bitAddrDisjRange getSlot dstStart byteLen dst &&
                        bitAddrDisjRange getSlot dstStart byteLen src &&
                        invExprDisjRange getSlot dstStart byteLen mask then
                      have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                        checkAddrRangeU64_fitU hmem hdst
                      have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                        checkAddrRangeU64_fitU hmem hsrc
                      have hremU := bit_rem_lt_usize hmem hfitD
                      have hUszD := bit_start_toUSize hmem hfitD
                      have hUszS := bit_start_toUSize hmem hfitS
                      some (MemBitExit.done, iEnd, membitUnaryLoopUSize desc.width op maskVal
                        dstStart.toUSize srcStart.toUSize stepU nU64.toUSize mem hmem
                        (memWidth_bytes_toUSize _) (hUszD ▸ hremU.2 ▸ hfitD)
                        (hUszS ▸ hremU.2 ▸ hfitS))
                    else none
              | _, _, _ => none
          | .bitBinary op srcA srcB =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem srcA,
                    evalBitAddrSpec? getSlot mem hmem srcB with
              | some (dstBase, dstOff), some (aBase, aOff), some (bBase, bOff) =>
                withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                  withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 aBase aOff
                      srcA.disp srcA.off?.isSome srcA.off32 (fun _ => none) fun aStart hA =>
                    withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 bBase bOff
                        srcB.disp srcB.off?.isSome srcB.off32 (fun _ => none) fun bStart hB =>
                      if bitAddrDisjRange getSlot dstStart byteLen dst &&
                          bitAddrDisjRange getSlot dstStart byteLen srcA &&
                          bitAddrDisjRange getSlot dstStart byteLen srcB then
                        have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fitU hmem hdst
                        have hfitA : aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fitU hmem hA
                        have hfitB : bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fitU hmem hB
                        have hremU := bit_rem_lt_usize hmem hfitD
                        have hUszD := bit_start_toUSize hmem hfitD
                        have hUszA := bit_start_toUSize hmem hfitA
                        have hUszB := bit_start_toUSize hmem hfitB
                        some (MemBitExit.done, iEnd, membitBinaryLoopUSize desc.width op
                          dstStart.toUSize aStart.toUSize bStart.toUSize stepU nU64.toUSize mem hmem
                          (memWidth_bytes_toUSize _) (hUszD ▸ hremU.2 ▸ hfitD)
                          (hUszA ▸ hremU.2 ▸ hfitA) (hUszB ▸ hremU.2 ▸ hfitB))
                      else none
              | _, _, _ => none) =
      match computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated with
      | none => none
      | some (nU64, iEnd) =>
        if nU64 == 0 then some (MemBitExit.done, i0, mem)
        else
          let sz := mem.size.toUInt64
          let byteLen := nU64 <<< desc.width.shift.toUInt64
          match desc.op with
          | .bitScan pred arr arg _ =>
            match evalBitAddrSpec? getSlot mem hmem arr, evalInvExpr getSlot mem hmem arg with
            | some (arrBase, arrOff), some argVal =>
              match harr : checkAddrRangeU64 sz desc.width i0 nU64 arrBase arrOff
                  arr.disp arr.off?.isSome arr.off32 with
              | none => none
              | some arrStart =>
                have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                  checkAddrRangeU64_fit hmem harr
                have hUszA : arrStart.toUSize.toNat = arrStart.toNat :=
                  bit_start_toUSize hmem hfitA
                match membitScanLoopCore desc.width pred argVal arrStart.toUSize 0 nU64.toNat
                    mem hmem (by rw [hUszA]; exact hfitA) with
                | some k => some (MemBitExit.found, i0 + UInt64.ofNat k, mem)
                | none => some (MemBitExit.done, iEnd, mem)
            | _, _ => none
          | .memcpy src =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem src with
              | some (dstBase, dstOff), some (srcBase, srcOff) =>
                match _hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      _hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.off?.isSome src.off32 with
                | some dstStart, some srcStart =>
                  if checkNoOverlapU64 dstStart srcStart byteLen &&
                      bitAddrDisjRange getSlot dstStart byteLen dst &&
                      bitAddrDisjRange getSlot dstStart byteLen src then
                    some (MemBitExit.done, iEnd,
                      runMemCpy desc.width dstStart srcStart nU64.toNat mem)
                  else none
                | _, _ => none
              | _, _ => none
          | .bitUnary op src mask =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem src,
                    evalInvExpr getSlot mem hmem mask with
              | some (dstBase, dstOff), some (srcBase, srcOff), some maskVal =>
                match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                    src.disp src.off?.isSome src.off32 with
                | some dstStart, some srcStart =>
                  if bitAddrDisjRange getSlot dstStart byteLen dst &&
                      bitAddrDisjRange getSlot dstStart byteLen src &&
                      invExprDisjRange getSlot dstStart byteLen mask then
                    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hdst
                    have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hsrc
                    have hUszD : dstStart.toUSize.toNat = dstStart.toNat :=
                      bit_start_toUSize hmem hfitD
                    have hUszS : srcStart.toUSize.toNat = srcStart.toNat :=
                      bit_start_toUSize hmem hfitS
                    some (MemBitExit.done, iEnd, membitUnaryLoopCore desc.width op maskVal
                      dstStart.toUSize srcStart.toUSize nU64.toNat mem hmem
                      (by rw [hUszD]; exact hfitD) (by rw [hUszS]; exact hfitS))
                  else none
                | _, _ => none
              | _, _, _ => none
          | .bitBinary op srcA srcB =>
            match desc.dst? with
            | none => none
            | some dst =>
              match evalBitAddrSpec? getSlot mem hmem dst,
                    evalBitAddrSpec? getSlot mem hmem srcA,
                    evalBitAddrSpec? getSlot mem hmem srcB with
              | some (dstBase, dstOff), some (aBase, aOff), some (bBase, bOff) =>
                match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                    dst.disp dst.off?.isSome dst.off32,
                      hA : checkAddrRangeU64 sz desc.width i0 nU64 aBase aOff
                    srcA.disp srcA.off?.isSome srcA.off32,
                      hB : checkAddrRangeU64 sz desc.width i0 nU64 bBase bOff
                    srcB.disp srcB.off?.isSome srcB.off32 with
                | some dstStart, some aStart, some bStart =>
                  if bitAddrDisjRange getSlot dstStart byteLen dst &&
                      bitAddrDisjRange getSlot dstStart byteLen srcA &&
                      bitAddrDisjRange getSlot dstStart byteLen srcB then
                    have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hdst
                    have hfitA : aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hA
                    have hfitB : bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem hB
                    have hUszD : dstStart.toUSize.toNat = dstStart.toNat :=
                      bit_start_toUSize hmem hfitD
                    have hUszA : aStart.toUSize.toNat = aStart.toNat :=
                      bit_start_toUSize hmem hfitA
                    have hUszB : bStart.toUSize.toNat = bStart.toNat :=
                      bit_start_toUSize hmem hfitB
                    some (MemBitExit.done, iEnd, membitBinaryLoopCore desc.width op
                      dstStart.toUSize aStart.toUSize bStart.toUSize nU64.toNat mem hmem
                      (by rw [hUszD]; exact hfitD) (by rw [hUszA]; exact hfitA)
                      (by rw [hUszB]; exact hfitB))
                  else none
                | _, _, _ => none
              | _, _, _ => none := by
  have hszEq : membitU64Size mem = mem.size.toUInt64 := membitU64Size_eq hmem
  rw [withComputeTripCount_eq]
  cases computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated with
  | none => rfl
  | some p =>
    dsimp only; obtain ⟨nU64, iEnd⟩ := p
    by_cases hn0 : (nU64 == 0) = true
    · simp only [hn0, ↓reduceIte]
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      cases desc.op with
      | bitScan pred arr arg _ =>
        dsimp only
        cases evalBitAddrSpec? getSlot mem hmem arr with
        | none => rfl
        | some pArr =>
          cases evalInvExpr getSlot mem hmem arg with
          | none => rfl
          | some argVal =>
            dsimp only
            apply withCheck1_eq hszEq
            intro arrStart _ harr'
            have hfitA := checkAddrRangeU64_fit hmem harr'
            exact bit_scan_left_eq hmem hfitA (bit_start_toUSize hmem hfitA)
              (bit_rem_lt_usize hmem hfitA)
      | memcpy src =>
        dsimp only
        cases desc.dst? with
        | none => rfl
        | some dst =>
          dsimp only
          cases evalBitAddrSpec? getSlot mem hmem dst with
          | none => rfl
          | some pD =>
            cases evalBitAddrSpec? getSlot mem hmem src with
            | none => rfl
            | some pS =>
              dsimp only
              apply withCheck2_eq hszEq
              intro dstStart srcStart hdst hsrc _ _
              by_cases hcond :
                  (checkNoOverlapU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) &&
                    bitAddrDisjRange getSlot dstStart
                      (nU64 <<< desc.width.shift.toUInt64) dst &&
                    bitAddrDisjRange getSlot dstStart
                      (nU64 <<< desc.width.shift.toUInt64) src) = true
              · simp only [hcond, ↓reduceIte]
                have hno : checkNoOverlapU64 dstStart srcStart
                    (nU64 <<< desc.width.shift.toUInt64) = true := by
                  simp only [Bool.and_eq_true] at hcond; exact hcond.1.1
                have hcpy := bit_cpy_eq desc i0 nU64 dstStart srcStart mem hmem hdst hsrc hno
                dsimp only at hcpy
                by_cases heq : (dstStart == srcStart) = true
                · simp only [heq, ↓reduceIte] at hcpy ⊢
                  exact congrArg (fun m => some (MemBitExit.done, iEnd, m)) hcpy
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hcpy ⊢
                  exact congrArg (fun m => some (MemBitExit.done, iEnd, m)) hcpy
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      | bitUnary op src mask =>
        dsimp only
        cases desc.dst? with
        | none => rfl
        | some dst =>
          dsimp only
          cases evalBitAddrSpec? getSlot mem hmem dst with
          | none => rfl
          | some pD =>
            cases evalBitAddrSpec? getSlot mem hmem src with
            | none => rfl
            | some pS =>
              cases evalInvExpr getSlot mem hmem mask with
              | none => rfl
              | some maskVal =>
                dsimp only
                apply withCheck2_eq hszEq
                intro _ _ _ _ _ _
                split <;> rfl
      | bitBinary op srcA srcB =>
        dsimp only
        cases desc.dst? with
        | none => rfl
        | some dst =>
          dsimp only
          cases evalBitAddrSpec? getSlot mem hmem dst with
          | none => rfl
          | some pD =>
            cases evalBitAddrSpec? getSlot mem hmem srcA with
            | none => rfl
            | some pA =>
              cases evalBitAddrSpec? getSlot mem hmem srcB with
              | none => rfl
              | some pB =>
                dsimp only
                apply withCheck3_eq hszEq
                intro _ _ _ _ _ _ _ _ _
                split <;> rfl

/-- Canonical `Option`-based unfolding of `runMemBitCore` for soundness proofs. -/
public theorem runMemBitCore_eq_spec (desc : MemBitKernelDesc) (getSlot : Slot → Option UInt64)
    (mem : ByteArray) :
    runMemBitCore desc getSlot mem =
      if hmem : mem.size < USize.size then
        let limOpt : Option UInt64 :=
          match desc.lim with
          | .imm v => some v
          | .slot s => getSlot s
        match getSlot desc.sIdx, limOpt with
        | some i0, some limVal =>
          match computeTripCount? i0 limVal desc.inclusive desc.idx32 desc.isRotated with
          | none => none
          | some (nU64, iEnd) =>
            if nU64 == 0 then
              some (.done, i0, mem)
            else
              let sz : UInt64 := mem.size.toUInt64
              let byteLen : UInt64 := nU64 <<< desc.width.shift.toUInt64
              match desc.op with
              | .bitScan pred arr arg _ =>
                match evalBitAddrSpec? getSlot mem hmem arr, evalInvExpr getSlot mem hmem arg with
                | some (arrBase, arrOff), some argVal =>
                  match harr : checkAddrRangeU64 sz desc.width i0 nU64 arrBase arrOff
                      arr.disp arr.off?.isSome arr.off32 with
                  | none => none
                  | some arrStart =>
                    have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                      checkAddrRangeU64_fit hmem harr
                    have hUszA : arrStart.toUSize.toNat = arrStart.toNat :=
                      bit_start_toUSize hmem hfitA
                    match membitScanLoopCore desc.width pred argVal arrStart.toUSize 0 nU64.toNat
                        mem hmem (by rw [hUszA]; exact hfitA) with
                    | some k => some (.found, i0 + UInt64.ofNat k, mem)
                    | none => some (.done, iEnd, mem)
                | _, _ => none
              | .memcpy src =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem src with
                  | some (dstBase, dstOff), some (srcBase, srcOff) =>
                    match _hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32,
                          _hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                        src.disp src.off?.isSome src.off32 with
                    | some dstStart, some srcStart =>
                      if checkNoOverlapU64 dstStart srcStart byteLen &&
                          bitAddrDisjRange getSlot dstStart byteLen dst &&
                          bitAddrDisjRange getSlot dstStart byteLen src then
                        some (.done, iEnd, runMemCpy desc.width dstStart srcStart nU64.toNat mem)
                      else none
                    | _, _ => none
                  | _, _ => none
              | .bitUnary op src mask =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem src,
                        evalInvExpr getSlot mem hmem mask with
                  | some (dstBase, dstOff), some (srcBase, srcOff), some maskVal =>
                    match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32,
                          hsrc : checkAddrRangeU64 sz desc.width i0 nU64 srcBase srcOff
                        src.disp src.off?.isSome src.off32 with
                    | some dstStart, some srcStart =>
                      if bitAddrDisjRange getSlot dstStart byteLen dst &&
                          bitAddrDisjRange getSlot dstStart byteLen src &&
                          invExprDisjRange getSlot dstStart byteLen mask then
                        have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hdst
                        have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hsrc
                        have hUszD : dstStart.toUSize.toNat = dstStart.toNat :=
                          bit_start_toUSize hmem hfitD
                        have hUszS : srcStart.toUSize.toNat = srcStart.toNat :=
                          bit_start_toUSize hmem hfitS
                        some (.done, iEnd, membitUnaryLoopCore desc.width op maskVal
                          dstStart.toUSize srcStart.toUSize nU64.toNat mem hmem
                          (by rw [hUszD]; exact hfitD) (by rw [hUszS]; exact hfitS))
                      else none
                    | _, _ => none
                  | _, _, _ => none
              | .bitBinary op srcA srcB =>
                match desc.dst? with
                | none => none
                | some dst =>
                  match evalBitAddrSpec? getSlot mem hmem dst,
                        evalBitAddrSpec? getSlot mem hmem srcA,
                        evalBitAddrSpec? getSlot mem hmem srcB with
                  | some (dstBase, dstOff), some (aBase, aOff), some (bBase, bOff) =>
                    match hdst : checkAddrRangeU64 sz desc.width i0 nU64 dstBase dstOff
                        dst.disp dst.off?.isSome dst.off32,
                          hA : checkAddrRangeU64 sz desc.width i0 nU64 aBase aOff
                        srcA.disp srcA.off?.isSome srcA.off32,
                          hB : checkAddrRangeU64 sz desc.width i0 nU64 bBase bOff
                        srcB.disp srcB.off?.isSome srcB.off32 with
                    | some dstStart, some aStart, some bStart =>
                      if bitAddrDisjRange getSlot dstStart byteLen dst &&
                          bitAddrDisjRange getSlot dstStart byteLen srcA &&
                          bitAddrDisjRange getSlot dstStart byteLen srcB then
                        have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hdst
                        have hfitA : aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hA
                        have hfitB : bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fit hmem hB
                        have hUszD : dstStart.toUSize.toNat = dstStart.toNat :=
                          bit_start_toUSize hmem hfitD
                        have hUszA : aStart.toUSize.toNat = aStart.toNat :=
                          bit_start_toUSize hmem hfitA
                        have hUszB : bStart.toUSize.toNat = bStart.toNat :=
                          bit_start_toUSize hmem hfitB
                        some (.done, iEnd, membitBinaryLoopCore desc.width op
                          dstStart.toUSize aStart.toUSize bStart.toUSize nU64.toNat mem hmem
                          (by rw [hUszD]; exact hfitD) (by rw [hUszA]; exact hfitA)
                          (by rw [hUszB]; exact hfitB))
                      else none
                    | _, _, _ => none
                  | _, _, _ => none
        | _, _ => none
      else none := by
  unfold runMemBitCore
  split
  · rename_i hmem
    dsimp only
    cases getSlot desc.sIdx with
    | none => rfl
    | some i0 =>
      dsimp only
      cases desc.lim with
      | imm v => dsimp only; exact runMemBitCoreLim_eq desc getSlot mem hmem i0 v
      | slot s =>
        dsimp only
        cases getSlot s with
        | none => rfl
        | some v => dsimp only; exact runMemBitCoreLim_eq desc getSlot mem hmem i0 v
  · rfl

public theorem execMemBitKernelHi_eq (desc : MemBitKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execMemBitKernelHi desc hi mem hhi =
      if hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size then
        match runMemBitCore desc (getSlotHiD hi hhi) mem with
        | none => .fallback hi mem
        | some (ex, iEnd, mem') =>
          .ok ex (Frame.set hi desc.sIdx iEnd hsIdx hhi) mem'
      else .fallback hi mem := by
  unfold execMemBitKernelHi
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size
  · have hdPos : ∀ {α : Type} (P : desc.sIdx.toNat * 8 + 7 < hi.size → α)
        (Q : ¬ desc.sIdx.toNat * 8 + 7 < hi.size → α),
        @dite α (desc.sIdx.toNat * 8 + 7 < hi.size) (decMemBitSlotOk hi hhi desc.sIdx) P Q =
          P hsIdx := fun P Q => by
      cases decMemBitSlotOk hi hhi desc.sIdx with
      | isTrue h => rfl
      | isFalse h => exact absurd hsIdx h
    rw [hdPos]; simp only [hsIdx, ↓reduceDIte]
    unfold withMemBitHiCPS runMemBitCore
    by_cases hmem : mem.size < USize.size
    · simp only [hmem, ↓reduceDIte]
      have hgetSIdx : getSlotHiD hi hhi desc.sIdx = some (Frame.get hi desc.sIdx hsIdx hhi) := by
        unfold getSlotHiD; split <;> first | rfl | exact absurd hsIdx ‹_›
      rw [hgetSIdx]; dsimp only
      let i0 := Frame.get hi desc.sIdx hsIdx hhi
      let mapRes : Option (MemBitExit × UInt64 × ByteArray) →
          KernelLinOut MemBitExit := fun r =>
        match r with
        | none => .fallback hi mem
        | some (ex, iEnd, mem') => .ok ex (Frame.set hi desc.sIdx iEnd hsIdx hhi) mem'
      let mkFail : Unit → KernelLinOut MemBitExit := fun _ => .fallback hi mem
      have hLim : ∀ limVal : UInt64,
          withComputeTripCount i0 limVal desc.inclusive desc.idx32 desc.isRotated mkFail
            (fun nU64 iEnd =>
              if nU64 == 0 then mapRes (some (.done, i0, mem))
              else
                let byteLen := nU64 <<< desc.width.shift.toUInt64
                let stepU := desc.width.bytes.toUSize
                match desc.op with
                | .bitScan pred arr arg _ =>
                  withBitAddrSpecHi hi mem hhi hmem arr mkFail fun arrBase arrOff =>
                    withEvalInvExprHi hi mem hhi hmem arg mkFail fun argVal =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 arrBase arrOff
                          arr.disp arr.off?.isSome arr.off32 mkFail fun arrStart harr =>
                        have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                          checkAddrRangeU64_fitU hmem harr
                        have hremU := bit_rem_lt_usize hmem hfitA
                        have hUszA := bit_start_toUSize hmem hfitA
                        let left := membitScanLoopUSize desc.width pred argVal arrStart.toUSize
                          stepU nU64.toUSize mem hmem (memWidth_bytes_toUSize _)
                          (hUszA ▸ hremU.2 ▸ hfitA)
                        if left == 0 then mapRes (some (.done, iEnd, mem))
                        else mapRes (some (.found, i0 + (nU64 - left.toUInt64), mem))
                | .memcpy src =>
                  match desc.dst? with
                  | none => mkFail ()
                  | some dst =>
                    withBitAddrSpecHi hi mem hhi hmem dst mkFail fun dstBase dstOff =>
                      withBitAddrSpecHi hi mem hhi hmem src mkFail fun srcBase srcOff =>
                        withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                            dst.disp dst.off?.isSome dst.off32 mkFail fun dstStart hdst =>
                          withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64
                              srcBase srcOff src.disp src.off?.isSome src.off32 mkFail
                              fun srcStart hsrc =>
                            if checkNoOverlapU64 dstStart srcStart byteLen &&
                                bitAddrDisjHi hi hhi dstStart byteLen dst &&
                                bitAddrDisjHi hi hhi dstStart byteLen src then
                              if dstStart == srcStart then mapRes (some (.done, iEnd, mem))
                              else
                                have hfitD :
                                    dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                  checkAddrRangeU64_fitU hmem hdst
                                have hfitS :
                                    srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                  checkAddrRangeU64_fitU hmem hsrc
                                have hremU := bit_rem_lt_usize hmem hfitD
                                have hUszD := bit_start_toUSize hmem hfitD
                                have hUszS := bit_start_toUSize hmem hfitS
                                mapRes (some (.done, iEnd, membitCpyLoopUSize desc.width
                                  dstStart.toUSize srcStart.toUSize stepU nU64.toUSize mem hmem
                                  (memWidth_bytes_toUSize _)
                                  (hUszD ▸ hremU.2 ▸ hfitD) (hUszS ▸ hremU.2 ▸ hfitS)))
                            else mkFail ()
                | .bitUnary op src mask =>
                  match desc.dst? with
                  | none => mkFail ()
                  | some dst =>
                    withBitAddrSpecHi hi mem hhi hmem dst mkFail fun dstBase dstOff =>
                      withBitAddrSpecHi hi mem hhi hmem src mkFail fun srcBase srcOff =>
                        withEvalInvExprHi hi mem hhi hmem mask mkFail fun maskVal =>
                          withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64
                              dstBase dstOff dst.disp dst.off?.isSome dst.off32 mkFail
                              fun dstStart hdst =>
                            withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64
                                srcBase srcOff src.disp src.off?.isSome src.off32 mkFail
                                fun srcStart hsrc =>
                              if bitAddrDisjHi hi hhi dstStart byteLen dst &&
                                  bitAddrDisjHi hi hhi dstStart byteLen src &&
                                  invExprDisjHi hi hhi dstStart byteLen mask then
                                have hfitD :
                                    dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                  checkAddrRangeU64_fitU hmem hdst
                                have hfitS :
                                    srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                  checkAddrRangeU64_fitU hmem hsrc
                                have hremU := bit_rem_lt_usize hmem hfitD
                                have hUszD := bit_start_toUSize hmem hfitD
                                have hUszS := bit_start_toUSize hmem hfitS
                                mapRes (some (.done, iEnd, membitUnaryLoopUSize desc.width op
                                  maskVal dstStart.toUSize srcStart.toUSize stepU nU64.toUSize mem
                                  hmem (memWidth_bytes_toUSize _)
                                  (hUszD ▸ hremU.2 ▸ hfitD) (hUszS ▸ hremU.2 ▸ hfitS)))
                              else mkFail ()
                | .bitBinary op srcA srcB =>
                  match desc.dst? with
                  | none => mkFail ()
                  | some dst =>
                    withBitAddrSpecHi hi mem hhi hmem dst mkFail fun dstBase dstOff =>
                      withBitAddrSpecHi hi mem hhi hmem srcA mkFail fun aBase aOff =>
                        withBitAddrSpecHi hi mem hhi hmem srcB mkFail fun bBase bOff =>
                          withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64
                              dstBase dstOff dst.disp dst.off?.isSome dst.off32 mkFail
                              fun dstStart hdst =>
                            withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64
                                aBase aOff srcA.disp srcA.off?.isSome srcA.off32 mkFail
                                fun aStart hA =>
                              withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64
                                  bBase bOff srcB.disp srcB.off?.isSome srcB.off32 mkFail
                                  fun bStart hB =>
                                if bitAddrDisjHi hi hhi dstStart byteLen dst &&
                                    bitAddrDisjHi hi hhi dstStart byteLen srcA &&
                                    bitAddrDisjHi hi hhi dstStart byteLen srcB then
                                  have hfitD :
                                      dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                    checkAddrRangeU64_fitU hmem hdst
                                  have hfitA :
                                      aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                    checkAddrRangeU64_fitU hmem hA
                                  have hfitB :
                                      bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                    checkAddrRangeU64_fitU hmem hB
                                  have hremU := bit_rem_lt_usize hmem hfitD
                                  have hUszD := bit_start_toUSize hmem hfitD
                                  have hUszA := bit_start_toUSize hmem hfitA
                                  have hUszB := bit_start_toUSize hmem hfitB
                                  mapRes (some (.done, iEnd, membitBinaryLoopUSize desc.width op
                                    dstStart.toUSize aStart.toUSize bStart.toUSize stepU
                                    nU64.toUSize mem hmem (memWidth_bytes_toUSize _)
                                    (hUszD ▸ hremU.2 ▸ hfitD)
                                    (hUszA ▸ hremU.2 ▸ hfitA) (hUszB ▸ hremU.2 ▸ hfitB)))
                                else mkFail ()) =
          mapRes (withComputeTripCount i0 limVal desc.inclusive desc.idx32 desc.isRotated
            (fun _ => none)
            fun nU64 iEnd =>
              if nU64 == 0 then some (.done, i0, mem)
              else
                let byteLen := nU64 <<< desc.width.shift.toUInt64
                let stepU := desc.width.bytes.toUSize
                match desc.op with
                | .bitScan pred arr arg _ =>
                  match evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem arr,
                        evalInvExpr (getSlotHiD hi hhi) mem hmem arg with
                  | some (arrBase, arrOff), some argVal =>
                    withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 arrBase arrOff
                        arr.disp arr.off?.isSome arr.off32 (fun _ => none) fun arrStart harr =>
                      have hfitA : arrStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                        checkAddrRangeU64_fitU hmem harr
                      have hremU := bit_rem_lt_usize hmem hfitA
                      have hUszA := bit_start_toUSize hmem hfitA
                      let left := membitScanLoopUSize desc.width pred argVal arrStart.toUSize stepU
                        nU64.toUSize mem hmem (memWidth_bytes_toUSize _) (hUszA ▸ hremU.2 ▸ hfitA)
                      if left == 0 then some (.done, iEnd, mem)
                      else some (.found, i0 + (nU64 - left.toUInt64), mem)
                  | _, _ => none
                | .memcpy src =>
                  match desc.dst? with
                  | none => none
                  | some dst =>
                    match evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst,
                          evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem src with
                    | some (dstBase, dstOff), some (srcBase, srcOff) =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                          dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                        withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
                            src.disp src.off?.isSome src.off32 (fun _ => none) fun srcStart hsrc =>
                          if checkNoOverlapU64 dstStart srcStart byteLen &&
                              bitAddrDisjRange (getSlotHiD hi hhi) dstStart byteLen dst &&
                              bitAddrDisjRange (getSlotHiD hi hhi) dstStart byteLen src then
                            if dstStart == srcStart then some (.done, iEnd, mem)
                            else
                              have hfitD :
                                  dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                checkAddrRangeU64_fitU hmem hdst
                              have hfitS :
                                  srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                checkAddrRangeU64_fitU hmem hsrc
                              have hremU := bit_rem_lt_usize hmem hfitD
                              have hUszD := bit_start_toUSize hmem hfitD
                              have hUszS := bit_start_toUSize hmem hfitS
                              some (.done, iEnd, membitCpyLoopUSize desc.width dstStart.toUSize
                                srcStart.toUSize stepU nU64.toUSize mem hmem
                                (memWidth_bytes_toUSize _)
                                (hUszD ▸ hremU.2 ▸ hfitD) (hUszS ▸ hremU.2 ▸ hfitS))
                          else none
                    | _, _ => none
                | .bitUnary op src mask =>
                  match desc.dst? with
                  | none => none
                  | some dst =>
                    match evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst,
                          evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem src,
                          evalInvExpr (getSlotHiD hi hhi) mem hmem mask with
                    | some (dstBase, dstOff), some (srcBase, srcOff), some maskVal =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                          dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                        withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 srcBase srcOff
                            src.disp src.off?.isSome src.off32 (fun _ => none) fun srcStart hsrc =>
                          if bitAddrDisjRange (getSlotHiD hi hhi) dstStart byteLen dst &&
                              bitAddrDisjRange (getSlotHiD hi hhi) dstStart byteLen src &&
                              invExprDisjRange (getSlotHiD hi hhi) dstStart byteLen mask then
                            have hfitD :
                                dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hdst
                            have hfitS :
                                srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                              checkAddrRangeU64_fitU hmem hsrc
                            have hremU := bit_rem_lt_usize hmem hfitD
                            have hUszD := bit_start_toUSize hmem hfitD
                            have hUszS := bit_start_toUSize hmem hfitS
                            some (.done, iEnd, membitUnaryLoopUSize desc.width op maskVal
                              dstStart.toUSize srcStart.toUSize stepU nU64.toUSize mem hmem
                              (memWidth_bytes_toUSize _) (hUszD ▸ hremU.2 ▸ hfitD)
                              (hUszS ▸ hremU.2 ▸ hfitS))
                          else none
                    | _, _, _ => none
                | .bitBinary op srcA srcB =>
                  match desc.dst? with
                  | none => none
                  | some dst =>
                    match evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst,
                          evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem srcA,
                          evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem srcB with
                    | some (dstBase, dstOff), some (aBase, aOff), some (bBase, bOff) =>
                      withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 dstBase dstOff
                          dst.disp dst.off?.isSome dst.off32 (fun _ => none) fun dstStart hdst =>
                        withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 aBase aOff
                            srcA.disp srcA.off?.isSome srcA.off32 (fun _ => none) fun aStart hA =>
                          withCheckAddrRangeU64 (membitU64Size mem) desc.width i0 nU64 bBase bOff
                              srcB.disp srcB.off?.isSome srcB.off32 (fun _ => none) fun bStart hB =>
                            if bitAddrDisjRange (getSlotHiD hi hhi) dstStart byteLen dst &&
                                bitAddrDisjRange (getSlotHiD hi hhi) dstStart byteLen srcA &&
                                bitAddrDisjRange (getSlotHiD hi hhi) dstStart byteLen srcB then
                              have hfitD :
                                  dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                checkAddrRangeU64_fitU hmem hdst
                              have hfitA :
                                  aStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                checkAddrRangeU64_fitU hmem hA
                              have hfitB :
                                  bStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
                                checkAddrRangeU64_fitU hmem hB
                              have hremU := bit_rem_lt_usize hmem hfitD
                              have hUszD := bit_start_toUSize hmem hfitD
                              have hUszA := bit_start_toUSize hmem hfitA
                              have hUszB := bit_start_toUSize hmem hfitB
                              some (.done, iEnd, membitBinaryLoopUSize desc.width op
                                dstStart.toUSize aStart.toUSize bStart.toUSize stepU
                                nU64.toUSize mem hmem (memWidth_bytes_toUSize _)
                                (hUszD ▸ hremU.2 ▸ hfitD)
                                (hUszA ▸ hremU.2 ▸ hfitA) (hUszB ▸ hremU.2 ▸ hfitB))
                            else none
                    | _, _, _ => none) := fun limVal => by
        rw [← withComputeTripCount_bind i0 limVal desc.inclusive desc.idx32 desc.isRotated
          (fun _ => none) mkFail mapRes rfl]
        refine congrArg (withComputeTripCount i0 limVal desc.inclusive desc.idx32
          desc.isRotated mkFail) (funext fun nU64 => funext fun iEnd => ?_)
        by_cases hn0 : (nU64 == 0) = true
        · simp only [hn0, ↓reduceIte]
        · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
          cases desc.op with
          | bitScan pred arr arg _ =>
            dsimp only; rw [withBitAddrSpecHi_eq]
            cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem arr with
            | none => rfl
            | some pArr =>
              dsimp only; rw [withEvalInvExprHi_eq]
              cases evalInvExpr (getSlotHiD hi hhi) mem hmem arg with
              | none => rfl
              | some argVal =>
                dsimp only
                rw [← withCheckAddrRangeU64_bind (membitU64Size mem) desc.width i0 nU64
                  pArr.1 pArr.2 arr.disp arr.off?.isSome arr.off32
                  (fun _ => none) mkFail mapRes rfl]
                refine congrArg _ (funext fun arrStart => funext fun harr => ?_)
                split <;> rfl
          | memcpy src =>
            dsimp only
            cases desc.dst? with
            | none => rfl
            | some dst =>
              dsimp only; rw [withBitAddrSpecHi_eq]
              cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
              | none => rfl
              | some pD =>
                dsimp only; rw [withBitAddrSpecHi_eq]
                cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem src with
                | none => rfl
                | some pS =>
                  dsimp only
                  rw [← withCheckAddrRangeU64_bind (membitU64Size mem) desc.width i0 nU64
                    pD.1 pD.2 dst.disp dst.off?.isSome dst.off32 (fun _ => none) mkFail mapRes rfl]
                  refine congrArg _ (funext fun dstStart => funext fun hdst => ?_)
                  rw [← withCheckAddrRangeU64_bind (membitU64Size mem) desc.width i0 nU64
                    pS.1 pS.2 src.disp src.off?.isSome src.off32 (fun _ => none) mkFail mapRes rfl]
                  refine congrArg _ (funext fun srcStart => funext fun hsrc => ?_)
                  simp only [bitAddrDisjHi_eq]; split
                  · split <;> rfl
                  · rfl
          | bitUnary op src mask =>
            dsimp only
            cases desc.dst? with
            | none => rfl
            | some dst =>
              dsimp only; rw [withBitAddrSpecHi_eq]
              cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
              | none => rfl
              | some pD =>
                dsimp only; rw [withBitAddrSpecHi_eq]
                cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem src with
                | none => rfl
                | some pS =>
                  dsimp only; rw [withEvalInvExprHi_eq]
                  cases evalInvExpr (getSlotHiD hi hhi) mem hmem mask with
                  | none => rfl
                  | some maskVal =>
                    dsimp only
                    rw [← withCheckAddrRangeU64_bind (membitU64Size mem) desc.width i0 nU64
                      pD.1 pD.2 dst.disp dst.off?.isSome dst.off32
                      (fun _ => none) mkFail mapRes rfl]
                    refine congrArg _ (funext fun dstStart => funext fun hdst => ?_)
                    rw [← withCheckAddrRangeU64_bind (membitU64Size mem) desc.width i0 nU64
                      pS.1 pS.2 src.disp src.off?.isSome src.off32
                      (fun _ => none) mkFail mapRes rfl]
                    refine congrArg _ (funext fun srcStart => funext fun hsrc => ?_)
                    simp only [bitAddrDisjHi_eq, invExprDisjHi_eq]; split <;> rfl
          | bitBinary op srcA srcB =>
            dsimp only
            cases desc.dst? with
            | none => rfl
            | some dst =>
              dsimp only; rw [withBitAddrSpecHi_eq]
              cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
              | none => rfl
              | some pD =>
                dsimp only; rw [withBitAddrSpecHi_eq]
                cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem srcA with
                | none => rfl
                | some pA =>
                  dsimp only; rw [withBitAddrSpecHi_eq]
                  cases evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem srcB with
                  | none => rfl
                  | some pB =>
                    dsimp only
                    rw [← withCheckAddrRangeU64_bind (membitU64Size mem) desc.width i0 nU64
                      pD.1 pD.2 dst.disp dst.off?.isSome dst.off32
                      (fun _ => none) mkFail mapRes rfl]
                    refine congrArg _ (funext fun dstStart => funext fun hdst => ?_)
                    rw [← withCheckAddrRangeU64_bind (membitU64Size mem) desc.width i0 nU64
                      pA.1 pA.2 srcA.disp srcA.off?.isSome srcA.off32
                      (fun _ => none) mkFail mapRes rfl]
                    refine congrArg _ (funext fun aStart => funext fun hA => ?_)
                    rw [← withCheckAddrRangeU64_bind (membitU64Size mem) desc.width i0 nU64
                      pB.1 pB.2 srcB.disp srcB.off?.isSome srcB.off32
                      (fun _ => none) mkFail mapRes rfl]
                    refine congrArg _ (funext fun bStart => funext fun hB => ?_)
                    simp only [bitAddrDisjHi_eq]; split <;> rfl
      cases desc.lim with
      | imm v => exact hLim v
      | slot s =>
        by_cases hs : membitSlotByteOkU hi.usize s
        · have hs' : s.toNat * 8 + 7 < hi.size := (membitSlotByteOkU_iff hhi s).mp hs
          have hg : getSlotHiD hi hhi s = some (Frame.get hi s hs' hhi) := by
            unfold getSlotHiD; split <;> first | rfl | exact absurd hs' ‹_›
          simp only [hs, ↓reduceDIte, hg]; exact hLim _
        · have hs' : ¬ s.toNat * 8 + 7 < hi.size :=
            fun h => hs ((membitSlotByteOkU_iff hhi s).mpr h)
          have hg : getSlotHiD hi hhi s = none := by
            unfold getSlotHiD; split <;> first | rfl | exact absurd ‹_› hs'
          simp only [eq_false hs, ↓reduceDIte, hg]
    · simp only [eq_false hmem, ↓reduceDIte]
  · have hdNeg : ∀ {α : Type} (P : desc.sIdx.toNat * 8 + 7 < hi.size → α)
        (Q : ¬ desc.sIdx.toNat * 8 + 7 < hi.size → α),
        @dite α (desc.sIdx.toNat * 8 + 7 < hi.size) (decMemBitSlotOk hi hhi desc.sIdx) P Q =
          Q hsIdx := fun P Q => by
      cases decMemBitSlotOk hi hhi desc.sIdx with
      | isTrue h => exact absurd h hsIdx
      | isFalse h => rfl
    rw [hdNeg, dite_eq_right_of_eq_false (eq_false hsIdx)]

end LeanQbe.T.FastInterp
