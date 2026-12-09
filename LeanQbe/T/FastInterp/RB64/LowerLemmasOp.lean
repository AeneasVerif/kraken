/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.LowerLemmasWord

/-!
# Per-Instruction Lowering Well-Formedness & Simulation (`RB64.LowerLemmasOp`)

Proves `<= std3` structural invariants (`lowerOne_isTerminator`, `lowerOne_tgt_sub`,
`lowerOne_wf`) and exact 1-step forward lockstep simulation (`lowerOne_sim_nonCallRet`) across all
75 `RB64.Instr` constructors lowered 1-to-1 by `RB64.lowerOne`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Shared Predicates & Target-Remapping Helpers -/

/-- Agreement between RB64 and FastInterp function tables on `arity` and `retCount`. -/
@[expose] def FnsCompat (rFns : Array RB64.FnInfo) (pFns : Array FastInterp.FnInfo) : Prop :=
  ∀ (idx : Nat) (rInfo : RB64.FnInfo), rFns[idx]? = some rInfo →
    ∃ pInfo : FastInterp.FnInfo,
      pFns[idx]? = some pInfo ∧ pInfo.arity = rInfo.arity ∧ pInfo.retCount = rInfo.retCount

/-- Target-remapping compatibility for instructions whose targets satisfy `TgtOk`. -/
@[expose] def RemapCompatOn (TgtOk : UInt32 → Prop) (remap : FastInterp.Instr → FastInterp.Instr)
    (remapTgt : UInt32 → UInt32) : Prop :=
  ∀ ins,
    (FastInterp.instrTgt? ins = none → remap ins = ins) ∧
    (∀ tgt, FastInterp.instrTgt? ins = some tgt → TgtOk tgt →
      remap ins = FastInterp.jmpSetTgt ins (remapTgt tgt))

/-- Post-step relation for non-`bcall`/non-`bret` 1-to-1 lowered instructions and windows
(exact 1 FI step and exact frame equality). -/
@[expose] def StepPost (P : FastInterp.Prog) (ns : Nat)
    (nextPc : Nat) (remapTgt : UInt32 → UInt32) (tgtMatch : UInt32 → Prop)
    (s s₁ s' : AVM.State) : Prop :=
  ∃ s₁' : AVM.State,
    FiReachIn P 1 s' s₁' ∧
    ((s₁.pc = nextPc ∧ s₁'.pc = s'.pc + 1) ∨
      ∃ tgt, tgtMatch tgt ∧ s₁.pc = tgt.toNat ∧ s₁'.pc = (remapTgt tgt).toNat) ∧
    s₁.frame.length = ns ∧
    s₁.frame = s₁'.frame ∧
    s₁.mem = s₁'.mem ∧
    s₁.retCount = s.retCount ∧
    s₁'.retCount = s'.retCount ∧
    s₁.stk = s.stk ∧
    s₁'.stk = s'.stk

/-! ## 2. Terminator, Target & Well-Formedness of `lowerOne` -/

theorem lowerOne_isTerminator {ins : RB64.Instr}
    (h : ins.isTerminator = true) :
    (lowerOne ins).isTerminator = true := by
  cases ins <;> first | rfl | cases h

theorem lowerOne_tgt_sub {ins : RB64.Instr} {tgt : UInt32}
    (ht : FastInterp.instrTgt? (lowerOne ins) = some tgt) :
    ins.tgt? = some tgt := by
  cases ins <;> dsimp only [lowerOne] at ht
  all_goals try (split at ht)
  all_goals try (split at ht)
  all_goals first | exact ht | cases ht

private theorem u8_lit_wf_simp :
    (0 : UInt8).toNat = 0 ∧ (1 : UInt8).toNat = 1 ∧ (2 : UInt8).toNat = 2 ∧
    (6 : UInt8).toNat = 6 ∧ (9 : UInt8).toNat = 9 ∧ (32 : UInt8).toNat = 32 ∧
    (48 : UInt8).toNat = 48 ∧ (56 : UInt8).toNat = 56 ∧ (64 : UInt8).toNat = 64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem width_shift_lt_64 (w : RB64.Width) : w.shift.toNat < 64 := by
  cases w <;> decide

private theorem wf_remapped_branch {rFn : RB64.FnInfo}
    {remap : FastInterp.Instr → FastInterp.Instr}
    {remapTgt : UInt32 → UInt32} {fi : FastInterp.Instr} {tgt : UInt32}
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (ht : FastInterp.instrTgt? fi = some tgt)
    (htr : RB64.tgtInRange rFn tgt = true) :
    remap fi = FastInterp.jmpSetTgt fi (remapTgt tgt) :=
  (hremap fi).2 tgt ht htr

theorem lowerOne_wf {rFns : Array RB64.FnInfo} {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (hwf : ins.wf rFns rFn = true)
    (hcompat : FnsCompat rFns pFns)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hrc : pFn.retCount = rFn.retCount)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (htgt : ∀ t, RB64.tgtInRange rFn t = true → FastInterp.tgtInRange pFn (remapTgt t) = true) :
    (remap (lowerOne ins)).wf pFns pFn = true := by
  have hrc_nat : pFn.retCount.toNat = rFn.retCount.toNat := congrArg UInt16.toNat hrc
  have hu := u8_lit_wf_simp
  cases ins with
  | bcall fnIdx ab rb =>
    dsimp only [lowerOne]
    rw [(hremap _).1 rfl]
    dsimp only [RB64.Instr.wf, FastInterp.Instr.wf] at hwf ⊢
    cases hget : rFns[fnIdx.toNat]? with
    | none => rw [hget] at hwf; cases hwf
    | some rC =>
      rw [hget] at hwf
      obtain ⟨pC, hpC, har, hret⟩ := hcompat _ rC hget
      rw [hpC]
      have har' : pC.arity.toNat = rC.arity.toNat := congrArg UInt16.toNat har
      have hret' : pC.retCount.toNat = rC.retCount.toNat := congrArg UInt16.toNat hret
      simp only [Bool.and_eq_true, decide_eq_true_eq, har', hret'] at hwf ⊢
      omega
  | bret rb =>
    dsimp only [lowerOne]
    rw [(hremap _).1 rfl]
    dsimp only [RB64.Instr.wf, FastInterp.Instr.wf] at hwf ⊢
    simp only [decide_eq_true_eq, hrc_nat] at hwf ⊢
    omega
  | trap =>
    dsimp only [lowerOne]
    rw [(hremap _).1 rfl]; rfl
  | jmp tgt =>
    dsimp only [lowerOne]
    dsimp only [RB64.Instr.wf] at hwf
    rw [wf_remapped_branch hremap rfl hwf]
    exact htgt tgt hwf
  | beqz c tgt | bnez c tgt =>
    dsimp only [lowerOne]
    dsimp only [RB64.Instr.wf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rw [wf_remapped_branch hremap rfl hwf.2]
    dsimp only [FastInterp.jmpSetTgt, FastInterp.Instr.wf]
    simp only [Bool.and_eq_true, decide_eq_true_eq, htgt tgt hwf.2, and_true] at hwf ⊢
    omega
  | beq a b tgt | bne a b tgt | bltu a b tgt | bgeu a b tgt =>
    dsimp only [lowerOne]
    dsimp only [RB64.Instr.wf] at hwf
    simp only [Bool.and_eq_true] at hwf
    rw [wf_remapped_branch hremap rfl hwf.2]
    dsimp only [FastInterp.jmpSetTgt, FastInterp.Instr.wf]
    simp only [Bool.and_eq_true, decide_eq_true_eq, htgt tgt hwf.2, and_true] at hwf ⊢
    omega
  | sdivt d a b w | sremt d a b w | sdivz d a b w =>
    dsimp only [lowerOne]
    rw [(hremap _).1 rfl]
    dsimp only [RB64.Instr.wf, FastInterp.Instr.wf] at hwf ⊢
    have hsh := width_shift_lt_64 w
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    omega
  | _ =>
    dsimp only [lowerOne]
    all_goals try split
    all_goals try split
    all_goals
      rw [(hremap _).1 rfl]
      dsimp only [RB64.Instr.wf, FastInterp.Instr.wf] at hwf ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, hu] at hwf ⊢
      omega

/-! ## 3. Shared Single-Op Step Lemmas -/

private theorem stepPost_set1 {P : FastInterp.Prog} {ns : Nat}
    {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {d : Slot} {v : UInt64} {fi : FastInterp.Instr}
    (hcode : P.code[s'.pc]? = some fi)
    (hdstep : AVM.dstep P fi.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v })
    (hlr : s.frame.length = ns) (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem) :
    StepPost P ns (s.pc + 1) remapTgt tgtMatch s
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } s' :=
  ⟨{ s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v },
    fiReachIn_dstep hcode hdstep, Or.inl ⟨rfl, rfl⟩,
    by simp [frameSet_length, hlr], by rw [hframe], hmem, rfl, rfl, rfl, rfl⟩

private theorem stepPost_set2 {P : FastInterp.Prog} {ns : Nat}
    {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {d0 d1 : Slot} {v0 v1 : UInt64} {fi : FastInterp.Instr}
    (hcode : P.code[s'.pc]? = some fi)
    (hdstep : AVM.dstep P fi.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet (AVM.frameSet s'.frame d0 v0) d1 v1 })
    (hlr : s.frame.length = ns) (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem) :
    StepPost P ns (s.pc + 1) remapTgt tgtMatch s
      { s with pc := s.pc + 1, frame := AVM.frameSet (AVM.frameSet s.frame d0 v0) d1 v1 } s' :=
  ⟨{ s' with pc := s'.pc + 1, frame := AVM.frameSet (AVM.frameSet s'.frame d0 v0) d1 v1 },
    fiReachIn_dstep hcode hdstep, Or.inl ⟨rfl, rfl⟩,
    by simp [frameSet_length, hlr], by rw [hframe], hmem, rfl, rfl, rfl, rfl⟩

private theorem stepPost_mem {P : FastInterp.Prog} {ns : Nat}
    {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {m1 : Mem 64} {fi : FastInterp.Instr}
    (hcode : P.code[s'.pc]? = some fi)
    (hdstep : AVM.dstep P fi.sem s' = .next { s' with pc := s'.pc + 1, mem := m1 })
    (hlr : s.frame.length = ns) (hframe : s.frame = s'.frame) :
    StepPost P ns (s.pc + 1) remapTgt tgtMatch s
      { s with pc := s.pc + 1, mem := m1 } s' :=
  ⟨{ s' with pc := s'.pc + 1, mem := m1 },
    fiReachIn_dstep hcode hdstep, Or.inl ⟨rfl, rfl⟩,
    hlr, hframe, rfl, rfl, rfl, rfl, rfl⟩

private theorem stepPost_br1 {P : FastInterp.Prog} {ns : Nat}
    {remapTgt : UInt32 → UInt32} {ins : RB64.Instr}
    {s s' : AVM.State} {c : Bool} {tgt : UInt32} {fi : FastInterp.Instr}
    (htgt : ins.tgt? = some tgt)
    (hcode : P.code[s'.pc]? = some fi)
    (hdstep : AVM.dstep P fi.sem s' =
      .next { s' with pc := if c then (remapTgt tgt).toNat else s'.pc + 1 })
    (hlr : s.frame.length = ns) (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem) :
    StepPost P ns (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s
      { s with pc := if c then tgt.toNat else s.pc + 1 } s' := by
  refine ⟨{ s' with pc := if c then (remapTgt tgt).toNat else s'.pc + 1 },
    fiReachIn_dstep hcode hdstep, ?_, hlr, hframe, hmem, rfl, rfl, rfl, rfl⟩
  cases c
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨tgt, htgt, rfl, rfl⟩

/-! ## 4. Per-Family `lowerOne` Simulation Lemmas -/

private theorem sim_alu64 {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .add .. | .sub .. | .and .. | .or .. | .xor .. | .sll .. | .srl .. | .sra ..
      | .mul .. | .rol .. | .ror .. | .slt .. | .sltu .. | .seq .. | .sne .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    dsimp only [lowerOne] at hcode
    rw [(hremap _).1 rfl] at hcode
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep
    subst hstep
    apply stepPost_set1 hcode _ hlr hframe hmem
    simp only [AVM.dstep, Instr.sem, ← hframe, lower_u64_and_mask64, u64_mod_64_eq_and_63,
      evalAshr_64_eq, evalRotl_64_eq, evalRotr_64_eq, evalCmp, evalCmpBool, sext64_0,
      decide_eq_true_eq]

private theorem sim_zw {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .addzw .. | .subzw .. | .mulzw .. | .sllzw .. | .srazw .. | .srlzw .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    dsimp only [lowerOne] at hcode
    rw [(hremap _).1 rfl] at hcode
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep
    subst hstep
    apply stepPost_set1 hcode _ hlr hframe hmem
    simp only [AVM.dstep, Instr.sem, ← hframe, u64_mod_32_eq_and_31, evalAshr_32_eq]

private theorem sim_imm {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .addi .. | .andi .. | .ori .. | .xori .. | .slti .. | .sltiu ..
      | .addizw .. | .sllizw .. | .sraiw ..
      | .slli .. | .srli .. | .srai .. | .rori .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  case addi d a imm =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hcode
    by_cases h1 : imm ≤ mask32
    · simp only [h1, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp only [AVM.dstep, Instr.sem, ← hframe, lower_u64_and_mask64]
    · by_cases h2 : (0 - imm) ≤ mask32
      · simp only [h1, h2, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_set1 hcode _ hlr hframe hmem
        simp only [AVM.dstep, Instr.sem, ← hframe, lower_u64_and_mask64, u64_sub_neg_eq_add]
      · simp only [h1, h2, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_set1 hcode _ hlr hframe hmem
        simp only [AVM.dstep, Instr.sem, ← hframe, lower_u64_and_mask64]
  case xori d a imm =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hcode
    by_cases hm : (imm == mask64) = true
    · simp only [hm, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
      have himm : imm = mask64 := beq_iff_eq.mp hm
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp only [AVM.dstep, Instr.sem, ← hframe, himm, lower_u64_and_mask64, u64_xor_mask64_eq_not]
    · have hmf : (imm == mask64) = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp only [AVM.dstep, Instr.sem, ← hframe]
  case sltiu d a imm =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hcode
    by_cases h1 : (imm == 1) = true
    · simp only [h1, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
      have himm : imm = 1 := beq_iff_eq.mp h1
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp only [AVM.dstep, Instr.sem, ← hframe, himm, evalCmp, evalCmpBool, u64_lt_one_iff_eq_zero]
    · have h1f : (imm == 1) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp only [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool, decide_eq_true_eq]
  all_goals
    dsimp only [RB64.Instr.wf] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hcode; rw [(hremap _).1 rfl] at hcode
    apply stepPost_set1 hcode _ hlr hframe hmem
    simp only [AVM.dstep, Instr.sem, ← hframe, lower_u64_and_mask64, u64_add_and_mask32,
      evalCmp, evalCmpBool, sext64_0, decide_eq_true_eq]
    try rw [u8_and_31_of_lt hwf.2]
    try rw [u8_and_63_of_lt hwf.2]
    try rw [evalAshrI_32_eq hwf.2]
    try rw [evalAshrI_0_eq hwf.2]
    try rw [evalRotrI_64_eq hwf.2]

private theorem sim_unary_div {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .mov .. | .movi .. | .neg .. | .not ..
      | .sextb .. | .sexth .. | .sextw .. | .zexth .. | .zextw ..
      | .clz .. | .ctz .. | .cpop .. | .rev8 ..
      | .udivt .. | .uremt .. | .sdivt .. | .sremt .. | .udivz .. | .sdivz .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    dsimp only [lowerOne] at hcode
    rw [(hremap _).1 rfl] at hcode
  case movi d imm =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    exact stepPost_set1 hcode rfl hlr hframe hmem
  case udivt d a b =>
    simp only [RB64.step, hrc] at hstep
    split at hstep
    · cases hstep
    · next hne =>
      have hnef : (AVM.frameGet s.frame b == 0) = false := Bool.eq_false_iff.mpr hne
      cases hstep
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp only [AVM.dstep, Instr.sem, ← hframe, hnef, Bool.false_eq_true, ↓reduceIte]
  case uremt d a b =>
    simp only [RB64.step, hrc] at hstep
    split at hstep
    · cases hstep
    · next hne =>
      have hnef : (AVM.frameGet s.frame b == 0) = false := Bool.eq_false_iff.mpr hne
      cases hstep
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp only [AVM.dstep, Instr.sem, ← hframe, hnef, Bool.false_eq_true, ↓reduceIte]
  case sdivt d a b w =>
    simp only [RB64.step, hrc] at hstep
    cases he : evalSdiv w.shift w.mask (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => simp [he] at hstep
    | some v =>
      simp only [he, AVM.StepResult.next.injEq] at hstep; subst hstep
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp [AVM.dstep, Instr.sem, ← hframe, he]
  case sremt d a b w =>
    simp only [RB64.step, hrc] at hstep
    cases he : evalSrem w.shift w.mask (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => simp [he] at hstep
    | some v =>
      simp only [he, AVM.StepResult.next.injEq] at hstep; subst hstep
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp [AVM.dstep, Instr.sem, ← hframe, he]
  case udivz d a b =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hcode _ hlr hframe hmem
    simp [AVM.dstep, Instr.sem, ← hframe]
  case sdivz d a b w =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hcode _ hlr hframe hmem
    simp [AVM.dstep, Instr.sem, ← hframe]
  case rev8 d a =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hcode _ hlr hframe hmem
    simp only [AVM.dstep, Instr.sem, ← hframe, show (0 : UInt8).toUInt64 = 0 from rfl]
    have hshr0 : bswap64 (AVM.frameGet s.frame a) >>> (0 : UInt64) =
        bswap64 (AVM.frameGet s.frame a) := by apply UInt64.eq_of_toBitVec_eq; simp
    rw [hshr0]
  all_goals
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hcode _ hlr hframe hmem
    simp only [AVM.dstep, Instr.sem, ← hframe, id_eq, lower_u64_and_mask64,
      evalSext_56_eq, evalSext_48_eq, evalSext_32_eq, zext16, zext32,
      evalCtz_64_eq, show (0 : UInt8).toUInt64 = 0 from rfl, UInt64.sub_zero]

private theorem sim_load {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with | .lbu .. | .lhu .. | .lwu .. | .ld .. => True | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  case lhu d b disp =>
    dsimp only [RB64.Instr.wf] at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    have hd0 : disp = 0 := hwf.2
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 2 false (AVM.frameGet s.frame b + disp) 0xffff with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, id_eq, AVM.StepResult.next.injEq] at hstep; subst hstep
      rw [hd0, UInt64.add_zero] at hld
      dsimp only [lowerOne] at hcode; rw [(hremap _).1 rfl] at hcode
      apply stepPost_set1 hcode _ hlr hframe hmem
      simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hld]
  case lbu d b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + disp) 0xff with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, id_eq, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hcode
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_set1 hcode _ hlr hframe hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hld]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_set1 hcode _ hlr hframe hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hld]
  case lwu d b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 4 false (AVM.frameGet s.frame b + disp) mask32 with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, id_eq, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hcode
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_set1 hcode _ hlr hframe hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hld]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_set1 hcode _ hlr hframe hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hld]
  case ld d b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 8 false (AVM.frameGet s.frame b + disp) mask64 with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, id_eq, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hcode
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_set1 hcode _ hlr hframe hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hld]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_set1 hcode _ hlr hframe hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hld]

private theorem sim_store {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with | .sb .. | .sh .. | .sw .. | .sd .. => True | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  case sh v b disp =>
    dsimp only [RB64.Instr.wf] at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    have hd0 : disp = 0 := hwf.2
    simp only [RB64.step, hrc] at hstep
    cases hst : AVM.memStore s.mem 2 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => simp [hst] at hstep
    | some m1 =>
      simp only [hst, AVM.StepResult.next.injEq] at hstep; subst hstep
      rw [hd0, UInt64.add_zero] at hst
      dsimp only [lowerOne] at hcode; rw [(hremap _).1 rfl] at hcode
      apply stepPost_mem hcode _ hlr hframe
      simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hst]
  case sb v b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hst : AVM.memStore s.mem 1 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => simp [hst] at hstep
    | some m1 =>
      simp only [hst, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hcode
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hst
        simp only [h0, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_mem hcode _ hlr hframe
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hst]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_mem hcode _ hlr hframe
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hst]
  case sw v b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hst : AVM.memStore s.mem 4 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => simp [hst] at hstep
    | some m1 =>
      simp only [hst, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hcode
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hst
        simp only [h0, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_mem hcode _ hlr hframe
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hst]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_mem hcode _ hlr hframe
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hst]
  case sd v b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hst : AVM.memStore s.mem 8 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => simp [hst] at hstep
    | some m1 =>
      simp only [hst, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hcode
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hst
        simp only [h0, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_mem hcode _ hlr hframe
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hst]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcode; rw [(hremap _).1 rfl] at hcode
        apply stepPost_mem hcode _ hlr hframe
        simp [AVM.dstep, Instr.sem, ← hmem, ← hframe, hst]

private theorem sim_branch {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .jmp .. | .beqz .. | .bnez .. | .beq .. | .bne .. | .bltu .. | .bgeu .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  case jmp tgt =>
    dsimp only [RB64.Instr.wf] at hwf
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hcode
    rw [wf_remapped_branch hremap rfl hwf] at hcode
    exact ⟨{ s' with pc := (remapTgt tgt).toNat },
      fiReachIn_dstep hcode rfl,
      Or.inr ⟨tgt, rfl, rfl, rfl⟩, hlr, hframe, hmem, rfl, rfl, rfl, rfl⟩
  all_goals
    dsimp only [RB64.Instr.wf] at hwf
    simp only [Bool.and_eq_true] at hwf
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hcode
    rw [wf_remapped_branch hremap rfl hwf.2] at hcode
    exact stepPost_br1 rfl hcode
      (by simp [AVM.dstep, Instr.sem, FastInterp.jmpSetTgt, ← hframe]) hlr hframe hmem

private theorem sim_intrinsic {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with | .select .. | .addc .. | .subb .. | .umulw .. => True | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    dsimp only [lowerOne] at hcode
    rw [(hremap _).1 rfl] at hcode
  case select d c a b =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hcode _ hlr hframe hmem
    simp [AVM.dstep, Instr.sem, ← hframe]
  case addc d0 d1 a b c =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set2 hcode _ hlr hframe hmem
    simp [AVM.dstep, Instr.sem, ← hframe]
  case subb d0 d1 a b c =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set2 hcode _ hlr hframe hmem
    simp [AVM.dstep, Instr.sem, ← hframe]
  case umulw d0 d1 a b =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set2 hcode _ hlr hframe hmem
    simp [AVM.dstep, Instr.sem, evalUmulw_64_eq, ← hframe]

/-! ## 5. Combined Non-Call/Ret/Trap `lowerOne` Simulation Dispatcher -/

theorem lowerOne_sim_nonCallRet {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {ins : RB64.Instr} {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hnoCall : ∀ fn ab rb, ins ≠ .bcall fn ab rb)
    (hnoRet : ∀ rb, ins ≠ .bret rb)
    (hnoTrap : ins ≠ .trap)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hcode : P.code[s'.pc]? = some (remap (lowerOne ins)))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  match ins with
  | .bcall fn ab rb => exact absurd rfl (hnoCall fn ab rb)
  | .bret rb => exact absurd rfl (hnoRet rb)
  | .trap => exact absurd rfl hnoTrap
  | .add .. | .sub .. | .and .. | .or .. | .xor .. | .sll .. | .srl .. | .sra ..
  | .mul .. | .rol .. | .ror .. | .slt .. | .sltu .. | .seq .. | .sne .. =>
    exact sim_alu64 trivial hrc hremap hcode hlr hframe hmem hstep
  | .addzw .. | .subzw .. | .mulzw .. | .sllzw .. | .srazw .. | .srlzw .. =>
    exact sim_zw trivial hrc hremap hcode hlr hframe hmem hstep
  | .addi .. | .andi .. | .ori .. | .xori .. | .slti .. | .sltiu ..
  | .addizw .. | .sllizw .. | .sraiw ..
  | .slli .. | .srli .. | .srai .. | .rori .. =>
    exact sim_imm trivial hrc hwf hremap hcode hlr hframe hmem hstep
  | .mov .. | .movi .. | .neg .. | .not ..
  | .sextb .. | .sexth .. | .sextw .. | .zexth .. | .zextw ..
  | .clz .. | .ctz .. | .cpop .. | .rev8 ..
  | .udivt .. | .uremt .. | .sdivt .. | .sremt .. | .udivz .. | .sdivz .. =>
    exact sim_unary_div trivial hrc hremap hcode hlr hframe hmem hstep
  | .lbu .. | .lhu .. | .lwu .. | .ld .. =>
    exact sim_load trivial hrc hwf hremap hcode hlr hframe hmem hstep
  | .sb .. | .sh .. | .sw .. | .sd .. =>
    exact sim_store trivial hrc hwf hremap hcode hlr hframe hmem hstep
  | .jmp .. | .beqz .. | .bnez .. | .beq .. | .bne .. | .bltu .. | .bgeu .. =>
    exact sim_branch trivial hrc hwf hremap hcode hlr hframe hmem hstep
  | .select .. | .addc .. | .subb .. | .umulw .. =>
    exact sim_intrinsic trivial hrc hremap hcode hlr hframe hmem hstep

end LeanQbe.T.FastInterp.RB64
