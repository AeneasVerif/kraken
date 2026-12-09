/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.LowerLemmasWord

/-!
# Per-Instruction Lowering Well-Formedness & Simulation (`RB64.LowerLemmasOp`)

Proves `<= std3` structural invariants (`lowerOne_nonempty`, `lowerOne_isTerminator`,
`lowerOne_tgt_sub`, `lowerOne_wf`) and forward lockstep simulation (`lowerOne_sim_nonCallRet`)
across all `RB64.Instr` constructors lowered by `RB64.lowerOne`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Shared Predicates & Code-Slice Helpers -/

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

/-- `code` contains the FastInterp instruction list `insns` contiguously starting at `base`. -/
@[expose] def FiCodeSliceAt (code : Array FastInterp.Instr) (base : Nat)
    (insns : List FastInterp.Instr) : Prop :=
  ∀ k, k < insns.length → code[base + k]? = insns[k]?

theorem fiCodeSliceAt_1 {code : Array FastInterp.Instr} {base : Nat} {i0 : FastInterp.Instr}
    (h : FiCodeSliceAt code base [i0]) : code[base]? = some i0 := by
  simpa using h 0 (by simp)

theorem fiCodeSliceAt_2 {code : Array FastInterp.Instr} {base : Nat}
    {i0 i1 : FastInterp.Instr} (h : FiCodeSliceAt code base [i0, i1]) :
    code[base]? = some i0 ∧ code[base + 1]? = some i1 :=
  ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp)⟩

theorem fiCodeSliceAt_3 {code : Array FastInterp.Instr} {base : Nat}
    {i0 i1 i2 : FastInterp.Instr} (h : FiCodeSliceAt code base [i0, i1, i2]) :
    code[base]? = some i0 ∧ code[base + 1]? = some i1 ∧ code[base + 2]? = some i2 :=
  ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp),
    by simpa using h 2 (by simp)⟩

theorem fiCodeSliceAt_map_1 {TgtOk : UInt32 → Prop}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (hremap : RemapCompatOn TgtOk remap remapTgt)
    {code : Array FastInterp.Instr} {base : Nat} {i0 : FastInterp.Instr}
    (h : FiCodeSliceAt code base ([i0].map remap))
    (ht0 : FastInterp.instrTgt? i0 = none := by rfl) :
    code[base]? = some i0 := by
  have h1 := fiCodeSliceAt_1 (by simpa using h)
  rwa [(hremap i0).1 ht0] at h1

theorem fiCodeSliceAt_map_1_tgt {TgtOk : UInt32 → Prop}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (hremap : RemapCompatOn TgtOk remap remapTgt)
    {code : Array FastInterp.Instr} {base : Nat} {i0 : FastInterp.Instr} {tgt : UInt32}
    (h : FiCodeSliceAt code base ([i0].map remap))
    (hok : TgtOk tgt)
    (ht0 : FastInterp.instrTgt? i0 = some tgt := by rfl) :
    code[base]? = some (FastInterp.jmpSetTgt i0 (remapTgt tgt)) := by
  have h1 := fiCodeSliceAt_1 (by simpa using h)
  rwa [(hremap i0).2 tgt ht0 hok] at h1

theorem fiCodeSliceAt_map_2 {TgtOk : UInt32 → Prop}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (hremap : RemapCompatOn TgtOk remap remapTgt)
    {code : Array FastInterp.Instr} {base : Nat} {i0 i1 : FastInterp.Instr}
    (h : FiCodeSliceAt code base ([i0, i1].map remap))
    (ht0 : FastInterp.instrTgt? i0 = none := by rfl)
    (ht1 : FastInterp.instrTgt? i1 = none := by rfl) :
    code[base]? = some i0 ∧ code[base + 1]? = some i1 := by
  have h1 := fiCodeSliceAt_2 (by simpa using h)
  rw [(hremap i0).1 ht0, (hremap i1).1 ht1] at h1
  exact h1

theorem fiCodeSliceAt_map_2_tgt {TgtOk : UInt32 → Prop}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (hremap : RemapCompatOn TgtOk remap remapTgt)
    {code : Array FastInterp.Instr} {base : Nat} {i0 i1 : FastInterp.Instr} {tgt : UInt32}
    (h : FiCodeSliceAt code base ([i0, i1].map remap))
    (hok : TgtOk tgt)
    (ht0 : FastInterp.instrTgt? i0 = none := by rfl)
    (ht1 : FastInterp.instrTgt? i1 = some tgt := by rfl) :
    code[base]? = some i0 ∧ code[base + 1]? = some (FastInterp.jmpSetTgt i1 (remapTgt tgt)) := by
  have h1 := fiCodeSliceAt_2 (by simpa using h)
  rw [(hremap i0).1 ht0, (hremap i1).2 tgt ht1 hok] at h1
  exact h1

theorem fiCodeSliceAt_map_3 {TgtOk : UInt32 → Prop}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (hremap : RemapCompatOn TgtOk remap remapTgt)
    {code : Array FastInterp.Instr} {base : Nat} {i0 i1 i2 : FastInterp.Instr}
    (h : FiCodeSliceAt code base ([i0, i1, i2].map remap))
    (ht0 : FastInterp.instrTgt? i0 = none := by rfl)
    (ht1 : FastInterp.instrTgt? i1 = none := by rfl)
    (ht2 : FastInterp.instrTgt? i2 = none := by rfl) :
    code[base]? = some i0 ∧ code[base + 1]? = some i1 ∧ code[base + 2]? = some i2 := by
  have h1 := fiCodeSliceAt_3 (by simpa using h)
  rw [(hremap i0).1 ht0, (hremap i1).1 ht1, (hremap i2).1 ht2] at h1
  exact h1

/-- Post-step relation for non-`bcall`/non-`bret` instructions/windows. -/
@[expose] def StepPost (P : FastInterp.Prog) (rNs pNs bound fiSteps : Nat)
    (nextPc : Nat) (remapTgt : UInt32 → UInt32) (tgtMatch : UInt32 → Prop)
    (s s₁ s' : AVM.State) : Prop :=
  ∃ s₁' : AVM.State,
    FiReachIn P fiSteps s' s₁' ∧
    ((s₁.pc = nextPc ∧ s₁'.pc = s'.pc + fiSteps) ∨
      ∃ tgt, tgtMatch tgt ∧ s₁.pc = tgt.toNat ∧ s₁'.pc = (remapTgt tgt).toNat) ∧
    s₁.frame.length = rNs ∧
    s₁'.frame.length = pNs ∧
    FrameAgreeBelow bound s₁.frame s₁'.frame ∧
    s₁.mem = s₁'.mem ∧
    s₁.retCount = s.retCount ∧
    s₁'.retCount = s'.retCount ∧
    s₁.stk = s.stk ∧
    s₁'.stk = s'.stk

/-! ## 2. `privFree`, Non-Emptiness, Terminator, Target & Well-Formedness of `lowerOne` -/

theorem privFree_of_wf {fns : Array RB64.FnInfo} {caller : RB64.FnInfo} {ins : RB64.Instr}
    (h : ins.wf fns caller = true) :
    ins.privFree fns { caller with privBase := caller.numSlots } = true := by
  cases ins <;> simp only [RB64.Instr.wf, RB64.Instr.privFree, Bool.and_eq_true] at h ⊢
  all_goals first | exact h | exact h.1 | exact rfl

theorem lowerOne_nonempty (scratch : Slot) (ins : RB64.Instr) :
    0 < (lowerOne scratch ins).length := by
  cases ins <;> dsimp only [lowerOne]
  all_goals try split
  all_goals try split
  all_goals exact Nat.zero_lt_succ _

theorem lowerOne_isTerminator {scratch : Slot} {ins : RB64.Instr}
    (h : ins.isTerminator = true) :
    ∃ fi, lowerOne scratch ins = [fi] ∧ fi.isTerminator = true := by
  cases ins <;> first
    | exact ⟨.jmp _, rfl, rfl⟩
    | exact ⟨.ret _, rfl, rfl⟩
    | exact ⟨.trap, rfl, rfl⟩
    | cases h

theorem lowerOne_tgt_sub {scratch : Slot} {ins : RB64.Instr} {fi : FastInterp.Instr}
    {tgt : UInt32} (hmem : fi ∈ lowerOne scratch ins)
    (ht : FastInterp.instrTgt? fi = some tgt) :
    ins.tgt? = some tgt := by
  cases ins <;> dsimp only [lowerOne] at hmem
  all_goals try (split at hmem)
  all_goals try (split at hmem)
  all_goals simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  all_goals rcases hmem with rfl | hmem
  all_goals try (rcases hmem with rfl | hmem)
  all_goals try (rcases hmem with rfl)
  all_goals first
    | exact ht
    | cases ht

private theorem u8_lit_wf_simp :
    (0 : UInt8).toNat = 0 ∧ (1 : UInt8).toNat = 1 ∧ (2 : UInt8).toNat = 2 ∧
    (6 : UInt8).toNat = 6 ∧ (9 : UInt8).toNat = 9 ∧ (32 : UInt8).toNat = 32 ∧
    (48 : UInt8).toNat = 48 ∧ (56 : UInt8).toNat = 56 ∧ (64 : UInt8).toNat = 64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem wf_remapped_branch {rFn : RB64.FnInfo}
    {remap : FastInterp.Instr → FastInterp.Instr}
    {remapTgt : UInt32 → UInt32} {fi : FastInterp.Instr} {tgt : UInt32}
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (ht : FastInterp.instrTgt? fi = some tgt)
    (htr : RB64.tgtInRange rFn tgt = true) :
    remap fi = FastInterp.jmpSetTgt fi (remapTgt tgt) :=
  (hremap fi).2 tgt ht htr

theorem lowerOne_wf {rFns : Array RB64.FnInfo} {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (hwf : ins.wf rFns rFn = true)
    (hcompat : FnsCompat rFns pFns)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hrc : pFn.retCount = rFn.retCount)
    (hscr : needsScratch ins = true → scratch.toNat < pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (htgt : ∀ t, RB64.tgtInRange rFn t = true → FastInterp.tgtInRange pFn (remapTgt t) = true) :
    ∀ fi ∈ lowerOne scratch ins, (remap fi).wf pFns pFn = true := by
  have hrc_nat : pFn.retCount.toNat = rFn.retCount.toNat := congrArg UInt16.toNat hrc
  have hu := u8_lit_wf_simp
  intro fi hmem
  cases ins with
  | bcall fnIdx ab rb =>
    dsimp only [lowerOne] at hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
    rw [(hremap _).1 rfl]
    simp only [RB64.Instr.wf, FastInterp.Instr.wf] at hwf ⊢
    cases hget : rFns[fnIdx.toNat]? with
    | none => simp [hget] at hwf
    | some rC =>
      rw [hget] at hwf
      obtain ⟨pC, hpC, har, hret⟩ := hcompat _ rC hget
      rw [hpC]
      have har' : pC.arity.toNat = rC.arity.toNat := congrArg UInt16.toNat har
      have hret' : pC.retCount.toNat = rC.retCount.toNat := congrArg UInt16.toNat hret
      simp only [Bool.and_eq_true, decide_eq_true_eq, har', hret'] at hwf ⊢
      omega
  | bret rb =>
    dsimp only [lowerOne] at hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
    rw [(hremap _).1 rfl]
    simp only [RB64.Instr.wf, FastInterp.Instr.wf, decide_eq_true_eq, hrc_nat] at hwf ⊢
    omega
  | trap =>
    dsimp only [lowerOne] at hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
    rw [(hremap _).1 rfl]; rfl
  | jmp tgt =>
    dsimp only [lowerOne] at hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
    simp only [RB64.Instr.wf] at hwf
    rw [wf_remapped_branch hremap rfl hwf]
    exact htgt tgt hwf
  | beqz c tgt | bnez c tgt =>
    dsimp only [lowerOne] at hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
    simp only [RB64.Instr.wf, Bool.and_eq_true] at hwf
    rw [wf_remapped_branch hremap rfl hwf.2]
    simp only [FastInterp.jmpSetTgt, FastInterp.Instr.wf, Bool.and_eq_true,
      decide_eq_true_eq, htgt tgt hwf.2, and_true] at hwf ⊢
    omega
  | beq a b tgt | bne a b tgt | bltu a b tgt | bgeu a b tgt =>
    dsimp only [lowerOne] at hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
    simp only [RB64.Instr.wf, Bool.and_eq_true] at hwf
    rw [wf_remapped_branch hremap rfl hwf.2]
    simp only [FastInterp.jmpSetTgt, FastInterp.Instr.wf, Bool.and_eq_true,
      decide_eq_true_eq, htgt tgt hwf.2, and_true] at hwf ⊢
    omega
  | blt a b tgt | bge a b tgt =>
    dsimp only [lowerOne] at hmem
    have hsc := hscr rfl
    simp only [RB64.Instr.wf, Bool.and_eq_true] at hwf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl
    · rw [(hremap _).1 rfl]
      simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq, hu] at hwf ⊢
      omega
    · rw [wf_remapped_branch hremap rfl hwf.2]
      simp only [FastInterp.jmpSetTgt, FastInterp.Instr.wf, Bool.and_eq_true,
        decide_eq_true_eq, htgt tgt hwf.2]
      exact ⟨hsc, trivial⟩
  | sh v b disp =>
    dsimp only [lowerOne] at hmem
    by_cases h0 : (disp == 0) = true
    · simp only [h0, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
      rw [(hremap _).1 rfl]
      simp only [RB64.Instr.wf, FastInterp.Instr.wf, Bool.and_eq_true,
        decide_eq_true_eq] at hwf ⊢
      omega
    · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
      have hne0 : (disp != 0) = true := by simp [bne, h0f]
      have hsc := hscr hne0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff,
        or_false] at hmem
      rcases hmem with rfl | rfl <;>
        (rw [(hremap _).1 rfl]
         simp only [RB64.Instr.wf, FastInterp.Instr.wf, Bool.and_eq_true,
           decide_eq_true_eq] at hwf ⊢
         omega)
  | _ =>
    dsimp only [lowerOne] at hmem
    all_goals try (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem)
    all_goals try (split at hmem)
    all_goals try (split at hmem)
    all_goals try (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem)
    all_goals try (rcases hmem with rfl | hmem)
    all_goals try (rcases hmem with rfl | hmem)
    all_goals try subst hmem
    all_goals
      rw [(hremap _).1 rfl]
      simp only [RB64.Instr.wf, FastInterp.Instr.wf, Bool.and_eq_true,
        decide_eq_true_eq, hu] at hwf ⊢
      omega

/-! ## 3. Shared Single-Op Step Lemmas -/

private theorem stepPost_set1 {P : FastInterp.Prog} {rNs pNs bound : Nat}
    {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {d : Slot} {v : UInt64} {fi : FastInterp.Instr}
    (hcode : P.code[s'.pc]? = some fi)
    (hdstep : AVM.dstep P fi.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v })
    (hlr : s.frame.length = rNs) (hlp : s'.frame.length = pNs)
    (hagree : FrameAgreeBelow bound s.frame s'.frame) (hmem : s.mem = s'.mem) :
    StepPost P rNs pNs bound 1 (s.pc + 1) remapTgt tgtMatch s
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } s' :=
  ⟨{ s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v },
    fiReachIn_dstep hcode hdstep, Or.inl ⟨rfl, rfl⟩,
    by simp [frameSet_length, hlr], by simp [frameSet_length, hlp],
    frameAgreeBelow_frameSet_both hagree d v, hmem, rfl, rfl, rfl, rfl⟩

private theorem stepPost_set2 {P : FastInterp.Prog} {rNs pNs bound : Nat}
    {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {d0 d1 : Slot} {v0 v1 : UInt64} {fi : FastInterp.Instr}
    (hcode : P.code[s'.pc]? = some fi)
    (hdstep : AVM.dstep P fi.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet (AVM.frameSet s'.frame d0 v0) d1 v1 })
    (hlr : s.frame.length = rNs) (hlp : s'.frame.length = pNs)
    (hagree : FrameAgreeBelow bound s.frame s'.frame) (hmem : s.mem = s'.mem) :
    StepPost P rNs pNs bound 1 (s.pc + 1) remapTgt tgtMatch s
      { s with pc := s.pc + 1, frame := AVM.frameSet (AVM.frameSet s.frame d0 v0) d1 v1 } s' :=
  ⟨{ s' with pc := s'.pc + 1, frame := AVM.frameSet (AVM.frameSet s'.frame d0 v0) d1 v1 },
    fiReachIn_dstep hcode hdstep, Or.inl ⟨rfl, rfl⟩,
    by simp [frameSet_length, hlr], by simp [frameSet_length, hlp],
    frameAgreeBelow_frameSet_both (frameAgreeBelow_frameSet_both hagree d0 v0) d1 v1,
    hmem, rfl, rfl, rfl, rfl⟩

private theorem stepPost_mem {P : FastInterp.Prog} {rNs pNs bound : Nat}
    {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {m1 : Mem 64} {fi : FastInterp.Instr}
    (hcode : P.code[s'.pc]? = some fi)
    (hdstep : AVM.dstep P fi.sem s' = .next { s' with pc := s'.pc + 1, mem := m1 })
    (hlr : s.frame.length = rNs) (hlp : s'.frame.length = pNs)
    (hagree : FrameAgreeBelow bound s.frame s'.frame) :
    StepPost P rNs pNs bound 1 (s.pc + 1) remapTgt tgtMatch s
      { s with pc := s.pc + 1, mem := m1 } s' :=
  ⟨{ s' with pc := s'.pc + 1, mem := m1 },
    fiReachIn_dstep hcode hdstep, Or.inl ⟨rfl, rfl⟩,
    hlr, hlp, hagree, rfl, rfl, rfl, rfl, rfl⟩

private theorem stepPost_br1 {P : FastInterp.Prog} {rNs pNs bound : Nat}
    {remapTgt : UInt32 → UInt32} {ins : RB64.Instr}
    {s s' : AVM.State} {c : Bool} {tgt : UInt32} {fi : FastInterp.Instr}
    (htgt : ins.tgt? = some tgt)
    (hcode : P.code[s'.pc]? = some fi)
    (hdstep : AVM.dstep P fi.sem s' =
      .next { s' with pc := if c then (remapTgt tgt).toNat else s'.pc + 1 })
    (hlr : s.frame.length = rNs) (hlp : s'.frame.length = pNs)
    (hagree : FrameAgreeBelow bound s.frame s'.frame) (hmem : s.mem = s'.mem) :
    StepPost P rNs pNs bound 1 (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s
      { s with pc := if c then tgt.toNat else s.pc + 1 } s' := by
  refine ⟨{ s' with pc := if c then (remapTgt tgt).toNat else s'.pc + 1 },
    fiReachIn_dstep hcode hdstep, ?_, hlr, hlp, hagree, hmem, rfl, rfl, rfl, rfl⟩
  cases c
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨tgt, htgt, rfl, rfl⟩

/-! ## 4. Per-Family `lowerOne` Simulation Lemmas -/

private theorem sim_alu64 {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .add .. | .sub .. | .and .. | .or .. | .xor .. | .sll .. | .srl .. | .sra ..
      | .mul .. | .rol .. | .ror .. | .slt .. | .sltu .. | .seq .. | .sne .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    dsimp only [lowerOne] at hslice ⊢
    have hc := fiCodeSliceAt_map_1 hremap hslice
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep
    subst hstep
    apply stepPost_set1 hc _ hlr hlp hagree hmem
    simp only [AVM.dstep, Instr.sem, hga, hgb, lower_u64_and_mask64, u64_mod_64_eq_and_63,
      evalAshr_64_eq, evalRotl_64_eq, evalRotr_64_eq, evalCmp, evalCmpBool, sext64_0,
      decide_eq_true_eq]

private theorem sim_zw {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .addzw .. | .subzw .. | .mulzw .. | .sllzw .. | .srazw .. | .srlzw .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    dsimp only [lowerOne] at hslice ⊢
    have hc := fiCodeSliceAt_map_1 hremap hslice
  case srlzw d a b =>
    simp only [RB64.step, hrc] at hstep
    split at hstep
    · cases hstep
      apply stepPost_set1 hc _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, hga, hgb, u64_mod_32_eq_and_31]
    · cases hstep
  all_goals
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep
    subst hstep
    apply stepPost_set1 hc _ hlr hlp hagree hmem
    simp only [AVM.dstep, Instr.sem, hga, hgb, u64_mod_32_eq_and_31, evalAshr_32_eq]

private theorem sim_imm {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .addi .. | .andi .. | .ori .. | .xori .. | .slti .. | .sltiu ..
      | .addizw .. | .sllizw .. | .sraizw .. | .srlizw ..
      | .slli .. | .srli .. | .srai .. | .rori .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    have hga := frameAgreeBelow_frameGet hagree hpb.2
  case addi d a imm =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    by_cases h1 : imm ≤ mask32
    · simp only [h1, ↓reduceIte] at hslice ⊢
      apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, hga, lower_u64_and_mask64]
    · by_cases h2 : (0 - imm) ≤ mask32
      · simp only [h1, h2, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp only [AVM.dstep, Instr.sem, hga, lower_u64_and_mask64, u64_sub_neg_eq_add]
      · simp only [h1, h2, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp only [AVM.dstep, Instr.sem, hga, lower_u64_and_mask64]
  case xori d a imm =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    by_cases hm : (imm == mask64) = true
    · simp only [hm, ↓reduceIte] at hslice ⊢
      have himm : imm = mask64 := beq_iff_eq.mp hm
      apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, hga, himm, lower_u64_and_mask64, u64_xor_mask64_eq_not]
    · have hmf : (imm == mask64) = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
      apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, hga]
  case sltiu d a imm =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    by_cases h1 : (imm == 1) = true
    · simp only [h1, ↓reduceIte] at hslice ⊢
      have himm : imm = 1 := beq_iff_eq.mp h1
      apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, hga, himm, evalCmp, evalCmpBool, u64_lt_one_iff_eq_zero]
    · have h1f : (imm == 1) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
      apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, hga, evalCmp, evalCmpBool, decide_eq_true_eq]
  case sraizw d a amt =>
    simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hd_lt : d.toNat < s'.frame.length := by omega
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2 hremap hslice
    let v1 := evalAshrI amt 32 mask64 (AVM.frameGet s'.frame a)
    let sm : AVM.State := { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v1 }
    have hr1 : FiReachIn P 1 s' sm := fiReachIn_dstep hc0 (by simp [AVM.dstep, Instr.sem, v1, sm])
    have hr2 : FiReachIn P 1 sm
        { s' with pc := s'.pc + 2, frame := AVM.frameSet s'.frame d (v1 &&& mask32) } := by
      apply fiReachIn_dstep (by simpa [sm] using hc1)
      simp only [AVM.dstep, Instr.sem, sm, frameGet_frameSet_self _ hd_lt, frameSet_frameSet_self]
    refine ⟨{ s' with pc := s'.pc + 2, frame := AVM.frameSet s'.frame d (v1 &&& mask32) },
      fiReachIn_trans hr1 hr2, Or.inl ⟨rfl, rfl⟩,
      by simp [frameSet_length, hlr], by simp [frameSet_length, hlp], ?_, hmem, rfl, rfl, rfl, rfl⟩
    rw [show v1 &&& mask32 = evalSraizw amt (AVM.frameGet s.frame a) by
      dsimp only [v1]; rw [← hga, evalAshrI_32_trunc_eq hwf.2]]
    exact frameAgreeBelow_frameSet_both hagree d _
  case srlizw d a amt =>
    simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [RB64.step, hrc] at hstep
    split at hstep
    · cases hstep
      dsimp only [lowerOne] at hslice ⊢
      apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, hga, u8_and_31_of_lt hwf.2]
    · cases hstep
  all_goals
    simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
    simp only [AVM.dstep, Instr.sem, hga, lower_u64_and_mask64, u64_add_and_mask32,
      evalCmp, evalCmpBool, sext64_0, decide_eq_true_eq]
    try rw [u8_and_31_of_lt hwf.2]
    try rw [u8_and_63_of_lt hwf.2]
    try rw [evalAshrI_0_eq hwf.2]
    try rw [evalRotrI_64_eq hwf.2]

private theorem sim_unary_div {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .mov .. | .movi .. | .neg .. | .not ..
      | .sextb .. | .sexth .. | .sextw .. | .zexth .. | .zextw ..
      | .clz .. | .ctz .. | .cpop .. | .rev8 ..
      | .udivt .. | .uremt .. | .sdivt .. | .sremt .. | .udivz .. | .sdivz .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    dsimp only [lowerOne] at hslice ⊢
    have hc := fiCodeSliceAt_map_1 hremap hslice
  case movi d imm =>
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    exact stepPost_set1 hc rfl hlr hlp hagree hmem
  case udivt d a b =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc] at hstep
    split at hstep
    · cases hstep
    · next hne =>
      have hnef : (AVM.frameGet s.frame b == 0) = false := Bool.eq_false_iff.mpr hne
      cases hstep
      apply stepPost_set1 hc _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, ← hga, ← hgb, hnef, Bool.false_eq_true, ↓reduceIte]
  case uremt d a b =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc] at hstep
    split at hstep
    · cases hstep
    · next hne =>
      have hnef : (AVM.frameGet s.frame b == 0) = false := Bool.eq_false_iff.mpr hne
      cases hstep
      apply stepPost_set1 hc _ hlr hlp hagree hmem
      simp only [AVM.dstep, Instr.sem, ← hga, ← hgb, hnef, Bool.false_eq_true, ↓reduceIte]
  case sdivt d a b sh m =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc] at hstep
    cases he : evalSdiv sh m (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => simp [he] at hstep
    | some v =>
      simp only [he, AVM.StepResult.next.injEq] at hstep; subst hstep
      apply stepPost_set1 hc _ hlr hlp hagree hmem
      simp [AVM.dstep, Instr.sem, ← hga, ← hgb, he]
  case sremt d a b sh m =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc] at hstep
    cases he : evalSrem sh m (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => simp [he] at hstep
    | some v =>
      simp only [he, AVM.StepResult.next.injEq] at hstep; subst hstep
      apply stepPost_set1 hc _ hlr hlp hagree hmem
      simp [AVM.dstep, Instr.sem, ← hga, ← hgb, he]
  case udivz d a b =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hc _ hlr hlp hagree hmem
    simp [AVM.dstep, Instr.sem, hga, hgb]
  case sdivz d a b sh m =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hc _ hlr hlp hagree hmem
    simp [AVM.dstep, Instr.sem, hga, hgb]
  case rev8 d a =>
    have hga := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hc _ hlr hlp hagree hmem
    simp only [AVM.dstep, Instr.sem, hga, show (0 : UInt8).toUInt64 = 0 from rfl]
    have hshr0 : bswap64 (AVM.frameGet s'.frame a) >>> (0 : UInt64) =
        bswap64 (AVM.frameGet s'.frame a) := by apply UInt64.eq_of_toBitVec_eq; simp
    rw [hshr0]
  all_goals
    have hga := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hc _ hlr hlp hagree hmem
    simp only [AVM.dstep, Instr.sem, hga, id_eq, lower_u64_and_mask64,
      evalSext_56_eq, evalSext_48_eq, evalSext_32_eq, zext16, zext32,
      evalCtz_64_eq, show (0 : UInt8).toUInt64 = 0 from rfl, UInt64.sub_zero]

private theorem sim_load_sext2 {P : FastInterp.Prog} {rNs pNs bound : Nat}
    {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {d : Slot} {sh : UInt8}
    {fi0 : FastInterp.Instr} {ext : UInt64 → UInt64} {v : UInt64}
    (hext : evalSext sh mask64 v = ext v)
    (hd_lt : d.toNat < s'.frame.length)
    (hc0 : P.code[s'.pc]? = some fi0)
    (hc1 : P.code[s'.pc + 1]? = some (.sext d d sh mask64))
    (hd0 : AVM.dstep P fi0.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v })
    (hlr : s.frame.length = rNs) (hlp : s'.frame.length = pNs)
    (hagree : FrameAgreeBelow bound s.frame s'.frame) (hmem : s.mem = s'.mem) :
    StepPost P rNs pNs bound 2 (s.pc + 1) remapTgt tgtMatch s
      { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d (ext v) } s' := by
  let sm : AVM.State := { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v }
  have hr1 : FiReachIn P 1 s' sm := fiReachIn_dstep hc0 hd0
  have hr2 : FiReachIn P 1 sm
      { s' with pc := s'.pc + 2, frame := AVM.frameSet s'.frame d (ext v) } := by
    apply fiReachIn_dstep (by simpa [sm] using hc1)
    simp only [AVM.dstep, Instr.sem, sm, frameGet_frameSet_self _ hd_lt, frameSet_frameSet_self,
      hext]
  exact ⟨{ s' with pc := s'.pc + 2, frame := AVM.frameSet s'.frame d (ext v) },
    fiReachIn_trans hr1 hr2, Or.inl ⟨rfl, rfl⟩,
    by simp [frameSet_length, hlr], by simp [frameSet_length, hlp],
    frameAgreeBelow_frameSet_both hagree d (ext v), hmem, rfl, rfl, rfl, rfl⟩

private theorem sim_load {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .lb .. | .lh .. | .lw .. | .lbu .. | .lhu .. | .lwu .. | .ld .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
  case lbu d b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + disp) 0xff with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, id_eq, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]
  case lwu d b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 4 false (AVM.frameGet s.frame b + disp) mask32 with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, id_eq, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]
  case ld d b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 8 false (AVM.frameGet s.frame b + disp) mask64 with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, id_eq, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]
  case lhu d b disp =>
    have hd_lt : d.toNat < s'.frame.length := by omega
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 2 false (AVM.frameGet s.frame b + disp) 0xffff with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, id_eq, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hslice ⊢
        apply stepPost_set1 (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree hmem
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2 hremap hslice
        let addr := AVM.frameGet s.frame b + disp
        let sm : AVM.State := { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d addr }
        have hr1 : FiReachIn P 1 s' sm := fiReachIn_dstep hc0 (by
          simp [AVM.dstep, Instr.sem, ← hgb, lower_u64_and_mask64, addr, sm])
        have hr2 : FiReachIn P 1 sm
            { s' with pc := s'.pc + 2, frame := AVM.frameSet s'.frame d v } := by
          apply fiReachIn_dstep (by simpa [sm] using hc1)
          simp [AVM.dstep, Instr.sem, sm, frameGet_frameSet_self _ hd_lt, frameSet_frameSet_self,
            ← hmem, addr, hld]
        exact ⟨{ s' with pc := s'.pc + 2, frame := AVM.frameSet s'.frame d v },
          fiReachIn_trans hr1 hr2, Or.inl ⟨rfl, rfl⟩,
          by simp [frameSet_length, hlr], by simp [frameSet_length, hlp],
          frameAgreeBelow_frameSet_both hagree d v, hmem, rfl, rfl, rfl, rfl⟩
  case lb d b disp =>
    have hd_lt : d.toNat < s'.frame.length := by omega
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + disp) 0xff with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hslice ⊢
        obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2 hremap hslice
        exact sim_load_sext2 (evalSext_56_eq v) hd_lt hc0 hc1
          (by simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]) hlr hlp hagree hmem
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2 hremap hslice
        exact sim_load_sext2 (evalSext_56_eq v) hd_lt hc0 hc1
          (by simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]) hlr hlp hagree hmem
  case lw d b disp =>
    have hd_lt : d.toNat < s'.frame.length := by omega
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 4 false (AVM.frameGet s.frame b + disp) mask32 with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hslice ⊢
        obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2 hremap hslice
        exact sim_load_sext2 (evalSext_32_eq v) hd_lt hc0 hc1
          (by simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]) hlr hlp hagree hmem
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2 hremap hslice
        exact sim_load_sext2 (evalSext_32_eq v) hd_lt hc0 hc1
          (by simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]) hlr hlp hagree hmem
  case lh d b disp =>
    have hd_lt : d.toNat < s'.frame.length := by omega
    simp only [RB64.step, hrc] at hstep
    cases hld : AVM.memLoad s.mem 2 false (AVM.frameGet s.frame b + disp) 0xffff with
    | none => simp [hld] at hstep
    | some v =>
      simp only [hld, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hld
        simp only [h0, ↓reduceIte] at hslice ⊢
        obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2 hremap hslice
        exact sim_load_sext2 (evalSext_48_eq v) hd_lt hc0 hc1
          (by simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, hld]) hlr hlp hagree hmem
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        obtain ⟨hc0, hc1, hc2⟩ := fiCodeSliceAt_map_3 hremap hslice
        let addr := AVM.frameGet s.frame b + disp
        let sm1 : AVM.State := { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d addr }
        let sm2 : AVM.State := { s' with pc := s'.pc + 2, frame := AVM.frameSet s'.frame d v }
        have hr1 : FiReachIn P 1 s' sm1 := fiReachIn_dstep hc0 (by
          simp [AVM.dstep, Instr.sem, ← hgb, lower_u64_and_mask64, addr, sm1])
        have hr2 : FiReachIn P 1 sm1 sm2 := by
          apply fiReachIn_dstep (by simpa [sm1] using hc1)
          simp [AVM.dstep, Instr.sem, sm1, sm2, frameGet_frameSet_self _ hd_lt,
            frameSet_frameSet_self, ← hmem, addr, hld]
        have hr3 : FiReachIn P 1 sm2
            { s' with pc := s'.pc + 3, frame := AVM.frameSet s'.frame d (sext16U v) } := by
          apply fiReachIn_dstep (by simpa [sm2] using hc2)
          simp [AVM.dstep, Instr.sem, sm2, frameGet_frameSet_self _ hd_lt, frameSet_frameSet_self,
            evalSext_48_eq]
        exact ⟨{ s' with pc := s'.pc + 3, frame := AVM.frameSet s'.frame d (sext16U v) },
          fiReachIn_trans (fiReachIn_trans hr1 hr2) hr3, Or.inl ⟨rfl, rfl⟩,
          by simp [frameSet_length, hlr], by simp [frameSet_length, hlp],
          frameAgreeBelow_frameSet_both hagree d (sext16U v), hmem, rfl, rfl, rfl, rfl⟩

private theorem sim_store {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with | .sb .. | .sh .. | .sw .. | .sd .. => True | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hscr : needsScratch ins = true → scratch.toNat < pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    have hgv := frameAgreeBelow_frameGet hagree hpb.1
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
  case sh v b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hst : AVM.memStore s.mem 2 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => simp [hst] at hstep
    | some m1 =>
      simp only [hst, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hst
        simp only [h0, ↓reduceIte] at hslice ⊢
        apply stepPost_mem (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, ← hgv, hst]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        have hne0 : (disp != 0) = true := by simp [bne, h0f]
        have hscr_lt : scratch.toNat < s'.frame.length := by rw [hlp]; exact hscr hne0
        have hv_ne : scratch.toNat ≠ v.toNat := by omega
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2 hremap hslice
        let addr := AVM.frameGet s.frame b + disp
        let sm : AVM.State :=
          { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame scratch addr }
        have hr1 : FiReachIn P 1 s' sm := fiReachIn_dstep hc0 (by
          simp [AVM.dstep, Instr.sem, ← hgb, lower_u64_and_mask64, addr, sm])
        have hr2 : FiReachIn P 1 sm
            { s' with pc := s'.pc + 2
                      frame := AVM.frameSet s'.frame scratch addr
                      mem := m1 } := by
          apply fiReachIn_dstep (by simpa [sm] using hc1)
          simp [AVM.dstep, Instr.sem, sm, frameGet_frameSet_self _ hscr_lt,
            frameGet_frameSet_ne _ hv_ne, ← hgv, ← hmem, addr, hst]
        exact ⟨{ s' with pc := s'.pc + 2, frame := AVM.frameSet s'.frame scratch addr, mem := m1 },
          fiReachIn_trans hr1 hr2, Or.inl ⟨rfl, rfl⟩,
          hlr, by simp [frameSet_length, hlp],
          frameAgreeBelow_frameSet_ge_right hagree (Nat.le_refl _) addr, rfl, rfl, rfl, rfl, rfl⟩
  case sb v b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hst : AVM.memStore s.mem 1 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => simp [hst] at hstep
    | some m1 =>
      simp only [hst, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hst
        simp only [h0, ↓reduceIte] at hslice ⊢
        apply stepPost_mem (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, ← hgv, hst]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        apply stepPost_mem (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, ← hgv, hst]
  case sw v b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hst : AVM.memStore s.mem 4 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => simp [hst] at hstep
    | some m1 =>
      simp only [hst, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hst
        simp only [h0, ↓reduceIte] at hslice ⊢
        apply stepPost_mem (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, ← hgv, hst]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        apply stepPost_mem (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, ← hgv, hst]
  case sd v b disp =>
    simp only [RB64.step, hrc] at hstep
    cases hst : AVM.memStore s.mem 8 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => simp [hst] at hstep
    | some m1 =>
      simp only [hst, AVM.StepResult.next.injEq] at hstep; subst hstep
      dsimp only [lowerOne] at hslice ⊢
      by_cases h0 : (disp == 0) = true
      · have hd0 : disp = 0 := beq_iff_eq.mp h0
        rw [hd0, UInt64.add_zero] at hst
        simp only [h0, ↓reduceIte] at hslice ⊢
        apply stepPost_mem (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, ← hgv, hst]
      · have h0f : (disp == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
        apply stepPost_mem (fiCodeSliceAt_map_1 hremap hslice) _ hlr hlp hagree
        simp [AVM.dstep, Instr.sem, ← hmem, ← hgb, ← hgv, hst]

private theorem sim_branch_signed {P : FastInterp.Prog} {rNs pNs bound : Nat}
    {remapTgt : UInt32 → UInt32} {ins : RB64.Instr} {s s' : AVM.State}
    {scratch a b : Slot} {o : CmpCode} {tgt : UInt32} {cond : Bool}
    (htgt : ins.tgt? = some tgt)
    (hcond : evalCmpBool o 0 (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame b) = cond)
    (hscr_lt : scratch.toNat < s'.frame.length)
    (hscr_ge : bound ≤ scratch.toNat)
    (hc0 : P.code[s'.pc]? = some (.cmp o scratch a b 0))
    (hc1 : P.code[s'.pc + 1]? = some (.jnz scratch (remapTgt tgt)))
    (hlr : s.frame.length = rNs) (hlp : s'.frame.length = pNs)
    (hagree : FrameAgreeBelow bound s.frame s'.frame) (hmem : s.mem = s'.mem) :
    StepPost P rNs pNs bound 2 (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s
      { s with pc := if cond then tgt.toNat else s.pc + 1 } s' := by
  let cv : UInt64 := if cond then 1 else 0
  let sm : AVM.State := { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame scratch cv }
  have hr1 : FiReachIn P 1 s' sm := fiReachIn_dstep hc0 (by
    simp [AVM.dstep, Instr.sem, evalCmp, hcond, cv, sm])
  have hcv : (cv != 0) = cond := by cases cond <;> decide
  have hr2 : FiReachIn P 1 sm
      { sm with pc := if cond then (remapTgt tgt).toNat else s'.pc + 2 } := by
    apply fiReachIn_dstep (by simpa [sm] using hc1)
    simp [AVM.dstep, Instr.sem, sm, frameGet_frameSet_self _ hscr_lt, hcv]
  refine ⟨{ sm with pc := if cond then (remapTgt tgt).toNat else s'.pc + 2 },
    fiReachIn_trans hr1 hr2, ?_, hlr, by simp [sm, frameSet_length, hlp],
    frameAgreeBelow_frameSet_ge_right hagree hscr_ge cv, hmem, rfl, rfl, rfl, rfl⟩
  cases cond
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨tgt, htgt, rfl, rfl⟩

private theorem sim_branch {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .jmp .. | .beqz .. | .bnez .. | .beq .. | .bne ..
      | .blt .. | .bge .. | .bltu .. | .bgeu .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hscr : needsScratch ins = true → scratch.toNat < pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  case jmp tgt =>
    simp only [RB64.Instr.wf] at hwf
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    have hc := fiCodeSliceAt_map_1_tgt hremap hslice hwf
    exact ⟨{ s' with pc := (remapTgt tgt).toNat },
      fiReachIn_dstep hc rfl,
      Or.inr ⟨tgt, rfl, rfl, rfl⟩, hlr, hlp, hagree, hmem, rfl, rfl, rfl, rfl⟩
  case beqz c tgt =>
    simp only [RB64.Instr.wf, Bool.and_eq_true] at hwf
    simp only [RB64.Instr.privFree, decide_eq_true_eq] at hpb
    have hgc := frameAgreeBelow_frameGet hagree hpb
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    have hc := fiCodeSliceAt_map_1_tgt hremap hslice hwf.2
    exact stepPost_br1 (ins := .beqz c tgt) rfl hc
      (by simp [AVM.dstep, Instr.sem, FastInterp.jmpSetTgt, hgc]) hlr hlp hagree hmem
  case bnez c tgt =>
    simp only [RB64.Instr.wf, Bool.and_eq_true] at hwf
    simp only [RB64.Instr.privFree, decide_eq_true_eq] at hpb
    have hgc := frameAgreeBelow_frameGet hagree hpb
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    have hc := fiCodeSliceAt_map_1_tgt hremap hslice hwf.2
    exact stepPost_br1 (ins := .bnez c tgt) rfl hc
      (by simp [AVM.dstep, Instr.sem, FastInterp.jmpSetTgt, hgc]) hlr hlp hagree hmem
  case blt a b tgt =>
    simp only [RB64.Instr.wf, Bool.and_eq_true] at hwf
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    have hga := frameAgreeBelow_frameGet hagree hpb.1
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    have hscr_lt : scratch.toNat < s'.frame.length := by rw [hlp]; exact hscr rfl
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2_tgt hremap hslice hwf.2
    exact sim_branch_signed (ins := .blt a b tgt) rfl
      (by simp [evalCmpBool, sext64_0, ← hga, ← hgb]) hscr_lt (Nat.le_refl _) hc0 hc1
      hlr hlp hagree hmem
  case bge a b tgt =>
    simp only [RB64.Instr.wf, Bool.and_eq_true] at hwf
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    have hga := frameAgreeBelow_frameGet hagree hpb.1
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    have hscr_lt : scratch.toNat < s'.frame.length := by rw [hlp]; exact hscr rfl
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    obtain ⟨hc0, hc1⟩ := fiCodeSliceAt_map_2_tgt hremap hslice hwf.2
    exact sim_branch_signed (ins := .bge a b tgt) rfl
      (by simp [evalCmpBool, sext64_0, ← hga, ← hgb, ge_iff_le]) hscr_lt (Nat.le_refl _) hc0 hc1
      hlr hlp hagree hmem
  all_goals
    simp only [RB64.Instr.wf, Bool.and_eq_true] at hwf
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    have hga := frameAgreeBelow_frameGet hagree hpb.1
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    dsimp only [lowerOne] at hslice ⊢
    have hc := fiCodeSliceAt_map_1_tgt hremap hslice hwf.2
    exact stepPost_br1 rfl hc
      (by simp [AVM.dstep, Instr.sem, FastInterp.jmpSetTgt, hga, hgb]) hlr hlp hagree hmem

private theorem sim_intrinsic {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hcat : match ins with
      | .select .. | .addc .. | .subb .. | .umulw .. => True
      | _ => False)
    (hrc : R.code[s.pc]? = some ins)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  cases ins <;> simp only at hcat
  all_goals
    simp only [RB64.Instr.privFree, Bool.and_eq_true, decide_eq_true_eq] at hpb
    dsimp only [lowerOne] at hslice ⊢
    have hc := fiCodeSliceAt_map_1 hremap hslice
  case select d c a b =>
    have hgc := frameAgreeBelow_frameGet hagree hpb.1.1.2
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set1 hc _ hlr hlp hagree hmem
    simp [AVM.dstep, Instr.sem, hgc, hga, hgb]
  case addc d0 d1 a b c =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgc := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set2 hc _ hlr hlp hagree hmem
    simp [AVM.dstep, Instr.sem, hga, hgb, hgc]
  case subb d0 d1 a b c =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgc := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set2 hc _ hlr hlp hagree hmem
    simp [AVM.dstep, Instr.sem, hga, hgb, hgc]
  case umulw d0 d1 a b =>
    have hga := frameAgreeBelow_frameGet hagree hpb.1.2
    have hgb := frameAgreeBelow_frameGet hagree hpb.2
    simp only [RB64.step, hrc, AVM.StepResult.next.injEq] at hstep; subst hstep
    apply stepPost_set2 hc _ hlr hlp hagree hmem
    simp [AVM.dstep, Instr.sem, evalUmulw_64_eq, hga, hgb]

/-! ## 5. Combined Non-Call/Ret/Trap `lowerOne` Simulation Dispatcher -/

theorem lowerOne_sim_nonCallRet {R : RB64.Prog} {P : FastInterp.Prog} {rFn : RB64.FnInfo}
    {pFn : FastInterp.FnInfo} {scratch : Slot} {ins : RB64.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s₁ s' : AVM.State}
    (hnoCall : ∀ fn ab rb, ins ≠ .bcall fn ab rb)
    (hnoRet : ∀ rb, ins ≠ .bret rb)
    (hnoTrap : ins ≠ .trap)
    (hrc : R.code[s.pc]? = some ins)
    (hwf : ins.wf R.fns rFn = true)
    (hpb : ins.privFree R.fns { rFn with privBase := scratch } = true)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hscr : needsScratch ins = true → scratch.toNat < pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ((lowerOne scratch ins).map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow scratch.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem)
    (hstep : RB64.step R s = .next s₁) :
    StepPost P rFn.numSlots.toNat pFn.numSlots.toNat scratch.toNat (lowerOne scratch ins).length
      (s.pc + 1) remapTgt (fun t => ins.tgt? = some t) s s₁ s' := by
  match ins with
  | .bcall fn ab rb => exact absurd rfl (hnoCall fn ab rb)
  | .bret rb => exact absurd rfl (hnoRet rb)
  | .trap => exact absurd rfl hnoTrap
  | .add .. | .sub .. | .and .. | .or .. | .xor .. | .sll .. | .srl .. | .sra ..
  | .mul .. | .rol .. | .ror .. | .slt .. | .sltu .. | .seq .. | .sne .. =>
    exact sim_alu64 trivial hrc hpb hremap hslice hlr hlp hagree hmem hstep
  | .addzw .. | .subzw .. | .mulzw .. | .sllzw .. | .srazw .. | .srlzw .. =>
    exact sim_zw trivial hrc hpb hremap hslice hlr hlp hagree hmem hstep
  | .addi .. | .andi .. | .ori .. | .xori .. | .slti .. | .sltiu ..
  | .addizw .. | .sllizw .. | .sraizw .. | .srlizw ..
  | .slli .. | .srli .. | .srai .. | .rori .. =>
    exact sim_imm trivial hrc hwf hpb hns hremap hslice hlr hlp hagree hmem hstep
  | .mov .. | .movi .. | .neg .. | .not ..
  | .sextb .. | .sexth .. | .sextw .. | .zexth .. | .zextw ..
  | .clz .. | .ctz .. | .cpop .. | .rev8 ..
  | .udivt .. | .uremt .. | .sdivt .. | .sremt .. | .udivz .. | .sdivz .. =>
    exact sim_unary_div trivial hrc hpb hremap hslice hlr hlp hagree hmem hstep
  | .lb .. | .lh .. | .lw .. | .lbu .. | .lhu .. | .lwu .. | .ld .. =>
    exact sim_load trivial hrc hwf hpb hns hremap hslice hlr hlp hagree hmem hstep
  | .sb .. | .sh .. | .sw .. | .sd .. =>
    exact sim_store trivial hrc hpb hscr hremap hslice hlr hlp hagree hmem hstep
  | .jmp .. | .beqz .. | .bnez .. | .beq .. | .bne .. | .blt .. | .bge .. | .bltu .. | .bgeu .. =>
    exact sim_branch trivial hrc hwf hpb hscr hremap hslice hlr hlp hagree hmem hstep
  | .select .. | .addc .. | .subb .. | .umulw .. =>
    exact sim_intrinsic trivial hrc hpb hremap hslice hlr hlp hagree hmem hstep

end LeanQbe.T.FastInterp.RB64
