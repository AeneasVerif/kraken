/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.FuseStepLemmas

/-!
# Core Relocation & Slice Proofs for `Fuse.cleanProgJmps` (`CleanJmpLemmas`)

Core `0`-sorry `<= std3` simulation and slice-well-formedness proofs for `Fuse.cleanProgJmps`
(see `CleanJmpThreadLemmas` for `packSlicesZero_thread_sound` and `CleanJmpCfgLemmas` for
`packSlicesZero_cfgStep_sound`, `cleanProgJmps_fn_spec`, and `cleanProgJmps_sound`):

* Generic `AVM.dstep` helpers `dstep_nonCtrl`, `dstep_jmpSetTgt`, and `dstep_invertCond`.
* `packSlicesZero_props` & `packSlicesZero_wf_closed`: `Prog.wf` / `Prog.closed` preservation
  for sequentially packed `0`-based function slices.
* `packSlicesZero_init`: lockstep relocation soundness from any well-formed closed `P` to its
  `0`-based packed slices.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Basic Helper Lemmas & Generic `AVM.dstep` Congruences -/

public theorem jmpTgtLocal?_eq_some {entry len : Nat} {ins : Instr} {tOff : Nat}
    (h : jmpTgtLocal? entry len ins = some tOff) :
    ∃ tgt, instrTgt? ins = some tgt ∧ entry ≤ tgt.toNat ∧ tgt.toNat - entry < len ∧
      tOff = tgt.toNat - entry := by
  unfold jmpTgtLocal? at h
  cases ht : instrTgt? ins with
  | none => simp [ht] at h
  | some tgt =>
    simp only [ht, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · next hcond =>
      cases h
      exact ⟨tgt, rfl, hcond.1, hcond.2, rfl⟩
    · cases h

public theorem jmpTgtLocal?_none {entry len : Nat} {ins : Instr}
    (h : jmpTgtLocal? entry len ins = none) :
    instrTgt? ins = none ∨
      ∃ tgt, instrTgt? ins = some tgt ∧ ¬(entry ≤ tgt.toNat ∧ tgt.toNat - entry < len) := by
  unfold jmpTgtLocal? at h
  cases ht : instrTgt? ins with
  | none => exact Or.inl rfl
  | some tgt =>
    simp only [ht, ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · cases h
    · next hcond => exact Or.inr ⟨tgt, rfl, hcond⟩

public theorem jmpTgtLocal?_wf {fns : Array FnInfo} {caller : FnInfo} {ins : Instr}
    (hwf : ins.wf fns caller = true) {tgt : UInt32} (ht : instrTgt? ins = some tgt) :
    caller.entry.toNat ≤ tgt.toNat ∧ tgt.toNat < caller.entry.toNat + caller.codeLen.toNat := by
  cases ins <;> dsimp only [instrTgt?] at ht <;> cases ht <;>
    (dsimp only [Instr.wf, tgtInRange] at hwf
     simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; omega)

private theorem jmpSetTgt_id {ins : Instr} {tgt : UInt32}
    (hnone : instrTgt? ins = none) : jmpSetTgt ins tgt = ins := by
  cases ins <;> dsimp only [instrTgt?] at hnone <;> cases hnone <;> rfl

private theorem jmpSetTgt_self {ins : Instr} {tgt : UInt32}
    (ht : instrTgt? ins = some tgt) : jmpSetTgt ins tgt = ins := by
  cases ins <;> dsimp only [instrTgt?] at ht <;> cases ht <;> rfl

public theorem jmpSetTgt_twice (ins : Instr) (t1 t2 : UInt32) :
    jmpSetTgt (jmpSetTgt ins t1) t2 = jmpSetTgt ins t2 := by
  cases ins <;> rfl

public theorem jmpSetTgt_isTerm (ins : Instr) (t : UInt32) :
    isTerm (jmpSetTgt ins t) = isTerm ins := by
  cases ins <;> rfl

private theorem jmpSetTgt_isTerminator (ins : Instr) (t : UInt32) :
    (jmpSetTgt ins t).isTerminator = ins.isTerminator := by
  cases ins <;> rfl

public theorem jmpSetTgt_instrTgt? {ins : Instr} {t0 t1 : UInt32}
    (ht : instrTgt? ins = some t0) : instrTgt? (jmpSetTgt ins t1) = some t1 := by
  cases ins <;> dsimp only [instrTgt?] at ht <;> cases ht <;> rfl

public theorem jmpSetTgt_wf {fns fns' : Array FnInfo} {caller caller' : FnInfo} {ins : Instr}
    {tgt t' : UInt32}
    (hwf : ins.wf fns caller = true)
    (ht : instrTgt? ins = some tgt)
    (hns : caller'.numSlots = caller.numSlots)
    (ht' : caller'.entry.toNat ≤ t'.toNat ∧
      t'.toNat < caller'.entry.toNat + caller'.codeLen.toNat) :
    (jmpSetTgt ins t').wf fns' caller' = true := by
  have hns' : caller'.numSlots.toNat = caller.numSlots.toNat := congrArg UInt16.toNat hns
  cases ins <;> dsimp only [instrTgt?] at ht <;> cases ht <;>
    (dsimp only [Instr.wf, jmpSetTgt, tgtInRange] at hwf ⊢
     simp only [Bool.and_eq_true, decide_eq_true_eq, hns'] at hwf ⊢; omega)

public theorem instr_wf_reloc_noTgt {fns : Array FnInfo} {caller caller' : FnInfo} {ins : Instr}
    (hwf : ins.wf fns caller = true) (hnone : instrTgt? ins = none)
    (hns : caller'.numSlots = caller.numSlots) (hrc : caller'.retCount = caller.retCount) :
    ins.wf fns caller' = true := by
  have hns' : caller'.numSlots.toNat = caller.numSlots.toNat := congrArg UInt16.toNat hns
  have hrc' : caller'.retCount.toNat = caller.retCount.toNat := congrArg UInt16.toNat hrc
  cases ins with
  | call fnIdx a r =>
    dsimp only [Instr.wf] at hwf ⊢
    simp only [hns'] at hwf ⊢
    cases hf : fns[fnIdx.toNat]? with
    | none => simp [hf] at hwf
    | some c => simp only [hf] at hwf ⊢; exact hwf
  | ret resBase =>
    dsimp only [Instr.wf] at hwf ⊢
    simp only [decide_eq_true_eq, hns', hrc'] at hwf ⊢; exact hwf
  | trap => rfl
  | _ =>
    dsimp only [instrTgt?] at hnone
    try (cases hnone; done)
    all_goals (dsimp only [Instr.wf] at hwf ⊢; simp only [hns'] at hwf ⊢; exact hwf)

public theorem invertCond?_isTerminator {ins inv : Instr} {t : UInt32}
    (h : invertCond? ins t = some inv) :
    ins.isTerminator = false ∧ inv.isTerminator = false := by
  cases ins with
  | jeqI a imm _ =>
    dsimp only [invertCond?] at h
    by_cases himm : (imm == 0) = true
    · simp only [himm, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl⟩
    · simp only [himm, Bool.false_eq_true, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl⟩
  | _ =>
    dsimp only [invertCond?] at h
    cases h <;> exact ⟨rfl, rfl⟩

private theorem descrSetTgt_def (ins : Instr) (t : UInt32) :
    (jmpSetTgt ins t).sem =
      match ins.sem with
      | .br c _ => .br c t
      | .brc p a b _ => .brc p a b t
      | .brcI p a imm _ => .brcI p a imm t
      | .brv p b i _ => .brv p b i t
      | .incbr i lim _ => .incbr i lim t
      | d => d := by
  cases ins <;> rfl

private theorem isTerm_eq_descrIsTerm (ins : Instr) : isTerm ins = descrIsTerm ins.sem := by
  cases ins <;> rfl

/-- Any non-control-flow instruction executes identically regardless of `P` and `pc`. -/
public theorem dstep_nonCtrl (P₁ P₂ : Prog) (ins : Instr)
    (hnoTgt : instrTgt? ins = none)
    (hnoCall : ∀ fn a r, ins ≠ .call fn a r)
    (hnoCallTbl : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc)
    (hnoRet : ∀ r, ins ≠ .ret r)
    (hnoTrap : ins ≠ .trap)
    (s s' : AVM.State) (hfr : s'.frame = s.frame) (hmem : s'.mem = s.mem)
    (hsp : P₂.evalSp s'.pc (s'.stk.map (·.pc)) = P₁.evalSp s.pc (s.stk.map (·.pc))) :
    (AVM.dstep P₁ ins.sem s = .trap ∧ AVM.dstep P₂ ins.sem s' = .trap) ∨
    (∃ f₁ m₁,
      AVM.dstep P₁ ins.sem s = .next { s with pc := s.pc + 1, frame := f₁, mem := m₁ } ∧
      AVM.dstep P₂ ins.sem s' = .next { s' with pc := s'.pc + 1, frame := f₁, mem := m₁ }) := by
  have hdt : descrTgt? ins.sem = none := by rw [← ins_tgt_descr]; exact hnoTgt
  have hnCall : ∀ fn a r, ins.sem ≠ .call fn a r := by
    intro fn a r hc
    cases ins <;> dsimp only [Instr.sem] at hc <;> cases hc <;> exact hnoCall _ _ _ rfl
  have hnCallTbl : ∀ t i a r ar rc, ins.sem ≠ .callTable t i a r ar rc := by
    intro t i a r ar rc hc
    cases ins <;> dsimp only [Instr.sem] at hc <;> cases hc <;> exact hnoCallTbl _ _ _ _ _ _ rfl
  have hnRet : ∀ r, ins.sem ≠ .ret r := by
    intro r hr
    cases ins <;> dsimp only [Instr.sem] at hr <;> cases hr <;> exact hnoRet _ rfl
  have hnTrap : ins.sem ≠ .trap := by
    intro ht
    cases ins <;> dsimp only [Instr.sem] at ht <;> cases ht <;> exact hnoTrap rfl
  cases hsem : ins.sem with
  | const _ _ | un _ _ _ | bin _ _ _ _ | binI _ _ _ _ | tern _ _ _ _ _
  | bin2 _ _ _ _ _ | tern2 _ _ _ _ _ _ =>
    right; dsimp only [AVM.dstep]; simp only [hfr, hmem]; exact ⟨_, _, rfl, rfl⟩
  | stackAddr _ _ =>
    right; dsimp only [AVM.dstep]; simp only [hfr, hmem, hsp]; exact ⟨_, _, rfl, rfl⟩
  | binTrap f d a b =>
    dsimp only [AVM.dstep]; rw [hfr]
    cases hf : f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => left; exact ⟨rfl, rfl⟩
    | some v => right; exact ⟨_, s.mem, rfl, by dsimp only; rw [hmem]⟩
  | ld bytes isBool d a mask =>
    dsimp only [AVM.dstep]; rw [hfr, hmem]
    cases hl : AVM.memLoad s.mem bytes isBool (AVM.frameGet s.frame a) mask with
    | none => left; exact ⟨rfl, rfl⟩
    | some v => right; exact ⟨_, s.mem, rfl, rfl⟩
  | st bytes v a =>
    dsimp only [AVM.dstep]; rw [hfr, hmem]
    cases hs : AVM.memStore s.mem bytes (AVM.frameGet s.frame a) (AVM.frameGet s.frame v) with
    | none => left; exact ⟨rfl, rfl⟩
    | some m1 => right; exact ⟨s.frame, m1, rfl, rfl⟩
  | ldx bytes scale d b i disp mask =>
    dsimp only [AVM.dstep]; rw [hfr, hmem]
    cases hl : AVM.memLoad s.mem bytes false
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp) mask with
    | none => left; exact ⟨rfl, rfl⟩
    | some v => right; exact ⟨_, s.mem, rfl, rfl⟩
  | stx bytes scale v b i disp =>
    dsimp only [AVM.dstep]; rw [hfr, hmem]
    cases hs : AVM.memStore s.mem bytes
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp)
        (AVM.frameGet s.frame v) with
    | none => left; exact ⟨rfl, rfl⟩
    | some m1 => right; exact ⟨s.frame, m1, rfl, rfl⟩
  | ldd bytes d b disp mask =>
    dsimp only [AVM.dstep]; rw [hfr, hmem]
    cases hl : AVM.memLoad s.mem bytes false (AVM.frameGet s.frame b + disp) mask with
    | none => left; exact ⟨rfl, rfl⟩
    | some v => right; exact ⟨_, s.mem, rfl, rfl⟩
  | std bytes v b disp =>
    dsimp only [AVM.dstep]; rw [hfr, hmem]
    cases hs : AVM.memStore s.mem bytes (AVM.frameGet s.frame b + disp)
        (AVM.frameGet s.frame v) with
    | none => left; exact ⟨rfl, rfl⟩
    | some m1 => right; exact ⟨s.frame, m1, rfl, rfl⟩
  | br _ _ | brc _ _ _ _ | brcI _ _ _ _ | brv _ _ _ _ | incbr _ _ _ =>
    rw [hsem] at hdt; cases hdt
  | call fn a r => exact absurd hsem (hnCall fn a r)
  | callTable t i a r ar rc => exact absurd hsem (hnCallTbl t i a r ar rc)
  | ret r => exact absurd hsem (hnRet r)
  | trap => exact absurd hsem hnTrap

/-- Any branch/jump instruction retargeted from `t₁` to `t₂` preserves trap/taken/fallthrough. -/
public theorem dstep_jmpSetTgt (P₁ P₂ : Prog) (ins : Instr) {t₁ : UInt32} (t₂ : UInt32)
    (ht : instrTgt? ins = some t₁)
    (s s' : AVM.State) (hfr : s'.frame = s.frame) (hmem : s'.mem = s.mem) :
    (AVM.dstep P₁ ins.sem s = .trap ∧ AVM.dstep P₂ (jmpSetTgt ins t₂).sem s' = .trap) ∨
    (∃ f₁,
      (AVM.dstep P₁ ins.sem s = .next { s with pc := t₁.toNat, frame := f₁ } ∧
       AVM.dstep P₂ (jmpSetTgt ins t₂).sem s' = .next { s' with pc := t₂.toNat, frame := f₁ }) ∨
      (isTerm ins = false ∧
       AVM.dstep P₁ ins.sem s = .next { s with pc := s.pc + 1, frame := f₁ } ∧
       AVM.dstep P₂ (jmpSetTgt ins t₂).sem s' =
         .next { s' with pc := s'.pc + 1, frame := f₁ })) := by
  have hdt : descrTgt? ins.sem = some t₁ := by rw [← ins_tgt_descr]; exact ht
  rw [descrSetTgt_def]
  have hterm : isTerm ins = descrIsTerm ins.sem := isTerm_eq_descrIsTerm ins
  cases hsem : ins.sem with
  | br oc tgt =>
    rw [hsem] at hdt; dsimp only [descrTgt?] at hdt; cases hdt
    cases oc with
    | none =>
      right; exact ⟨s.frame, Or.inl ⟨rfl, by dsimp only [AVM.dstep]; rw [hfr]⟩⟩
    | some c =>
      have hnt : isTerm ins = false := by rw [hterm, hsem]; rfl
      right; dsimp only [AVM.dstep]; rw [hfr]
      by_cases hcv : AVM.frameGet s.frame c != 0
      · exact ⟨s.frame, Or.inl ⟨by simp [hcv], by simp [hcv]⟩⟩
      · simp only [Bool.not_eq_true] at hcv
        exact ⟨s.frame, Or.inr ⟨hnt, by simp [hcv], by simp [hcv]⟩⟩
  | brc p a b tgt =>
    rw [hsem] at hdt; dsimp only [descrTgt?] at hdt; cases hdt
    have hnt : isTerm ins = false := by rw [hterm, hsem]; rfl
    right; dsimp only [AVM.dstep]; rw [hfr]
    by_cases hp : p (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = true
    · exact ⟨s.frame, Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
    · simp only [Bool.not_eq_true] at hp
      exact ⟨s.frame, Or.inr ⟨hnt, by simp [hp], by simp [hp]⟩⟩
  | brcI p a imm tgt =>
    rw [hsem] at hdt; dsimp only [descrTgt?] at hdt; cases hdt
    have hnt : isTerm ins = false := by rw [hterm, hsem]; rfl
    right; dsimp only [AVM.dstep]; rw [hfr]
    by_cases hp : p (AVM.frameGet s.frame a) imm = true
    · exact ⟨s.frame, Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
    · simp only [Bool.not_eq_true] at hp
      exact ⟨s.frame, Or.inr ⟨hnt, by simp [hp], by simp [hp]⟩⟩
  | brv p b i tgt =>
    rw [hsem] at hdt; dsimp only [descrTgt?] at hdt; cases hdt
    have hnt : isTerm ins = false := by rw [hterm, hsem]; rfl
    dsimp only [AVM.dstep]; rw [hfr, hmem]
    cases hl : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff with
    | none => left; simp
    | some v =>
      right
      by_cases hp : p v = true
      · exact ⟨s.frame, Or.inl ⟨by simp [hp], by simp [hp]⟩⟩
      · simp only [Bool.not_eq_true] at hp
        exact ⟨s.frame, Or.inr ⟨hnt, by simp [hp], by simp [hp]⟩⟩
  | incbr i lim tgt =>
    rw [hsem] at hdt; dsimp only [descrTgt?] at hdt; cases hdt
    have hnt : isTerm ins = false := by rw [hterm, hsem]; rfl
    right; dsimp only [AVM.dstep]; rw [hfr]
    let vi := AVM.frameGet s.frame i + 1
    let f' := AVM.frameSet s.frame i vi
    let vlim := AVM.frameGet f' lim
    by_cases hlt : vi < vlim
    · exact ⟨f', Or.inl ⟨by simp [vi, f', vlim, hlt], by simp [vi, f', vlim, hlt]⟩⟩
    · exact ⟨f', Or.inr ⟨hnt, by simp [vi, f', vlim, hlt], by simp [vi, f', vlim, hlt]⟩⟩
  | const _ _ | stackAddr _ _ | un _ _ _ | bin _ _ _ _ | binI _ _ _ _ | binTrap _ _ _ _
  | tern _ _ _ _ _ | bin2 _ _ _ _ _ | tern2 _ _ _ _ _ _ | ld _ _ _ _ _ | st _ _ _ | call _ _ _
  | callTable _ _ _ _ _ _ | ret _ | trap
  | ldx _ _ _ _ _ _ _ | stx _ _ _ _ _ _ | ldd _ _ _ _ _ | std _ _ _ _ =>
    rw [hsem] at hdt; cases hdt

private theorem ui64_not_lt_iff_le (a b : UInt64) : ¬ (a < b) ↔ b ≤ a := by
  constructor
  · intro h
    rw [UInt64.le_iff_toNat_le]
    rw [UInt64.lt_iff_toNat_lt] at h
    omega
  · intro h1 h2
    rw [UInt64.le_iff_toNat_le] at h1
    rw [UInt64.lt_iff_toNat_lt] at h2
    omega

/-- Any supported `invertCond?` negates taken/fallthrough outcomes cleanly. -/
public theorem dstep_invertCond (P₁ P₂ : Prog) {ins inv : Instr} {t₁ t₂ tInv : UInt32}
    (hinv : invertCond? ins tInv = some inv)
    (_ht : instrTgt? ins = some t₁)
    (s s' : AVM.State) (hfr : s'.frame = s.frame) :
    (AVM.dstep P₁ (jmpSetTgt ins t₂).sem s = .next { s with pc := t₂.toNat } ∧
     AVM.dstep P₂ inv.sem s' = .next { s' with pc := s'.pc + 1 }) ∨
    (AVM.dstep P₁ (jmpSetTgt ins t₂).sem s = .next { s with pc := s.pc + 1 } ∧
     AVM.dstep P₂ inv.sem s' = .next { s' with pc := tInv.toNat }) := by
  cases ins with
  | jnz c _ =>
    cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
    by_cases h : AVM.frameGet s.frame c = 0
    · right; simp [h]
    · left; simp [h]
  | jeq a b _ =>
    cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
    by_cases h : AVM.frameGet s.frame a = AVM.frameGet s.frame b
    · left; simp [h]
    · right; simp [h]
  | jne a b _ =>
    cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
    by_cases h : AVM.frameGet s.frame a = AVM.frameGet s.frame b
    · right; simp [h]
    · left; simp [h]
  | jult a b _ =>
    cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
    by_cases h : AVM.frameGet s.frame a < AVM.frameGet s.frame b
    · left
      have hnl : ¬ (AVM.frameGet s.frame b ≤ AVM.frameGet s.frame a) :=
        fun hle => absurd h ((ui64_not_lt_iff_le _ _).mpr hle)
      simp [h, hnl]
    · right
      have hle : AVM.frameGet s.frame b ≤ AVM.frameGet s.frame a :=
        (ui64_not_lt_iff_le _ _).mp h
      simp [h, hle]
  | juge a b _ =>
    cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
    by_cases h : AVM.frameGet s.frame b ≤ AVM.frameGet s.frame a
    · left
      have hnl : ¬ (AVM.frameGet s.frame a < AVM.frameGet s.frame b) :=
        (ui64_not_lt_iff_le _ _).mpr h
      simp [h, hnl]
    · right
      have hlt : AVM.frameGet s.frame a < AVM.frameGet s.frame b :=
        Decidable.not_not.mp fun hnt => h ((ui64_not_lt_iff_le _ _).mp hnt)
      simp [h, hlt]
  | jeqI a imm _ =>
    dsimp only [invertCond?] at hinv
    by_cases himm : (imm == 0) = true
    · simp only [himm, ↓reduceIte] at hinv
      cases hinv
      have heq0 : imm = 0 := beq_iff_eq.mp himm
      dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr, heq0]
      by_cases h : AVM.frameGet s.frame a = 0
      · left; simp [h]
      · right; simp [h]
    · simp only [himm, Bool.false_eq_true, ↓reduceIte] at hinv
      cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
      by_cases h : AVM.frameGet s.frame a = imm
      · left; simp [h]
      · right; simp [h]
  | jneI a imm _ =>
    cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
    by_cases h : AVM.frameGet s.frame a = imm
    · right; simp [h]
    · left; simp [h]
  | jtst a imm _ =>
    cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
    by_cases h : (AVM.frameGet s.frame a &&& imm) = 0
    · right; simp [h]
    · left; simp [h]
  | jntst a imm _ =>
    cases hinv; dsimp only [jmpSetTgt, Instr.sem, AVM.dstep]; rw [hfr]
    by_cases h : (AVM.frameGet s.frame a &&& imm) = 0
    · left; simp [h]
    · right; simp [h]
  | _ => cases hinv

/-! ## 2. `packSlicesZero` Properties, Well-Formedness, and Closure -/

private theorem foldl_push_eq_append (acc arr : Array Instr) :
    arr.foldl Array.push acc = acc ++ arr := by
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List Instr) (a : Array Instr),
      (xs.foldl Array.push a).toList = a.toList ++ xs := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons x xs ih => intro a; dsimp only [List.foldl]; rw [ih]; simp [List.append_assoc]
  exact Array.ext' (by rw [Array.toList_append, ← h, Array.foldl_toList])

/-- Prefix byte-length sum of `0`-based slices `[0, k)`. -/
@[expose] public def prefixSliceSum (slices : Array (Array Instr)) : Nat → Nat
  | 0 => 0
  | i + 1 => prefixSliceSum slices i + (slices.getD i #[]).size

public theorem prefixSliceSum_mono (slices : Array (Array Instr)) :
    ∀ a b, a ≤ b → prefixSliceSum slices a ≤ prefixSliceSum slices b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ b' ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have := ih (by omega)
      simp only [prefixSliceSum]
      omega

@[expose] public def Slice0Wf (fns : Array FnInfo) (fn : FnInfo) (sl : Array Instr) : Prop :=
  0 < sl.size ∧
  isTerm (sl.getD (sl.size - 1) .trap) = true ∧
  wfRange sl fns { fn with entry := 0, codeLen := UInt32.ofNat sl.size } 0 sl.size = true

public theorem remapFnSlice_size (sl : Array Instr) (oldE newE : Nat) :
    (remapFnSlice sl oldE newE).size = sl.size := by
  unfold remapFnSlice
  split
  · rfl
  · simp

public theorem remapFnSlice_getElem? (sl : Array Instr) (oldE newE j : Nat)
    (hj : j < sl.size) :
    (remapFnSlice sl oldE newE)[j]? =
      some (if oldE = newE then sl[j] else
        match jmpTgtLocal? oldE sl.size sl[j] with
        | some tOff => jmpSetTgt sl[j] (UInt32.ofNat (newE + tOff))
        | none => sl[j]) := by
  unfold remapFnSlice
  by_cases heq : oldE = newE
  · simp only [heq, beq_self_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hj]
  · have hbf : (oldE == newE) = false := beq_false_of_ne heq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, heq, Array.getElem?_map,
      Array.getElem?_eq_getElem hj, Option.map_some]
    rfl

private theorem wfRange_getD {code : Array Instr} {fns : Array FnInfo} {caller : FnInfo}
    {start count k : Nat} (hwf : wfRange code fns caller start count = true) (hk : k < count) :
    ∃ ins, code[start + k]? = some ins ∧ ins.wf fns caller = true := by
  induction k generalizing start count with
  | zero =>
    cases count with
    | zero => omega
    | succ c =>
      unfold wfRange at hwf
      cases hg : code[start]? with
      | none => simp [hg] at hwf
      | some ins =>
        simp only [hg, Bool.and_eq_true] at hwf
        exact ⟨ins, by simp, hwf.1⟩
  | succ k' ih =>
    cases count with
    | zero => omega
    | succ c =>
      unfold wfRange at hwf
      cases hg : code[start]? with
      | none => simp [hg] at hwf
      | some ins =>
        simp only [hg, Bool.and_eq_true] at hwf
        have ⟨ins', hg', hwf'⟩ := ih hwf.2 (by omega)
        have heq : start + (k' + 1) = (start + 1) + k' := by omega
        exact ⟨ins', by rw [heq]; exact hg', hwf'⟩

private theorem packSlicesZero_go_inv (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32)) (tot : Nat)
    (htot : tot = prefixSliceSum slices fns.size) (htot_lt : tot < 2 ^ 32)
    (i curEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (hi : i ≤ fns.size) (hcur : curEntry = prefixSliceSum slices i)
    (hcode_sz : codeAcc.size = curEntry) (hfns_sz : fnsAcc.size = i)
    (hprev : ∀ (k : Nat) (hk : k < i),
      let fn' := fnsAcc[k]'(hfns_sz ▸ hk)
      let fn := fns[k]'(Nat.lt_of_lt_of_le hk hi)
      let sl := slices.getD k #[]
      fn'.entry.toNat = prefixSliceSum slices k ∧
      fn'.codeLen.toNat = sl.size ∧
      fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots ∧
      ∀ (j : Nat) (_hj : j < sl.size),
        codeAcc[prefixSliceSum slices k + j]? =
          (remapFnSlice sl 0 (prefixSliceSum slices k))[j]?) :
    let P' := packSlicesZero.go fnNames fns slices callTables i curEntry codeAcc fnsAcc
    P'.fnNames = fnNames ∧
    ∃ (hfns_eq : P'.fns.size = fns.size),
      P'.code.size = tot ∧
      (∀ (k : Nat) (hk : k < fns.size),
        let fn' := P'.fns[k]'(hfns_eq ▸ hk)
        let fn := fns[k]'hk
        let sl := slices.getD k #[]
        fn'.entry.toNat = prefixSliceSum slices k ∧
        fn'.codeLen.toNat = sl.size ∧
        fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots ∧
        ∀ (j : Nat) (_hj : j < sl.size),
          P'.code[prefixSliceSum slices k + j]? =
            (remapFnSlice sl 0 (prefixSliceSum slices k))[j]?) := by
  unfold packSlicesZero.go
  split
  · next hilt =>
    dsimp only
    let fn := fns[i]
    let sl := slices.getD i #[]
    let remapped := remapFnSlice sl 0 curEntry
    let fn' : FnInfo :=
      { fn with entry := UInt32.ofNat curEntry, codeLen := UInt32.ofNat remapped.size }
    have hsucc : prefixSliceSum slices (i + 1) = curEntry + sl.size := by
      simp only [prefixSliceSum, hcur, sl]
    have hle_full : prefixSliceSum slices (i + 1) ≤ tot := by
      rw [htot]; exact prefixSliceSum_mono slices (i + 1) fns.size (by omega)
    have hrem_sz : remapped.size = sl.size := remapFnSlice_size sl 0 curEntry
    have hcur_lt : curEntry < 2 ^ 32 := by omega
    have hlen_lt : remapped.size < 2 ^ 32 := by omega
    have happ_eq : remapped.foldl Array.push codeAcc = codeAcc ++ remapped :=
      foldl_push_eq_append codeAcc remapped
    rw [happ_eq]
    refine packSlicesZero_go_inv fnNames fns slices callTables tot htot htot_lt (i + 1)
      (curEntry + remapped.size) (codeAcc ++ remapped) (fnsAcc.push fn') (by omega)
      (by rw [hsucc, hrem_sz]) (by simp [hcode_sz]) (by simp [hfns_sz]) ?_
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · obtain ⟨he, hcl, ha, hrc, hns, hcode⟩ := hprev k hlt
      have hfn_eq : (fnsAcc.push fn')[k]'(by simp [hfns_sz]; omega) =
          fnsAcc[k]'(by omega) := Array.getElem_push_lt (by omega)
      refine ⟨by simpa [hfn_eq] using he, by simpa [hfn_eq] using hcl,
        by simpa [hfn_eq] using ha, by simpa [hfn_eq] using hrc,
        by simpa [hfn_eq] using hns, ?_⟩
      intro j hj
      have hlt_ca : prefixSliceSum slices k + j < codeAcc.size := by
        have hle_i : prefixSliceSum slices (k + 1) ≤ prefixSliceSum slices i :=
          prefixSliceSum_mono slices (k + 1) i (by omega)
        simp only [prefixSliceSum] at hle_i
        omega
      rw [Array.getElem?_append_left hlt_ca]
      exact hcode j hj
    · subst k
      have hfn_eq : (fnsAcc.push fn')[i]'(by simp [hfns_sz]) = fn' := by
        simpa [hfns_sz] using (Array.getElem_push_eq (xs := fnsAcc) (x := fn'))
      have hfe : fn'.entry.toNat = prefixSliceSum slices i := by
        simp only [fn']; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcur_lt, hcur]
      have hfcl : fn'.codeLen.toNat = sl.size := by
        simp only [fn']; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlen_lt, hrem_sz]
      refine ⟨by rw [hfn_eq]; exact hfe, by rw [hfn_eq]; exact hfcl,
        by rw [hfn_eq], by rw [hfn_eq], by rw [hfn_eq], ?_⟩
      intro j _hj
      have hidx : prefixSliceSum slices i + j = codeAcc.size + j := by omega
      rw [hidx, Array.getElem?_append_right (by omega)]
      have hsub : codeAcc.size + j - codeAcc.size = j := by omega
      rw [hsub]
      dsimp only [remapped, sl]
      rw [hcur]
  · next hge =>
    have hi_eq : i = fns.size := by omega
    dsimp only
    refine ⟨rfl, by simpa using hfns_sz.trans hi_eq, by rw [hcode_sz, hcur, hi_eq, ← htot], ?_⟩
    intro k hk
    simpa [hi_eq] using hprev k (by omega)
  termination_by fns.size - i

public theorem packSlicesZero_props (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (htot_lt : prefixSliceSum slices fns.size < 2 ^ 32)
    (callTables : Array (Array UInt32) := #[]) :
    let P' := packSlicesZero fnNames fns slices callTables
    P'.fnNames = fnNames ∧
    ∃ (hfns_eq : P'.fns.size = fns.size),
      P'.code.size = prefixSliceSum slices fns.size ∧
      (∀ (k : Nat) (hk : k < fns.size),
        let fn' := P'.fns[k]'(hfns_eq ▸ hk)
        let fn := fns[k]'hk
        let sl := slices.getD k #[]
        fn'.entry.toNat = prefixSliceSum slices k ∧
        fn'.codeLen.toNat = sl.size ∧
        fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots ∧
        ∀ (j : Nat) (_hj : j < sl.size),
          P'.code[prefixSliceSum slices k + j]? =
            (remapFnSlice sl 0 (prefixSliceSum slices k))[j]?) := by
  unfold packSlicesZero
  exact packSlicesZero_go_inv fnNames fns slices callTables (prefixSliceSum slices fns.size) rfl
    htot_lt 0 0 (Array.mkEmpty _) (Array.mkEmpty _) (Nat.zero_le _) rfl (by simp) (by simp)
    (fun _ hk => absurd hk (Nat.not_lt_zero _))

private theorem packSlicesZero_go_callTables (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32))
    (i curEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo) :
    (packSlicesZero.go fnNames fns slices callTables i curEntry codeAcc fnsAcc).callTables =
      callTables := by
  unfold packSlicesZero.go
  split
  · exact packSlicesZero_go_callTables fnNames fns slices callTables (i + 1) _ _ _
  · rfl
termination_by fns.size - i

public theorem packSlicesZero_callTables (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32) := #[]) :
    (packSlicesZero fnNames fns slices callTables).callTables = callTables := by
  unfold packSlicesZero
  exact packSlicesZero_go_callTables fnNames fns slices callTables 0 0 _ _

public theorem packSlicesZero_wf_closed {P : Prog} (hwf : P.wf = true)
    (slices : Array (Array Instr)) (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ (k : Nat) (hk : k < P.fns.size), Slice0Wf P.fns P.fns[k] (slices.getD k #[])) :
    let Q := packSlicesZero P.fnNames P.fns slices P.callTables
    Q.wf = true ∧ Q.closed = true := by
  obtain ⟨hfnNames, hfns_eq, hcode_sz, hper⟩ :=
    packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables
  have hpwf := hwf
  simp only [Prog.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Array.all_eq_true'] at hpwf
  rcases hpwf with ⟨⟨⟨⟨hsz_eq, _⟩, hfns_lt⟩, hnodup⟩, hfns_all⟩
  have hfns_sig : ∀ (cIdx : Nat) (h1 : cIdx < P.fns.size)
      (h2 : cIdx < (packSlicesZero P.fnNames P.fns slices P.callTables).fns.size),
      (packSlicesZero P.fnNames P.fns slices P.callTables).fns[cIdx].arity = P.fns[cIdx].arity ∧
      (packSlicesZero P.fnNames P.fns slices P.callTables).fns[cIdx].retCount =
        P.fns[cIdx].retCount := by
    intro cIdx h1 h2
    obtain ⟨_, _, ha, hrc, _, _⟩ := hper cIdx h1
    exact ⟨ha, hrc⟩
  have hwf_out : (packSlicesZero P.fnNames P.fns slices P.callTables).wf = true := by
    simp only [Prog.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true']
    refine ⟨⟨⟨⟨by rw [hfns_eq, hfnNames, hsz_eq], by omega⟩, by omega⟩,
      by simpa [hfnNames] using hnodup⟩, ?_⟩
    intro fn' hmem
    obtain ⟨k, hk_lt, rfl⟩ := Array.mem_iff_getElem.mp hmem
    have hk_p : k < P.fns.size := by omega
    obtain ⟨he, hcl, ha, hrc, hns, hcode⟩ := hper k hk_p
    obtain ⟨hsl_pos, _, hwf_sl⟩ := hsw k hk_p
    have hfn_wf := hfns_all P.fns[k] (Array.getElem_mem hk_p)
    have hfn_ar : P.fns[k].arity.toNat ≤ P.fns[k].numSlots.toNat := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hfn_wf.1.2
    have hle_tot : prefixSliceSum slices (k + 1) ≤ prefixSliceSum slices P.fns.size :=
      prefixSliceSum_mono slices (k + 1) P.fns.size (by omega)
    simp only [prefixSliceSum] at hle_tot
    refine ⟨⟨⟨by omega, by omega⟩, by simp only [ha, hns]; exact hfn_ar⟩, ?_⟩
    let Q := packSlicesZero P.fnNames P.fns slices P.callTables
    have hrange : ∀ (count : Nat), count ≤ (slices.getD k #[]).size →
        wfRange Q.code Q.fns Q.fns[k]
          (Q.fns[k].entry.toNat + ((slices.getD k #[]).size - count)) count = true := by
      intro count hle
      induction count with
      | zero => simp [wfRange]
      | succ c ih =>
        let sl := slices.getD k #[]
        let j := sl.size - (c + 1)
        have hj : j < sl.size := by dsimp [sl, j] at *; omega
        have hpos_idx : Q.fns[k].entry.toNat + j = prefixSliceSum slices k + j := by
          rw [he]
        unfold wfRange
        have hgq := hcode j hj
        rw [← hpos_idx] at hgq
        rw [remapFnSlice_getElem? sl 0 (prefixSliceSum slices k) j hj] at hgq
        obtain ⟨ins, hg_sl, hins_wf⟩ := wfRange_getD hwf_sl hj
        have hins_eq : sl[j] = ins := by
          have hg_sl' : sl[0 + j]? = some ins := hg_sl
          rw [Nat.zero_add, Array.getElem?_eq_getElem hj] at hg_sl'
          exact Option.some.inj hg_sl'
        rw [hins_eq] at hgq
        have hw_step : ∀ (ins' : Instr), Q.code[Q.fns[k].entry.toNat + j]? = some ins' →
            ins'.wf Q.fns Q.fns[k] = true := by
          intro ins' hge
          rw [hge] at hgq
          injection hgq with h_ins
          subst h_ins
          cases ht : instrTgt? ins with
          | none =>
            have hjn : jmpTgtLocal? 0 sl.size ins = none := by unfold jmpTgtLocal?; simp [ht]
            have hins'_eq : (if 0 = prefixSliceSum slices k then ins else
                match jmpTgtLocal? 0 sl.size ins with
                | some tOff => jmpSetTgt ins (UInt32.ofNat (prefixSliceSum slices k + tOff))
                | none => ins) = ins := by
              split <;> simp [hjn]
            rw [hins'_eq]
            cases ins with
            | call fnIdx a r =>
              dsimp only [Instr.wf] at hins_wf ⊢
              cases hf_p : P.fns[fnIdx.toNat]? with
              | none => simp [hf_p] at hins_wf
              | some c =>
                simp only [hf_p] at hins_wf
                have hlt_c : fnIdx.toNat < P.fns.size := by
                  rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
                  · exact h
                  · rw [Array.getElem?_eq_none h] at hf_p; cases hf_p
                have hlt_q : fnIdx.toNat < Q.fns.size := by
                  have hq_sz : Q.fns.size = P.fns.size := hfns_eq; omega
                have hgq_c : Q.fns[fnIdx.toNat]? = some Q.fns[fnIdx.toNat] :=
                  Array.getElem?_eq_getElem hlt_q
                have hfp_c : P.fns[fnIdx.toNat] = c := by
                  simpa [Array.getElem?_eq_getElem hlt_c] using hf_p
                have ⟨ha_c, hrc_c⟩ := hfns_sig fnIdx.toNat hlt_c hlt_q
                simp only [hgq_c]
                rw [ha_c, hrc_c, hns, hfp_c]
                exact hins_wf
            | _ => exact instr_wf_reloc_noTgt hins_wf ht hns hrc
          | some tgt =>
            have ⟨hle0, hlt0⟩ := jmpTgtLocal?_wf hins_wf ht
            dsimp only at hle0 hlt0
            have hk_tot : prefixSliceSum slices k + sl.size ≤
                prefixSliceSum slices P.fns.size := by
              simpa [prefixSliceSum, sl] using hle_tot
            have hsl_lt : sl.size < 2 ^ 32 := by dsimp only [sl]; omega
            have hcl0 : (UInt32.ofNat (slices.getD k #[]).size).toNat = sl.size := by
              change (UInt32.ofNat sl.size).toNat = sl.size
              rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hsl_lt]
            simp only [UInt32.toNat_zero, Nat.zero_add] at hlt0
            rw [hcl0] at hlt0
            have hlt_tgt : tgt.toNat < sl.size := hlt0
            have hlt_tgt' : tgt.toNat < (slices.getD k #[]).size := hlt_tgt
            by_cases hzero : 0 = prefixSliceSum slices k
            · simp only [hzero, ↓reduceIte]
              have hself : jmpSetTgt ins tgt = ins := jmpSetTgt_self ht
              rw [← hself]
              have hq_e : Q.fns[k].entry.toNat = 0 := by rw [he, ← hzero]
              have hq_cl : Q.fns[k].codeLen.toNat = sl.size := hcl
              exact jmpSetTgt_wf hins_wf ht hns (by rw [hq_e, hq_cl]; omega)
            · have hjmp : jmpTgtLocal? 0 sl.size ins = some tgt.toNat := by
                unfold jmpTgtLocal?; simp [ht, hlt_tgt]
              simp only [hzero, ↓reduceIte, hjmp]
              have ht'_nat : (UInt32.ofNat (prefixSliceSum slices k + tgt.toNat)).toNat =
                  prefixSliceSum slices k + tgt.toNat := by
                rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
                dsimp only [sl] at hk_tot hlt_tgt; omega
              have hq_cl : Q.fns[k].codeLen.toNat = sl.size := hcl
              exact jmpSetTgt_wf hins_wf ht hns (by rw [ht'_nat, he, hq_cl]; omega)
        rcases hq : Q.code[Q.fns[k].entry.toNat + j]? with _ | ins'
        · rw [hq] at hgq; cases hgq
        · simp only [Bool.and_eq_true]
          refine ⟨hw_step ins' hq, ?_⟩
          have hnext : Q.fns[k].entry.toNat + j + 1 =
              Q.fns[k].entry.toNat + (sl.size - c) := by
            have hc1 : c + 1 ≤ sl.size := hle
            omega
          rw [hnext]
          exact ih (by omega)
    have hfull := hrange (slices.getD k #[]).size (Nat.le_refl _)
    simp only [Nat.sub_self, Nat.add_zero, ← hcl] at hfull
    exact hfull
  have hcl_out : (packSlicesZero P.fnNames P.fns slices P.callTables).closed = true := by
    simp only [Prog.closed, Array.all_eq_true', FnInfo.closed]
    intro fn' hmem
    obtain ⟨k, hk_lt, rfl⟩ := Array.mem_iff_getElem.mp hmem
    have hk_p : k < P.fns.size := by omega
    obtain ⟨he, hcl, _, _, _, hcode⟩ := hper k hk_p
    obtain ⟨hsl_pos, hlast, _⟩ := hsw k hk_p
    let sl := slices.getD k #[]
    have hsl_pos' : 0 < sl.size := hsl_pos
    have hsub : sl.size - 1 < sl.size := Nat.sub_lt hsl_pos' Nat.one_pos
    have hidx : (packSlicesZero P.fnNames P.fns slices P.callTables).fns[k].entry.toNat +
        (packSlicesZero P.fnNames P.fns slices P.callTables).fns[k].codeLen.toNat - 1 =
        prefixSliceSum slices k + (sl.size - 1) := by
      rw [he, hcl]; change prefixSliceSum slices k + sl.size - 1 = _; omega
    rw [hidx, hcode (sl.size - 1) hsub, remapFnSlice_getElem? sl 0 (prefixSliceSum slices k) _ hsub]
    dsimp only [Option.getD]
    have hlast_sl : isTerm (sl[sl.size - 1]) = true := by
      change isTerm ((slices.getD k #[]).getD (sl.size - 1) .trap) = true at hlast
      rwa [array_getD_lt _ .trap hsub] at hlast
    split <;> try split
    · simpa [← isTerm_eq_isTerminator] using hlast_sl
    · simp only [← isTerm_eq_isTerminator, jmpSetTgt_isTerm]; exact hlast_sl
    · simpa [← isTerm_eq_isTerminator] using hlast_sl
  exact ⟨hwf_out, hcl_out⟩

/-! ## 3. Initial `0`-Based Slice Packing & Relocation Soundness (`packSlicesZero_init`) -/

@[expose] public def initSlices0 (P : Prog) : Array (Array Instr) :=
  Array.ofFn fun i : Fin P.fns.size =>
    let fn := P.fns[i.1]
    remapFnSlice (extractSlice P.code fn) fn.entry.toNat 0

@[expose] public def prefixOrigSum (fns : Array FnInfo) : Nat → Nat
  | 0 => 0
  | i + 1 => prefixOrigSum fns i + (fns.getD i default).codeLen.toNat

private theorem foldl_codeLen_eq_prefixOrigSum (fns : Array FnInfo) :
    ∀ k (_hk : k ≤ fns.size),
      (fns.extract 0 k).foldl (fun acc fn => acc + fn.codeLen.toNat) 0 =
        prefixOrigSum fns k := by
  intro k hk
  induction k with
  | zero => simp [prefixOrigSum]
  | succ k' ih =>
    have hle : k' ≤ fns.size := by omega
    have hlt : k' < fns.size := by omega
    have hex : fns.extract 0 (k' + 1) = (fns.extract 0 k').push fns[k'] := by
      apply Array.ext
      · simp [Nat.min_eq_left hk]
      · intro j hj1 hj2
        simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_push]
        split
        · rfl
        · next hge =>
          have hj_sz : (fns.extract 0 k').size = k' := by simp [Nat.min_eq_left hle]
          have : j = k' := by
            simp only [Array.size_extract, Nat.sub_zero, Nat.min_eq_left hk] at hj1
            rw [hj_sz] at hge; omega
          subst this; rfl
    rw [hex, Array.foldl_push, ih hle]
    simp only [prefixOrigSum, array_getD_lt _ default hlt]

public theorem totalCodeLen_eq_prefixOrigSum (P : Prog) :
    totalCodeLen P = prefixOrigSum P.fns P.fns.size := by
  unfold totalCodeLen
  have hfull : P.fns.extract 0 P.fns.size = P.fns := Array.ext (by simp) (by
    intro i _ _; simp)
  rw [← foldl_codeLen_eq_prefixOrigSum P.fns P.fns.size (Nat.le_refl _), hfull]

public theorem prefixSliceSum_initSlices0 (P : Prog) :
    ∀ k, k ≤ P.fns.size → prefixSliceSum (initSlices0 P) k = prefixOrigSum P.fns k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k' ih =>
    have hlt : k' < P.fns.size := by omega
    simp only [prefixSliceSum, prefixOrigSum, ih (by omega), array_getD_lt _ default hlt]
    congr 1
    simp [initSlices0, Array.getD, hlt, remapFnSlice_size, extractSlice_size]

public theorem initSlices0_getD {P : Prog} {k : Nat} (hk : k < P.fns.size) :
    (initSlices0 P).getD k #[] =
      remapFnSlice (extractSlice P.code P.fns[k]) P.fns[k].entry.toNat 0 := by
  simp [initSlices0, Array.getD, hk]

public theorem initSlices0_wf {P : Prog} (hwf : P.wf = true) (hc : P.closed = true) :
    ∀ k (hk : k < P.fns.size), Slice0Wf P.fns P.fns[k] ((initSlices0 P).getD k #[]) := by
  intro k hk
  have hmem : P.fns[k] ∈ P.fns.toList := List.getElem_mem (by simpa using hk)
  obtain ⟨_, hlen_pos, hbound, _, hwfr⟩ := prog_wf_fn_props hwf hmem
  have hfn_cl := prog_closed_fn hc hmem
  rw [initSlices0_getD hk]
  let raw := extractSlice P.code P.fns[k]
  let sl := remapFnSlice raw P.fns[k].entry.toNat 0
  have hraw_sz : raw.size = P.fns[k].codeLen.toNat := extractSlice_size P.code P.fns[k]
  have hsl_sz : sl.size = P.fns[k].codeLen.toNat := by
    rw [remapFnSlice_size, hraw_sz]
  have hsl_pos : 0 < sl.size := by omega
  have hsub : sl.size - 1 < raw.size := by omega
  have hsub_len : sl.size - 1 < P.fns[k].codeLen.toNat := by omega
  have hlast_raw : isTerm (raw[sl.size - 1]'hsub) = true := by
    have hg := extractSlice_get (code := P.code) (fn := P.fns[k]) hsub_len
    dsimp only [raw]
    rw [hg]
    unfold FnInfo.closed at hfn_cl
    have hidx : P.fns[k].entry.toNat + P.fns[k].codeLen.toNat - 1 =
        P.fns[k].entry.toNat + (sl.size - 1) := by omega
    rw [hidx] at hfn_cl
    cases hcode : P.code[P.fns[k].entry.toNat + (sl.size - 1)]? with
    | none => simp [hcode] at hfn_cl
    | some ins =>
      simp only [hcode] at hfn_cl
      rw [array_getD_lt _ .trap (by omega : P.fns[k].entry.toNat + (sl.size - 1) < P.code.size)]
      have hget : P.code[P.fns[k].entry.toNat + (sl.size - 1)] = ins := by
        simp [Array.getElem?_eq_getElem
          (by omega : P.fns[k].entry.toNat + (sl.size - 1) < P.code.size)] at hcode
        exact hcode
      rw [hget]
      simpa [← isTerm_eq_isTerminator] using hfn_cl
  have hlast_sl : isTerm (sl.getD (sl.size - 1) .trap) = true := by
    have hsub_sl : sl.size - 1 < sl.size := Nat.sub_lt hsl_pos Nat.one_pos
    rw [array_getD_lt _ .trap hsub_sl]
    have hg := remapFnSlice_getElem? raw P.fns[k].entry.toNat 0 (sl.size - 1) hsub
    have hg' : sl[sl.size - 1]? = some sl[sl.size - 1] := Array.getElem?_eq_getElem hsub_sl
    rw [hg'] at hg
    have heq := Option.some.inj hg
    rw [heq]
    by_cases hez : P.fns[k].entry.toNat = 0
    · simp [hez, hlast_raw]
    · simp only [hez, ↓reduceIte]
      split
      · rw [jmpSetTgt_isTerm]; exact hlast_raw
      · exact hlast_raw
  let fn0 : FnInfo := { P.fns[k] with entry := 0, codeLen := UInt32.ofNat sl.size }
  have hlen_lt : P.fns[k].codeLen.toNat < 2 ^ 32 := P.fns[k].codeLen.toNat_lt
  have hcl0 : fn0.codeLen.toNat = P.fns[k].codeLen.toNat := by
    simp [fn0, hsl_sz]
  have hwf_sl : wfRange sl P.fns fn0 0 sl.size = true := by
    have haux : ∀ (count : Nat), count ≤ sl.size →
        wfRange sl P.fns fn0 (sl.size - count) count = true := by
      intro count hc_le
      induction count with
      | zero => simp [wfRange]
      | succ c ih =>
        let j := sl.size - (c + 1)
        have hj_sl : j < sl.size := by omega
        have hj_raw : j < raw.size := by omega
        have hj_len : j < P.fns[k].codeLen.toNat := by omega
        unfold wfRange
        obtain ⟨ins, hg_raw, hins_wf⟩ := wfRange_getElem P.fns[k].entry.toNat
          P.fns[k].codeLen.toNat (P.fns[k].entry.toNat + j) hwfr (by omega) (by omega)
        have hraw_eq : raw[j] = ins := by
          have hg := extractSlice_get (code := P.code) (fn := P.fns[k]) hj_len
          dsimp only [raw] at hg ⊢
          rw [hg, array_getD_lt P.code Instr.trap (by omega)]
          simp only [Array.getElem?_eq_getElem
            (by omega : P.fns[k].entry.toNat + j < P.code.size)] at hg_raw
          exact Option.some.inj hg_raw
        have hg_sl := remapFnSlice_getElem? raw P.fns[k].entry.toNat 0 j hj_raw
        rw [hraw_eq] at hg_sl
        rcases hq : sl[j]? with _ | ins'
        · change sl[j]? = none at hq
          rw [hq] at hg_sl; cases hg_sl
        · rw [hq] at hg_sl
          have h_ins : ins' =
              if P.fns[k].entry.toNat = 0 then ins else
                match jmpTgtLocal? P.fns[k].entry.toNat raw.size ins with
                | some tOff => jmpSetTgt ins (UInt32.ofNat (0 + tOff))
                | none => ins := Option.some.inj hg_sl
          have hstep_wf : Instr.wf P.fns fn0 ins' = true := by
            rw [h_ins]
            cases ht : instrTgt? ins with
            | none =>
              have hjn : jmpTgtLocal? P.fns[k].entry.toNat raw.size ins = none := by
                unfold jmpTgtLocal?; simp [ht]
              have heq_ins : (if P.fns[k].entry.toNat = 0 then ins else
                  match jmpTgtLocal? P.fns[k].entry.toNat raw.size ins with
                  | some tOff => jmpSetTgt ins (UInt32.ofNat (0 + tOff))
                  | none => ins) = ins := by
                split <;> simp [hjn]
              rw [heq_ins]
              exact instr_wf_reloc_noTgt hins_wf ht rfl rfl
            | some tgt =>
              have ⟨hle_t, hlt_t⟩ := jmpTgtLocal?_wf hins_wf ht
              by_cases hz : P.fns[k].entry.toNat = 0
              · simp only [hz, ↓reduceIte]
                have hself : jmpSetTgt ins tgt = ins := jmpSetTgt_self ht
                rw [← hself]
                exact jmpSetTgt_wf hins_wf ht rfl
                  (by simp only [fn0, hcl0, UInt32.toNat_zero]; omega)
              · have hjmp : jmpTgtLocal? P.fns[k].entry.toNat raw.size ins =
                    some (tgt.toNat - P.fns[k].entry.toNat) := by
                  have hcond : (decide (P.fns[k].entry.toNat ≤ tgt.toNat) &&
                      decide (tgt.toNat - P.fns[k].entry.toNat < raw.size)) = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, hle_t, hraw_sz, true_and]
                    omega
                  unfold jmpTgtLocal?
                  simp only [ht, ge_iff_le, hcond, ↓reduceIte]
                simp only [hz, ↓reduceIte, hjmp]
                have hmod_lt : 0 + (tgt.toNat - P.fns[k].entry.toNat) < 2 ^ 32 := by omega
                have ht'_nat : (UInt32.ofNat (0 + (tgt.toNat - P.fns[k].entry.toNat))).toNat =
                    tgt.toNat - P.fns[k].entry.toNat := by
                  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hmod_lt, Nat.zero_add]
                exact jmpSetTgt_wf hins_wf ht rfl
                  (by simp only [fn0, hcl0, UInt32.toNat_zero, ht'_nat]; omega)
          have hq' : sl[sl.size - (c + 1)]? = some ins' := hq
          simp only [Bool.and_eq_true]
          refine ⟨hstep_wf, ?_⟩
          have hnext : sl.size - (c + 1) + 1 = sl.size - c := by omega
          rw [hnext]
          exact ih (by omega)
    have hf := haux sl.size (Nat.le_refl _)
    simpa [Nat.sub_self] using hf
  exact ⟨hsl_pos, hlast_sl, hwf_sl⟩

private inductive SavedRel0 (P P0 : Prog) : AVM.SavedFrame → AVM.SavedFrame → Prop where
  | mk {sf sf' : AVM.SavedFrame} (idx k : Nat)
      (hidx : idx < P.fns.size) (hidx0 : idx < P0.fns.size)
      (hk : k < P.fns[idx].codeLen.toNat)
      (hpc : sf.pc = P.fns[idx].entry.toNat + k)
      (hpc' : sf'.pc = P0.fns[idx].entry.toNat + k)
      (hfr : sf'.frame = sf.frame)
      (hlen : sf.frame.length = P.fns[idx].numSlots.toNat)
      (hrb : sf'.retBase = sf.retBase)
      (hrc : sf'.retCount = sf.retCount)
      (hcrc : sf.retCount = P.fns[idx].retCount.toNat) :
      SavedRel0 P P0 sf sf'

private inductive StackRel0 (P P0 : Prog) :
    List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil : StackRel0 P P0 [] []
  | cons {sf sf' rest rest'} (hsf : SavedRel0 P P0 sf sf')
      (hrest : StackRel0 P P0 rest rest') : StackRel0 P P0 (sf :: rest) (sf' :: rest')

private inductive StateRel0 (P P0 : Prog) : AVM.State → AVM.State → Prop where
  | mk {s s' : AVM.State} (idx k : Nat)
      (hidx : idx < P.fns.size) (hidx0 : idx < P0.fns.size)
      (hk : k < P.fns[idx].codeLen.toNat)
      (hpc : s.pc = P.fns[idx].entry.toNat + k)
      (hpc' : s'.pc = P0.fns[idx].entry.toNat + k)
      (hfr : s'.frame = s.frame)
      (hlen : s.frame.length = P.fns[idx].numSlots.toNat)
      (hrc : s'.retCount = s.retCount)
      (hcrc : s.retCount = P.fns[idx].retCount.toNat)
      (hmem : s'.mem = s.mem)
      (hstk : StackRel0 P P0 s.stk s'.stk) :
      StateRel0 P P0 s s'

public theorem jmpTgtLocal?_of_instrTgt? {entry len : Nat} {ins : Instr} {tgt : UInt32}
    (ht : instrTgt? ins = some tgt) (hle : entry ≤ tgt.toNat)
    (hlt : tgt.toNat - entry < len) :
    jmpTgtLocal? entry len ins = some (tgt.toNat - entry) := by
  unfold jmpTgtLocal?
  simp only [ht, ge_iff_le, hle, hlt, decide_true, Bool.and_self, ↓reduceIte]

private theorem remapFnSlice_double_getElem? (raw : Array Instr) (e1 e2 k : Nat)
    (hk : k < raw.size) (he2 : e2 + raw.size < 2 ^ 32)
    (htok : match instrTgt? raw[k] with
      | some tgt => e1 ≤ tgt.toNat ∧ tgt.toNat - e1 < raw.size
      | none => True) :
    (remapFnSlice (remapFnSlice raw e1 0) 0 e2)[k]? =
      some (match instrTgt? raw[k] with
        | some tgt => jmpSetTgt raw[k] (UInt32.ofNat (e2 + (tgt.toNat - e1)))
        | none => raw[k]) := by
  have hk0 : k < (remapFnSlice raw e1 0).size := by rw [remapFnSlice_size]; exact hk
  rw [remapFnSlice_getElem? (remapFnSlice raw e1 0) 0 e2 k hk0]
  have h1 := remapFnSlice_getElem? raw e1 0 k hk
  have hget1 : (remapFnSlice raw e1 0)[k]? = some (remapFnSlice raw e1 0)[k] :=
    Array.getElem?_eq_getElem hk0
  rw [hget1] at h1
  have h_mid : (remapFnSlice raw e1 0)[k] =
      if e1 = 0 then raw[k] else
        match jmpTgtLocal? e1 raw.size raw[k] with
        | some tOff => jmpSetTgt raw[k] (UInt32.ofNat (0 + tOff))
        | none => raw[k] := Option.some.inj h1
  rw [h_mid]
  cases ht : instrTgt? raw[k] with
  | none =>
    have hjn1 : jmpTgtLocal? e1 raw.size raw[k] = none := by unfold jmpTgtLocal?; simp [ht]
    have hjn0 : jmpTgtLocal? 0 (remapFnSlice raw e1 0).size raw[k] = none := by
      unfold jmpTgtLocal?; simp [ht]
    by_cases h10 : e1 = 0
    · subst h10
      simp only [↓reduceIte]
      by_cases h02 : 0 = e2 <;> simp only [h02, ↓reduceIte, hjn0]
    · simp only [h10, ↓reduceIte, hjn1]
      by_cases h02 : 0 = e2 <;> simp only [h02, ↓reduceIte, hjn0]
  | some tgt =>
    rw [ht] at htok
    have ⟨hle1, hlt1⟩ := htok
    have ht0 : jmpTgtLocal? e1 raw.size raw[k] = some (tgt.toNat - e1) := by
      unfold jmpTgtLocal?; simp [ht, hle1, hlt1]
    have ht_lt : tgt.toNat - e1 < 2 ^ 32 := by omega
    by_cases h10 : e1 = 0
    · subst h10
      have hlt_z : tgt.toNat < raw.size := by omega
      have hjn0 : jmpTgtLocal? 0 (remapFnSlice raw 0 0).size raw[k] = some tgt.toNat := by
        have h := jmpTgtLocal?_of_instrTgt? (len := (remapFnSlice raw 0 0).size) ht
          (Nat.zero_le _) (by rw [remapFnSlice_size, Nat.sub_zero]; exact hlt_z)
        rwa [Nat.sub_zero] at h
      simp only [↓reduceIte, Nat.sub_zero]
      by_cases h02 : 0 = e2
      · subst h02
        simp only [↓reduceIte]
        have hself : jmpSetTgt raw[k] (UInt32.ofNat (0 + tgt.toNat)) = raw[k] := by
          rw [Nat.zero_add, UInt32.ofNat_toNat]
          exact jmpSetTgt_self ht
        exact congrArg some hself.symm
      · simp only [h02, ↓reduceIte, remapFnSlice_size, ht0, Nat.sub_zero]
    · simp only [h10, ↓reduceIte, ht0]
      have hu0 : (UInt32.ofNat (0 + (tgt.toNat - e1))).toNat = tgt.toNat - e1 := by
        rw [Nat.zero_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt ht_lt]
      have hsz0 : (remapFnSlice raw e1 0).size = raw.size := remapFnSlice_size raw e1 0
      have hjmp2 : jmpTgtLocal? 0 (remapFnSlice raw e1 0).size
          (jmpSetTgt raw[k] (UInt32.ofNat (0 + (tgt.toNat - e1)))) = some (tgt.toNat - e1) := by
        have ht' := jmpSetTgt_instrTgt? ht (t1 := UInt32.ofNat (0 + (tgt.toNat - e1)))
        have h := jmpTgtLocal?_of_instrTgt? (len := (remapFnSlice raw e1 0).size) ht'
          (Nat.zero_le _) (by rw [hu0, hsz0, Nat.sub_zero]; exact hlt1)
        rwa [hu0, Nat.sub_zero] at h
      by_cases h02 : 0 = e2
      · subst h02; simp only [↓reduceIte]
      · simp only [h02, ↓reduceIte, hjmp2, jmpSetTgt_twice]

public theorem isTerminator_false_of_nonCtrl {ins : Instr} (ht : instrTgt? ins = none)
    (hnoRet : ∀ r, ins ≠ .ret r) (hnoTrap : ins ≠ .trap) : ins.isTerminator = false := by
  cases ins with
  | trap => exact absurd rfl hnoTrap
  | ret _ => exact absurd rfl (hnoRet _)
  | jmp _ | jnz _ _ | jeq _ _ _ | jne _ _ _ | jult _ _ _ | juge _ _ _
  | jeqI _ _ _ | jneI _ _ _ | jtst _ _ _ | jntst _ _ _
  | jvgt _ _ _ | jvge _ _ _ | jsgt8 _ _ | jslt8 _ _ | incjlt _ _ _ =>
    dsimp only [instrTgt?] at ht; cases ht
  | _ => rfl

public theorem dstep_instr_frame_length {P : Prog} {ins : Instr} {s s₁ : AVM.State}
    (hnoCall : ∀ fn a r, ins ≠ .call fn a r)
    (hnoCallTbl : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc)
    (hnoRet : ∀ r, ins ≠ .ret r)
    (h : AVM.dstep P ins.sem s = .next s₁) :
    s₁.frame.length = s.frame.length := by
  have hnc : ∀ fn a r, ins.sem ≠ .call fn a r := by
    intro fn a r heq
    cases ins with
    | call fn' a' r' => exact absurd rfl (hnoCall fn' a' r')
    | _ => dsimp only [Instr.sem] at heq; cases heq
  have hnct : ∀ t i a r ar rc, ins.sem ≠ .callTable t i a r ar rc := by
    intro t i a r ar rc heq
    cases ins with
    | callTable t' i' a' r' ar' rc' => exact absurd rfl (hnoCallTbl t' i' a' r' ar' rc')
    | _ => dsimp only [Instr.sem] at heq; cases heq
  have hnr : ∀ r, ins.sem ≠ .ret r := by
    intro r heq
    cases ins with
    | ret r' => exact absurd rfl (hnoRet r')
    | _ => dsimp only [Instr.sem] at heq; cases heq
  exact avm_dstep_frame_length hnc hnct hnr h

public theorem packSlicesFor_props (P : Prog) (slices : Array (Array Instr))
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32) :
    let P' := packSlicesFor P slices
    P'.fnNames = P.fnNames ∧
    ∃ (hfns_eq : P'.fns.size = P.fns.size),
      P'.code.size = prefixSliceSum slices P.fns.size ∧
      (∀ (k : Nat) (hk : k < P.fns.size),
        let fn' := P'.fns[k]'(hfns_eq ▸ hk)
        let fn := P.fns[k]'hk
        let sl := slices.getD k #[]
        fn'.entry.toNat = prefixSliceSum slices k ∧
        fn'.codeLen.toNat = sl.size ∧
        fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots ∧
        ∀ (j : Nat) (_hj : j < sl.size),
          P'.code[prefixSliceSum slices k + j]? =
            (remapFnSlice sl 0 (prefixSliceSum slices k))[j]?) :=
  packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables

public theorem packSlicesFor_checkFnContig {P : Prog} (slices : Array (Array Instr))
    (htot_lt : prefixSliceSum slices P.fns.size < 2 ^ 32)
    (hsw : ∀ i (hi : i < P.fns.size), Slice0Wf P.fns P.fns[i] (slices.getD i #[])) :
    checkFnContig (packSlicesFor P slices).fns = true := by
  obtain ⟨_, hfns_sz, _, hper⟩ :=
    packSlicesZero_props P.fnNames P.fns slices htot_lt P.callTables
  refine checkFnContig_of_prefix (packSlicesFor P slices).fns (prefixSliceSum slices) rfl ?_
  intro i hi
  have hip : i < P.fns.size := hfns_sz ▸ hi
  obtain ⟨he, hcl, _, _, _, _⟩ := hper i hip
  exact ⟨hcl ▸ (hsw i hip).1, he, hcl ▸ rfl⟩

private theorem stackRel0_pcListRel {P : Prog}
    (hsum_lt : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32)
    {stk stk' : List AVM.SavedFrame}
    (h : StackRel0 P (packSlicesFor P (initSlices0 P)) stk stk') :
    PcListRel P (packSlicesFor P (initSlices0 P)) (stk.map (·.pc)) (stk'.map (·.pc)) := by
  induction h with
  | nil => exact .nil
  | @cons sf sf' _ _ hhead _ ih =>
    rcases hhead with ⟨idx, k, hidx, hidx0, hk, hpc, hpc', _, _, _, _, _⟩
    obtain ⟨_, _, _, hper⟩ := packSlicesFor_props P (initSlices0 P) hsum_lt
    have hcl0 : (packSlicesFor P (initSlices0 P)).fns[idx].codeLen.toNat =
        ((initSlices0 P).getD idx #[]).size := (hper idx hidx).2.1
    have hsl_sz : ((initSlices0 P).getD idx #[]).size = P.fns[idx].codeLen.toNat := by
      rw [initSlices0_getD hidx, remapFnSlice_size, extractSlice_size]
    have hk0 : k < (packSlicesFor P (initSlices0 P)).fns[idx].codeLen.toNat := by
      rw [hcl0, hsl_sz]; exact hk
    have h1 : P.fns[idx].entry.toNat ≤ sf.pc := by rw [hpc]; exact Nat.le_add_right _ _
    have h2 : sf.pc < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat := by
      rw [hpc]; exact Nat.add_lt_add_left hk _
    have h3 : (packSlicesFor P (initSlices0 P)).fns[idx].entry.toNat ≤ sf'.pc := by
      rw [hpc']; exact Nat.le_add_right _ _
    have h4 : sf'.pc < (packSlicesFor P (initSlices0 P)).fns[idx].entry.toNat +
        (packSlicesFor P (initSlices0 P)).fns[idx].codeLen.toNat := by
      rw [hpc']; exact Nat.add_lt_add_left hk0 _
    exact .cons ⟨idx, hidx, hidx0, h1, h2, h3, h4⟩ ih

private theorem packSlicesZero_init_aux {P : Prog} (hwf : P.wf = true) (hc : P.closed = true)
    (htot_lt : totalCodeLen P < 2 ^ 32)
    {rs : List UInt64} {m' : Mem 64}
    (n : Nat) (s s' : AVM.State)
    (hrel : StateRel0 P (packSlicesFor P (initSlices0 P)) s s')
    (hrun : AVM.run P n s = .done rs m') :
    ∃ n', AVM.run (packSlicesFor P (initSlices0 P)) n' s' =
      .done rs m' := by
  let P0 := packSlicesFor P (initSlices0 P)
  change StateRel0 P P0 s s' at hrel
  change ∃ n', AVM.run P0 n' s' = .done rs m'
  rcases hrel with ⟨idx, k, hidx, hidx0, hk, hspc, hs'pc, hsfr, hflen, hsrc, hrc, hmem, hstk⟩
  have hmem_fn : P.fns[idx] ∈ P.fns.toList := List.getElem_mem (by simpa using hidx)
  obtain ⟨_, _, hbound, har, hwfr⟩ := prog_wf_fn_props hwf hmem_fn
  have hfn_cl := prog_closed_fn hc hmem_fn
  have hsum_lt : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32 := by
    rw [prefixSliceSum_initSlices0 P P.fns.size (Nat.le_refl _),
      ← totalCodeLen_eq_prefixOrigSum P]
    exact htot_lt
  obtain ⟨_, hfns_eq, _, hper⟩ :=
    packSlicesFor_props P (initSlices0 P) hsum_lt
  have hct_eq : P0.callTables = P.callTables :=
    packSlicesZero_callTables P.fnNames P.fns (initSlices0 P) P.callTables
  obtain ⟨he0, hcl0, ha0, hrc0, hns0, hcode0⟩ := hper idx hidx
  obtain ⟨ins, hg_code, hins_wf⟩ := wfRange_getElem P.fns[idx].entry.toNat
    P.fns[idx].codeLen.toNat (P.fns[idx].entry.toNat + k) hwfr (by omega) (by omega)
  have hget_P : P.code[s.pc]? = some ins := by rw [hspc]; exact hg_code
  have hsl_sz : ((initSlices0 P).getD idx #[]).size = P.fns[idx].codeLen.toNat := by
    rw [initSlices0_getD hidx, remapFnSlice_size, extractSlice_size]
  have hg_sl0 := hcode0 k (by omega)
  have heq_p0 : s'.pc = prefixSliceSum (initSlices0 P) idx + k := by rw [hs'pc, he0]
  rw [← heq_p0] at hg_sl0
  have hget_raw : (extractSlice P.code P.fns[idx])[k]'(by
      rw [extractSlice_size]; exact hk) = ins := by
    rw [extractSlice_get hk, array_getD_lt P.code Instr.trap (by omega)]
    simp only [Array.getElem?_eq_getElem
      (by omega : P.fns[idx].entry.toNat + k < P.code.size)] at hg_code
    exact Option.some.inj hg_code
  have hle_sum : prefixSliceSum (initSlices0 P) (idx + 1) ≤
      prefixSliceSum (initSlices0 P) P.fns.size :=
    prefixSliceSum_mono (initSlices0 P) (idx + 1) P.fns.size (by omega)
  simp only [prefixSliceSum] at hle_sum
  have htok : match instrTgt? ((extractSlice P.code P.fns[idx])[k]'(by
        rw [extractSlice_size]; exact hk)) with
      | some tgt => P.fns[idx].entry.toNat ≤ tgt.toNat ∧
          tgt.toNat - P.fns[idx].entry.toNat < (extractSlice P.code P.fns[idx]).size
      | none => True := by
    rw [hget_raw]
    cases ht : instrTgt? ins with
    | none => trivial
    | some tgt =>
      have ⟨hle_t, hlt_t⟩ := jmpTgtLocal?_wf hins_wf ht
      rw [extractSlice_size]; exact ⟨hle_t, by omega⟩
  have hdbl := remapFnSlice_double_getElem? (extractSlice P.code P.fns[idx])
    P.fns[idx].entry.toNat (prefixSliceSum (initSlices0 P) idx) k
    (by rw [extractSlice_size]; exact hk)
    (by rw [extractSlice_size]; omega) htok
  rw [hget_raw] at hdbl
  rw [initSlices0_getD hidx] at hg_sl0
  have hget_P0 : P0.code[s'.pc]? = some (match instrTgt? ins with
      | some tgt =>
        jmpSetTgt ins (UInt32.ofNat (P0.fns[idx].entry.toNat +
          (tgt.toNat - P.fns[idx].entry.toNat)))
      | none => ins) := by
    rw [hg_sl0, hdbl, he0]
  by_cases h_trap : ins = .trap
  · subst h_trap
    have htrap : AVM.step P s = .trap := by dsimp only [AVM.step]; rw [hget_P]; rfl
    exact absurd hrun (run_step_trap htrap n rs m')
  by_cases h_ret : ∃ resBase, ins = .ret resBase
  · rcases h_ret with ⟨resBase, rfl⟩
    have hsP : AVM.step P s = AVM.dstep P (Instr.ret resBase).sem s := by
      simp [AVM.step, hget_P]
    have hsP0 : AVM.step P0 s' = AVM.dstep P0 (Instr.ret resBase).sem s' := by
      dsimp only [AVM.step]; rw [hget_P0]; rfl
    rcases hs_stk : s.stk with _ | ⟨sf, rest⟩ <;>
      rcases hs'_stk : s'.stk with _ | ⟨sf', rest'⟩
    · dsimp only [AVM.dstep, Instr.sem] at hsP hsP0
      rw [hs_stk] at hsP
      rw [hs'_stk] at hsP0
      rw [hsfr, hsrc, hmem] at hsP0
      cases n with
      | zero => simp [AVM.run] at hrun
      | succ m =>
        simp only [AVM.run, hsP] at hrun
        injection hrun with hrs hmem_eq
        refine ⟨1, ?_⟩
        simp [AVM.run, hsP0, hrs, hmem_eq]
    · rw [hs_stk, hs'_stk] at hstk; cases hstk
    · rw [hs_stk, hs'_stk] at hstk; cases hstk
    · rw [hs_stk, hs'_stk] at hstk
      cases hstk with
      | cons hsrel hrest =>
        rcases hsrel with ⟨cIdx, rk, hcidx, hcidx0, hrk,
          hsf_pc, hsf'_pc, hsf_fr, hsf_len, hsf_rb, hsf_rc, hc_rc⟩
        dsimp only [AVM.dstep, Instr.sem] at hsP hsP0
        rw [hs_stk] at hsP
        rw [hs'_stk] at hsP0
        obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsP n rs m' hrun
        have hrel1 : StateRel0 P P0
            { pc := sf.pc, frame := AVM.writeSlice sf.frame sf.retBase.toNat
                (AVM.readSlice s.frame resBase.toNat s.retCount),
              retCount := sf.retCount, mem := s.mem, stk := rest }
            { pc := sf'.pc, frame := AVM.writeSlice sf'.frame sf'.retBase.toNat
                (AVM.readSlice s'.frame resBase.toNat s'.retCount),
              retCount := sf'.retCount, mem := s'.mem, stk := rest' } := by
          refine ⟨cIdx, rk, hcidx, hcidx0, hrk, hsf_pc, hsf'_pc, ?_, ?_, hsf_rc, hc_rc, hmem, hrest⟩
          · rw [hsfr, hsrc, hsf_fr, hsf_rb]
          · simp [writeSlice_length, hsf_len]
        obtain ⟨n', hn'⟩ := packSlicesZero_init_aux hwf hc htot_lt n1 _ _ hrel1 hrun1
        exact ⟨n' + 1, by simp only [AVM.run, hsP0]; exact hn'⟩
  by_cases h_call : ∃ fnIdx argBase retBase, ins = .call fnIdx argBase retBase
  · rcases h_call with ⟨fnIdx, argBase, retBase, rfl⟩
    have hsP : AVM.step P s = AVM.dstep P (Instr.call fnIdx argBase retBase).sem s := by
      simp [AVM.step, hget_P]
    have hsP0 : AVM.step P0 s' = AVM.dstep P0 (Instr.call fnIdx argBase retBase).sem s' := by
      dsimp only [AVM.step]; rw [hget_P0]; rfl
    dsimp only [Instr.wf] at hins_wf
    cases hcf_p : P.fns[fnIdx.toNat]? with
    | none => simp [hcf_p] at hins_wf
    | some cfn =>
      have hlt_c : fnIdx.toNat < P.fns.size := by
        rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hcf_p; cases hcf_p
      have hlt_c0 : fnIdx.toNat < P0.fns.size := hfns_eq ▸ hlt_c
      have hcfn_eq : P.fns[fnIdx.toNat] = cfn := by
        simpa [Array.getElem?_eq_getElem hlt_c] using hcf_p
      obtain ⟨_, _, ha_c, hrc_c, hns_c, _⟩ := hper fnIdx.toNat hlt_c
      have hcf_p0 : P0.fns[fnIdx.toNat]? = some P0.fns[fnIdx.toNat] :=
        Array.getElem?_eq_getElem hlt_c0
      have hcmem : P.fns[fnIdx.toNat] ∈ P.fns.toList :=
        List.getElem_mem (by simpa using hlt_c)
      obtain ⟨_, hcl_pos_c, _, _, _⟩ := prog_wf_fn_props hwf hcmem
      dsimp only [AVM.dstep, Instr.sem] at hsP hsP0
      rw [hcf_p] at hsP
      rw [hcf_p0] at hsP0
      obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsP n rs m' hrun
      have hk1' := closed_next_in_range hfn_cl (by omega) (by omega) (by omega) hg_code rfl
      have hk1 : k + 1 < P.fns[idx].codeLen.toNat := by omega
      have hsf_rel : SavedRel0 P P0
          ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
          ⟨s'.pc + 1, s'.frame, s'.retCount, retBase⟩ :=
        ⟨idx, k + 1, hidx, hidx0, hk1, by dsimp only; omega, by dsimp only; omega,
          hsfr, hflen, rfl, hsrc, hrc⟩
      have hrel1 : StateRel0 P P0
          { pc := cfn.entry.toNat,
            frame := AVM.initFrame cfn.numSlots.toNat
              (AVM.readSlice s.frame argBase.toNat cfn.arity.toNat),
            retCount := cfn.retCount.toNat, mem := s.mem,
            stk := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ :: s.stk }
          { pc := P0.fns[fnIdx.toNat].entry.toNat,
            frame := AVM.initFrame P0.fns[fnIdx.toNat].numSlots.toNat
              (AVM.readSlice s'.frame argBase.toNat P0.fns[fnIdx.toNat].arity.toNat),
            retCount := P0.fns[fnIdx.toNat].retCount.toNat, mem := s'.mem,
            stk := ⟨s'.pc + 1, s'.frame, s'.retCount, retBase⟩ :: s'.stk } := by
        refine ⟨fnIdx.toNat, 0, hlt_c, hlt_c0, hcl_pos_c, by simp [hcfn_eq], by simp,
          ?_, ?_, ?_, ?_, hmem, StackRel0.cons hsf_rel hstk⟩
        · dsimp only; rw [hsfr, ← hcfn_eq, ha_c, hns_c]
        · dsimp only; simp [AVM.initFrame, ← hcfn_eq]; omega
        · dsimp only; rw [← hcfn_eq, hrc_c]
        · dsimp only; simp [hcfn_eq]
      obtain ⟨n', hn'⟩ := packSlicesZero_init_aux hwf hc htot_lt n1 _ _ hrel1 hrun1
      exact ⟨n' + 1, by simp only [AVM.run, hsP0]; exact hn'⟩
  by_cases h_callTbl : ∃ tblIdx idxSlot argBase retBase arity retCount,
      ins = .callTable tblIdx idxSlot argBase retBase arity retCount
  · rcases h_callTbl with ⟨tblIdx, idxSlot, argBase, retBase, arity, retCount, rfl⟩
    have hsP : AVM.step P s =
        AVM.dstep P (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem s := by
      simp [AVM.step, hget_P]
    have hsP0 : AVM.step P0 s' =
        AVM.dstep P0 (Instr.callTable tblIdx idxSlot argBase retBase arity retCount).sem s' := by
      dsimp only [AVM.step]; rw [hget_P0]; rfl
    dsimp only [AVM.dstep, Instr.sem] at hsP hsP0
    rw [hct_eq, hsfr] at hsP0
    by_cases hv32 : (AVM.frameGet s.frame idxSlot).toNat < 2 ^ 32
    · simp only [hv32, ↓reduceIte] at hsP hsP0
      cases htbl : P.callTables[tblIdx.toNat]? with
      | none => rw [htbl] at hsP; exact absurd hrun (run_step_trap hsP n rs m')
      | some tbl =>
        rw [htbl] at hsP hsP0; dsimp only at hsP hsP0
        cases hfi : tbl[(AVM.frameGet s.frame idxSlot).toNat]? with
        | none => rw [hfi] at hsP; exact absurd hrun (run_step_trap hsP n rs m')
        | some fnIdx =>
          rw [hfi] at hsP hsP0; dsimp only at hsP hsP0
          cases hcf_p : P.fns[fnIdx.toNat]? with
          | none => rw [hcf_p] at hsP; exact absurd hrun (run_step_trap hsP n rs m')
          | some cfn =>
            have hlt_c : fnIdx.toNat < P.fns.size := by
              rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
              · exact h
              · rw [Array.getElem?_eq_none h] at hcf_p; cases hcf_p
            have hlt_c0 : fnIdx.toNat < P0.fns.size := hfns_eq ▸ hlt_c
            have hcfn_eq : P.fns[fnIdx.toNat] = cfn := by
              simpa [Array.getElem?_eq_getElem hlt_c] using hcf_p
            obtain ⟨_, _, ha_c, hrc_c, hns_c, _⟩ := hper fnIdx.toNat hlt_c
            have hcf_p0 : P0.fns[fnIdx.toNat]? = some P0.fns[fnIdx.toNat] :=
              Array.getElem?_eq_getElem hlt_c0
            rw [hcf_p] at hsP; dsimp only at hsP
            rw [hcf_p0] at hsP0; dsimp only at hsP0
            rw [ha_c, hrc_c, hcfn_eq] at hsP0
            by_cases hsig : (cfn.arity == arity && cfn.retCount == retCount) = true
            · simp only [hsig, ↓reduceIte] at hsP hsP0
              have hcmem : P.fns[fnIdx.toNat] ∈ P.fns.toList :=
                List.getElem_mem (by simpa using hlt_c)
              obtain ⟨_, hcl_pos_c, _, _, _⟩ := prog_wf_fn_props hwf hcmem
              obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hsP n rs m' hrun
              have hk1' := closed_next_in_range hfn_cl (by omega) (by omega) (by omega) hg_code rfl
              have hk1 : k + 1 < P.fns[idx].codeLen.toNat := by omega
              have hsf_rel : SavedRel0 P P0
                  ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
                  ⟨s'.pc + 1, s.frame, s'.retCount, retBase⟩ :=
                ⟨idx, k + 1, hidx, hidx0, hk1, by dsimp only; omega, by dsimp only; omega,
                  rfl, hflen, rfl, hsrc, hrc⟩
              have hrel1 : StateRel0 P P0
                  { pc := cfn.entry.toNat,
                    frame := AVM.initFrame cfn.numSlots.toNat
                      (AVM.readSlice s.frame argBase.toNat cfn.arity.toNat),
                    retCount := cfn.retCount.toNat, mem := s.mem,
                    stk := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ :: s.stk }
                  { pc := P0.fns[fnIdx.toNat].entry.toNat,
                    frame := AVM.initFrame P0.fns[fnIdx.toNat].numSlots.toNat
                      (AVM.readSlice s.frame argBase.toNat cfn.arity.toNat),
                    retCount := cfn.retCount.toNat, mem := s'.mem,
                    stk := ⟨s'.pc + 1, s.frame, s'.retCount, retBase⟩ :: s'.stk } := by
                refine ⟨fnIdx.toNat, 0, hlt_c, hlt_c0, hcl_pos_c, by simp [hcfn_eq], by simp,
                  by dsimp only; rw [← hcfn_eq, hns_c],
                  by dsimp only; simp [AVM.initFrame, ← hcfn_eq]; omega,
                  rfl, by dsimp only; simp [hcfn_eq], hmem, StackRel0.cons hsf_rel hstk⟩
              obtain ⟨n', hn'⟩ := packSlicesZero_init_aux hwf hc htot_lt n1 _ _ hrel1 hrun1
              exact ⟨n' + 1, by simp only [AVM.run, hsP0]; exact hn'⟩
            · simp only [hsig] at hsP
              exact absurd hrun (run_step_trap hsP n rs m')
    · simp only [hv32, ↓reduceIte] at hsP; exact absurd hrun (run_step_trap hsP n rs m')
  have hnoCall : ∀ fn a r, ins ≠ .call fn a r := fun fn a r h => h_call ⟨fn, a, r, h⟩
  have hnoCallTbl : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc :=
    fun t i a r ar rc h => h_callTbl ⟨t, i, a, r, ar, rc, h⟩
  have hnoRet : ∀ r, ins ≠ .ret r := fun r h => h_ret ⟨r, h⟩
  have hnoTrap : ins ≠ .trap := h_trap
  have hsl_sz0 : ((initSlices0 P).getD idx #[]).size = P.fns[idx].codeLen.toNat := by
    rw [initSlices0_getD hidx, remapFnSlice_size, extractSlice_size]
  have hk0_cl : k < P0.fns[idx].codeLen.toNat := by
    have hcl0' : P0.fns[idx].codeLen.toNat = ((initSlices0 P).getD idx #[]).size := hcl0
    rw [hcl0', hsl_sz0]; exact hk
  have hsm0 : SameStackMeta P P0 :=
    sameStackMeta_of_gated hfns_eq
      (packSlicesFor_checkFnContig (initSlices0 P) hsum_lt (initSlices0_wf hwf hc)) rfl rfl
  have hsp0 := hsm0.evalSp_eq (pc := s.pc) (pc' := s'.pc)
    ⟨idx, hidx, hidx0,
      by rw [hspc]; exact Nat.le_add_right _ _,
      by rw [hspc]; exact Nat.add_lt_add_left hk _,
      by rw [hs'pc]; exact Nat.le_add_right _ _,
      by rw [hs'pc]; exact Nat.add_lt_add_left hk0_cl _⟩
    (stackRel0_pcListRel hsum_lt hstk)
  cases ht : instrTgt? ins with
  | none =>
    have hsP : AVM.step P s = AVM.dstep P ins.sem s := by simp [AVM.step, hget_P]
    have hsP0 : AVM.step P0 s' = AVM.dstep P0 ins.sem s' := by
      simp [AVM.step, hget_P0, ht]
    have hnt_ins : ins.isTerminator = false := isTerminator_false_of_nonCtrl ht hnoRet hnoTrap
    rcases dstep_nonCtrl P P0 ins ht hnoCall hnoCallTbl hnoRet hnoTrap s s' hsfr hmem hsp0 with
      ⟨ht1, _⟩ | ⟨f1, m1, hd1, hd2⟩
    · exact absurd hrun (run_step_trap (by rw [hsP, ht1]) n rs m')
    · have hs1 : AVM.step P s = .next { s with pc := s.pc + 1, frame := f1, mem := m1 } := by
        rw [hsP, hd1]
      have hs2 : AVM.step P0 s' = .next { s' with pc := s'.pc + 1, frame := f1, mem := m1 } := by
        rw [hsP0, hd2]
      obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs1 n rs m' hrun
      have hk1' := closed_next_in_range hfn_cl (by omega) (by omega) (by omega) hg_code hnt_ins
      have hk1 : k + 1 < P.fns[idx].codeLen.toNat := by omega
      have hfl1 : f1.length = P.fns[idx].numSlots.toNat := by
        have hlen := dstep_instr_frame_length hnoCall hnoCallTbl hnoRet hd1
        simpa [hflen] using hlen
      have hrel1 : StateRel0 P P0
          { s with pc := s.pc + 1, frame := f1, mem := m1 }
          { s' with pc := s'.pc + 1, frame := f1, mem := m1 } :=
        ⟨idx, k + 1, hidx, hidx0, hk1, by dsimp only; omega, by dsimp only; omega,
          rfl, hfl1, hsrc, hrc, rfl, hstk⟩
      obtain ⟨n', hn'⟩ := packSlicesZero_init_aux hwf hc htot_lt n1 _ _ hrel1 hrun1
      exact ⟨n' + 1, by simp only [AVM.run, hs2]; exact hn'⟩
  | some tgt =>
    let t2 := UInt32.ofNat (P0.fns[idx].entry.toNat +
      (tgt.toNat - P.fns[idx].entry.toNat))
    have hsP : AVM.step P s = AVM.dstep P ins.sem s := by simp [AVM.step, hget_P]
    have hsP0 : AVM.step P0 s' = AVM.dstep P0 (jmpSetTgt ins t2).sem s' := by
      simp [AVM.step, hget_P0, ht, t2]
    rcases dstep_jmpSetTgt P P0 ins t2 ht s s' hsfr hmem with
      ⟨ht1, _⟩ | ⟨f1, ⟨hd1, hd2⟩ | ⟨hnt, hd1, hd2⟩⟩
    · exact absurd hrun (run_step_trap (by rw [hsP, ht1]) n rs m')
    · have hs1 : AVM.step P s = .next { s with pc := tgt.toNat, frame := f1 } := by
        rw [hsP, hd1]
      have hs2 : AVM.step P0 s' = .next { s' with pc := t2.toNat, frame := f1 } := by
        rw [hsP0, hd2]
      obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs1 n rs m' hrun
      have ⟨hle_t, hlt_t⟩ := jmpTgtLocal?_wf hins_wf ht
      have ht2_nat : t2.toNat = P0.fns[idx].entry.toNat +
          (tgt.toNat - P.fns[idx].entry.toNat) := by
        dsimp only [t2]; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]; omega
      have hfl1 : f1.length = P.fns[idx].numSlots.toNat := by
        have hlen := dstep_instr_frame_length hnoCall hnoCallTbl hnoRet hd1
        simpa [hflen] using hlen
      have hrel1 : StateRel0 P P0
          { s with pc := tgt.toNat, frame := f1 }
          { s' with pc := t2.toNat, frame := f1 } :=
        ⟨idx, tgt.toNat - P.fns[idx].entry.toNat, hidx, hidx0, by omega,
          by dsimp only; omega, ht2_nat, rfl, hfl1, hsrc, hrc, hmem, hstk⟩
      obtain ⟨n', hn'⟩ := packSlicesZero_init_aux hwf hc htot_lt n1 _ _ hrel1 hrun1
      exact ⟨n' + 1, by simp only [AVM.run, hs2]; exact hn'⟩
    · have hs1 : AVM.step P s = .next { s with pc := s.pc + 1, frame := f1 } := by
        rw [hsP, hd1]
      have hs2 : AVM.step P0 s' = .next { s' with pc := s'.pc + 1, frame := f1 } := by
        rw [hsP0, hd2]
      obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs1 n rs m' hrun
      have hnt_ins : ins.isTerminator = false := by
        rw [← isTerm_eq_isTerminator]; exact hnt
      have hk1' := closed_next_in_range hfn_cl (by omega) (by omega) (by omega) hg_code hnt_ins
      have hk1 : k + 1 < P.fns[idx].codeLen.toNat := by omega
      have hfl1 : f1.length = P.fns[idx].numSlots.toNat := by
        have hlen := dstep_instr_frame_length hnoCall hnoCallTbl hnoRet hd1
        simpa [hflen] using hlen
      have hrel1 : StateRel0 P P0
          { s with pc := s.pc + 1, frame := f1 }
          { s' with pc := s'.pc + 1, frame := f1 } :=
        ⟨idx, k + 1, hidx, hidx0, hk1, by dsimp only; omega, by dsimp only; omega,
          rfl, hfl1, hsrc, hrc, hmem, hstk⟩
      obtain ⟨n', hn'⟩ := packSlicesZero_init_aux hwf hc htot_lt n1 _ _ hrel1 hrun1
      exact ⟨n' + 1, by simp only [AVM.run, hs2]; exact hn'⟩
termination_by n

public theorem packSlicesZero_init {P : Prog} {fn : String} {args : List UInt64} {m m' : Mem 64}
    {n : Nat} {rs : List UInt64}
    (hwf : P.wf = true) (hc : P.closed = true) (_hpos : 0 < P.fns.size)
    (htot_lt : totalCodeLen P < 2 ^ 32)
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') :
    let P0 := packSlicesFor P (initSlices0 P)
    ∃ n', AVM.run P0 n' (AVM.init P0 fn args m) = .done rs m' := by
  intro P0
  have hsum_lt : prefixSliceSum (initSlices0 P) P.fns.size < 2 ^ 32 := by
    rw [prefixSliceSum_initSlices0 P P.fns.size (Nat.le_refl _),
      ← totalCodeLen_eq_prefixOrigSum P]
    exact htot_lt
  obtain ⟨hfnNames, hfns_eq, _, hper⟩ :=
    packSlicesFor_props P (initSlices0 P) hsum_lt
  unfold AVM.init at hrun ⊢
  cases hf : P.findFn fn with
  | none =>
    simp only [hf] at hrun
    have htrap : AVM.step P { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] } =
        .trap := by simp [AVM.step]
    exact absurd hrun (run_step_trap htrap n rs m')
  | some idx =>
    have hf0 : P0.findFn fn = some idx := by
      unfold Prog.findFn; rw [hfnNames]; exact hf
    simp only [hf] at hrun
    simp only [hf0]
    cases hg : P.fns[idx]? with
    | none =>
      simp only [hg] at hrun
      have htrap :
          AVM.step P { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] } =
          .trap := by simp [AVM.step]
      exact absurd hrun (run_step_trap htrap n rs m')
    | some fnInfo =>
      have hidx : idx < P.fns.size := by
        rcases Nat.lt_or_ge idx P.fns.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hg; cases hg
      have hidx0 : idx < P0.fns.size := hfns_eq ▸ hidx
      have hfn_eq : P.fns[idx] = fnInfo := by
        simpa [Array.getElem?_eq_getElem hidx] using hg
      have hg0 : P0.fns[idx]? = some P0.fns[idx] := Array.getElem?_eq_getElem hidx0
      obtain ⟨_, _, _, hrc0, hns0, _⟩ := hper idx hidx
      have hmem_fn : P.fns[idx] ∈ P.fns.toList := List.getElem_mem (by simpa using hidx)
      obtain ⟨_, hlen_pos, _, _, _⟩ := prog_wf_fn_props hwf hmem_fn
      simp only [hg] at hrun
      simp only [hg0]
      have hrel0 : StateRel0 P P0
          ⟨fnInfo.entry.toNat, AVM.initFrame fnInfo.numSlots.toNat args,
            fnInfo.retCount.toNat, m, []⟩
          ⟨P0.fns[idx].entry.toNat, AVM.initFrame P0.fns[idx].numSlots.toNat args,
            P0.fns[idx].retCount.toNat, m, []⟩ :=
        ⟨idx, 0, hidx, hidx0, hlen_pos, by dsimp only; simp [hfn_eq], by simp,
          by dsimp only; rw [← hfn_eq, hns0],
          by dsimp only; simp [AVM.initFrame, hfn_eq]; omega,
          by dsimp only; rw [← hfn_eq, hrc0],
          by dsimp only; simp [hfn_eq], rfl, StackRel0.nil⟩
      exact packSlicesZero_init_aux hwf hc htot_lt n _ _ hrel0 hrun

end LeanQbe.T.FastInterp
