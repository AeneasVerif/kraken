module

public import KrakenASL.Proofs.Eval
public meta import Lean

/-! # Frame lemmas for `krakenBranched`

`krakenBranched` is bookkeeping that only `KrakenASL/Step.lean` reads and writes; the spec's own
functions neither read nor write it. `KbFree m` says that running `m` from a state that differs
only in `krakenBranched` gives the same outcome, with the same difference in the final state. It
is closed under the monad's operations and holds of reads of the other fields, so it holds of
`SCTLR_ELx` (proved bottom-up over its call graph), and hence `StackAlignChecked` does not depend
on `krakenBranched`. -/

@[expose] public section

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Spec KrakenASL.Asl

/-- Running `m` commutes with setting `krakenBranched`. -/
structure KbFree {α} (m : M α) : Prop where
  run_eq : ∀ (σ : St) (b : Bool), m.run { σ with krakenBranched := b } =
    (fun p => (p.1, { p.2 with krakenBranched := b })) <$> m.run σ

namespace KbFree

theorem pure' {α} (a : α) : KbFree (pure a : M α) := ⟨fun _ _ => rfl⟩

theorem bind' {α β} {x : M α} {g : α → M β} (hx : KbFree x) (hg : ∀ a, KbFree (g a)) :
    KbFree (x >>= g) := by
  refine ⟨fun σ b => ?_⟩
  simp only [bind_run]
  show (x.run _ >>= fun p => (g p.1).run p.2) =
    _ <$> (x.run σ >>= fun p => (g p.1).run p.2)
  rw [hx.run_eq σ b, bind_map_left, map_bind]
  congr 1
  funext p
  exact (hg p.1).run_eq p.2 b

theorem getThe_bind {α} {g : St → M α} (hg : ∀ s, KbFree (g s))
    (hk : ∀ (s : St) (b : Bool), g { s with krakenBranched := b } = g s) :
    KbFree (getThe St >>= g) := by
  refine ⟨fun σ b => ?_⟩
  simp only [bind_run, getThe_run, Outcome.ok_bind']
  rw [hk σ b]
  exact (hg σ).run_eq σ b

theorem ite' {α} {c : Prop} [Decidable c] {x y : M α} (hx : KbFree x) (hy : KbFree y) :
    KbFree (if c then x else y) := by
  split <;> assumption

theorem dite' {α} {c : Prop} [Decidable c] {x : c → M α} {y : ¬c → M α}
    (hx : ∀ h, KbFree (x h)) (hy : ∀ h, KbFree (y h)) :
    KbFree (if h : c then x h else y h) := by
  split <;> simp only [*]

theorem fail' {α} (msg : String) : KbFree (Asl.fail msg : M α) := ⟨fun _ _ => rfl⟩

theorem lift_fail {α} (msg : String) :
    KbFree (StateT.lift (Asl.fail msg) : M α) := ⟨fun _ _ => rfl⟩

theorem unreachable' {α} (msg : String) : KbFree (Asl.unreachable msg : M α) :=
  ⟨fun _ _ => rfl⟩

theorem assert' (c : Bool) (msg : String) : KbFree (Asl.assert c msg : M Unit) := by
  unfold Asl.assert; split
  · exact pure' _
  · exact fail' _

theorem slice' (x : Bits) (lo n : Int) : KbFree (Bits.slice x lo n : M Bits) := by
  unfold Bits.slice; split
  · exact pure' _
  · exact fail' _

theorem arbBool' : KbFree (Asl.arbBool : M Bool) := ⟨fun _ _ => rfl⟩

/-- A join point `j := v` of the continuation `b`, with `P` the property of `j` that `b` needs. -/
theorem have' {α δ} (P : δ → Prop) {v : δ} {b : δ → M α} (hv : P v)
    (hb : ∀ j, P j → KbFree (b j)) : KbFree (b v) :=
  hb v hv

end KbFree

/-- A leaf of the `kb_free` search: a lemma about a function of the call graph. Extended with
`macro_rules` after each lemma below. -/
syntax "kb_leaf" : tactic

macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply KbFree.arbBool')
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply_assumption)

open Lean Meta Elab Tactic in
/-- On `KbFree (have j := v; b j)`, the do-notation's join point: prove `KbFree (v xs)` for all
arguments `xs` once, and `KbFree (b j)` from that for a fresh `j`, instead of inlining `v` into
each use. -/
elab "kb_have" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (α, m) := t.app2? ``KbFree | throwError "kb_have: not a KbFree goal"
    let .letE n ty v b _ := m.headBeta | throwError "kb_have: not a join point"
    let kb := t.appFn!.appFn!
    let P ← withLocalDeclD n ty fun j => do
      let body ← forallTelescopeReducing ty fun xs _ => do
        mkForallFVars xs (← mkAppM ``KbFree #[mkAppN j xs])
      mkLambdaFVars #[j] body
    let hv ← mkFreshExprSyntheticOpaqueMVar (mkApp P v).headBeta
    let hbTy ← withLocalDeclD n ty fun j => do
      mkForallFVars #[j] (← mkArrow (mkApp P j).headBeta (mkApp2 kb α (b.instantiate1 j)))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    g.assign (mkAppN (mkConst ``KbFree.have') #[α, ty, P, v, .lam n ty b .default, hv, hb])
    replaceMainGoal [hv.mvarId!, hb.mvarId!]

/-- Prove `KbFree m` for an unfolded `m` by the closure lemmas. -/
macro "kb_free" : tactic => `(tactic| repeat' (first
  | kb_have
  | with_reducible apply KbFree.getThe_bind
  | with_reducible apply KbFree.bind'
  | with_reducible apply KbFree.ite'
  | with_reducible apply KbFree.dite'
  | with_reducible apply KbFree.pure'
  | (intro)
  | rfl
  | with_reducible apply KbFree.fail'
  | with_reducible apply KbFree.lift_fail
  | with_reducible apply KbFree.unreachable'
  | with_reducible apply KbFree.assert'
  | with_reducible apply KbFree.slice'
  | kb_leaf
  | split
  | dsimp -zeta only))

theorem IsFeatureImplemented_kbFree (f : Feature) : KbFree (IsFeatureImplemented f) := by
  unfold IsFeatureImplemented; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply IsFeatureImplemented_kbFree)

theorem HCR_EL2_kbFree : KbFree HCR_EL2 := by unfold HCR_EL2; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply HCR_EL2_kbFree)

theorem SCR_kbFree : KbFree SCR := by unfold SCR; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply SCR_kbFree)

theorem SCR_EL3_kbFree : KbFree SCR_EL3 := by unfold SCR_EL3; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply SCR_EL3_kbFree)

theorem SCTLR_EL1_kbFree : KbFree SCTLR_EL1 := by unfold SCTLR_EL1; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply SCTLR_EL1_kbFree)

theorem SCTLR_EL2_kbFree : KbFree SCTLR_EL2 := by unfold SCTLR_EL2; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply SCTLR_EL2_kbFree)

theorem SCTLR_EL3_kbFree : KbFree SCTLR_EL3 := by unfold SCTLR_EL3; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply SCTLR_EL3_kbFree)

theorem EffectiveHCR_EL2_E2H_kbFree : KbFree EffectiveHCR_EL2_E2H := by
  unfold EffectiveHCR_EL2_E2H; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply EffectiveHCR_EL2_E2H_kbFree)

theorem HaveEL_kbFree (el : Bits) : KbFree (HaveEL el) := by unfold HaveEL; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply HaveEL_kbFree)

theorem HaveSecureState_kbFree : KbFree HaveSecureState := by
  unfold HaveSecureState; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply HaveSecureState_kbFree)

theorem HaveAArch32EL_kbFree (el : Bits) : KbFree (HaveAArch32EL el) := by
  unfold HaveAArch32EL; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply HaveAArch32EL_kbFree)

theorem HaveAArch64_kbFree : KbFree HaveAArch64 := by unfold HaveAArch64; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply HaveAArch64_kbFree)

theorem SecureOnlyImplementation_kbFree : KbFree SecureOnlyImplementation := by
  unfold SecureOnlyImplementation; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply SecureOnlyImplementation_kbFree)

theorem IsSecureBelowEL3_kbFree : KbFree IsSecureBelowEL3 := by
  unfold IsSecureBelowEL3; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply IsSecureBelowEL3_kbFree)

/-- The fuel-recursive group at fuel `n`. -/
def RecKb (n : Nat) : Prop :=
  (∀ el, KbFree (ELUsingAArch32_rec n el)) ∧
  (∀ el sec, KbFree (ELStateUsingAArch32_rec n el sec)) ∧
  (∀ el sec, KbFree (ELStateUsingAArch32K_rec n el sec)) ∧
  KbFree (EL2Enabled_rec n) ∧
  (∀ el, KbFree (ELIsInHost_rec n el)) ∧
  KbFree (EffectiveSCR_EL3_RW_rec n) ∧
  KbFree (EffectiveSCR_EL3_NS_rec n) ∧
  KbFree (IsSecureEL2Enabled_rec n)

theorem RecKb.zero : RecKb 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [ELUsingAArch32_rec, ELStateUsingAArch32_rec, ELStateUsingAArch32K_rec,
      EL2Enabled_rec, ELIsInHost_rec, EffectiveSCR_EL3_RW_rec, EffectiveSCR_EL3_NS_rec,
      IsSecureEL2Enabled_rec] <;>
    exact KbFree.lift_fail _

theorem ELUsingAArch32_rec_succ {n : Nat} (h : RecKb n) :
    ∀ el, KbFree (ELUsingAArch32_rec (n + 1) el) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  intro el; rw [ELUsingAArch32_rec]; kb_free

theorem ELStateUsingAArch32_rec_succ {n : Nat} (h : RecKb n) :
    ∀ el sec, KbFree (ELStateUsingAArch32_rec (n + 1) el sec) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  intro el sec; rw [ELStateUsingAArch32_rec]; kb_free

theorem ELStateUsingAArch32K_rec_succ {n : Nat} (h : RecKb n) :
    ∀ el sec, KbFree (ELStateUsingAArch32K_rec (n + 1) el sec) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  intro el sec; rw [ELStateUsingAArch32K_rec]; kb_free

theorem EL2Enabled_rec_succ {n : Nat} (h : RecKb n) :
    KbFree (EL2Enabled_rec (n + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  rw [EL2Enabled_rec]; kb_free

theorem ELIsInHost_rec_succ {n : Nat} (h : RecKb n) :
    ∀ el, KbFree (ELIsInHost_rec (n + 1) el) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  intro el; rw [ELIsInHost_rec]; kb_free

theorem EffectiveSCR_EL3_RW_rec_succ {n : Nat} (h : RecKb n) :
    KbFree (EffectiveSCR_EL3_RW_rec (n + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  rw [EffectiveSCR_EL3_RW_rec]; kb_free

theorem EffectiveSCR_EL3_NS_rec_succ {n : Nat} (h : RecKb n) :
    KbFree (EffectiveSCR_EL3_NS_rec (n + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  rw [EffectiveSCR_EL3_NS_rec]; kb_free

theorem IsSecureEL2Enabled_rec_succ {n : Nat} (h : RecKb n) :
    KbFree (IsSecureEL2Enabled_rec (n + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  rw [IsSecureEL2Enabled_rec]; kb_free

theorem rec_kbFree (n : Nat) : RecKb n := by
  induction n with
  | zero => exact RecKb.zero
  | succ n ih =>
    exact ⟨ELUsingAArch32_rec_succ ih, ELStateUsingAArch32_rec_succ ih,
      ELStateUsingAArch32K_rec_succ ih, EL2Enabled_rec_succ ih, ELIsInHost_rec_succ ih,
      EffectiveSCR_EL3_RW_rec_succ ih, EffectiveSCR_EL3_NS_rec_succ ih,
      IsSecureEL2Enabled_rec_succ ih⟩

theorem ELUsingAArch32_kbFree (el : Bits) : KbFree (ELUsingAArch32 el) :=
  (rec_kbFree _).1 el
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply ELUsingAArch32_kbFree)

theorem ELIsInHost_kbFree (el : Bits) : KbFree (ELIsInHost el) :=
  (rec_kbFree _).2.2.2.2.1 el
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply ELIsInHost_kbFree)

theorem S1TranslationRegime_kbFree (el : Bits) : KbFree (S1TranslationRegime el) := by
  unfold S1TranslationRegime; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply S1TranslationRegime_kbFree)

theorem S1TranslationRegime1_kbFree : KbFree «S1TranslationRegime-1» := by
  unfold «S1TranslationRegime-1»; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply S1TranslationRegime1_kbFree)

theorem SCTLR_EL_kbFree (r : Bits) : KbFree (SCTLR_EL r) := by unfold SCTLR_EL; kb_free
macro_rules
  | `(tactic| kb_leaf) =>
    `(tactic| with_reducible apply SCTLR_EL_kbFree)

theorem SCTLR_ELx_kbFree : KbFree SCTLR_ELx := by unfold SCTLR_ELx; kb_free

end KrakenASL.Proofs

namespace KrakenASL

open Spec

/-- `SCTLR_ELx` neither reads nor writes `krakenBranched`. -/
theorem sctlr_elx_krakenBranched (σ : St) (b : Bool) :
    SCTLR_ELx.run { σ with krakenBranched := b } =
      (fun p => (p.1, { p.2 with krakenBranched := b })) <$> SCTLR_ELx.run σ :=
  Proofs.SCTLR_ELx_kbFree.run_eq σ b

theorem StackAlignChecked.krakenBranched {σ : St} (b : Bool) (h : StackAlignChecked σ) :
    StackAlignChecked { σ with krakenBranched := b } := by
  obtain ⟨v, hv, h4⟩ := h
  refine ⟨v, ?_, h4⟩
  rw [sctlr_elx_krakenBranched, hv]
  rfl

end KrakenASL
