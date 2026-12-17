/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelIndAdd
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl

/-!
# Full Environment Soundness & Consistency (`LeanKernel/Spec/ModelEnv`)

Assembles all non-inductive (`ModelExpr`, `ModelQuot`) and mutual inductive (`ModelIndAdd`)
extension-preservation theorems into a single end-to-end semantic model construction for
`VEnv.WFStd3` (`0` `sorry`, `<= std3`):
- `RespectsStdHooks`: ensures the 4 built-in kernel hook names (`Eq`, `Iff`, `Nonempty`,
  `False`) are only declared via their standard Lean 4 prelude inductives (`canonEqDecl`,
  `canonIffDecl`, `canonNonemptyDecl`, `canonFalseDecl`), preventing spoofed hook definitions
  such as `inductive Nonempty α : Prop | boom`,
- `AddDeclB` & `WFStd3B`: universe-bounded `<= std3` environment formation
  parameterized over `(InBound : Nat → Prop)`,
- `WFStd3StdHooks` & `wfStd3StdHooks_to_wfStd3B_top`: direct bridge from unmodified
  unbounded `VEnv.WFStd3` (with `RespectsStdHooks`) into `WFStd3B (fun _ => True) VBudget.top`,
- `wfStd3B_model_exists`: constructs a full `EnvModel` + `DefEqSubtermOk` + `HasAllStdHooks`
  for any `WFStd3B InBound bud env` in any `SemHierarchy InBound`,
- `wfStd3B_consistent`: semantic consistency (`¬ ∃ t, HasTypeB ... t (.const "False" [])`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Standard Prelude Hook Discipline & Bounded `WFStd3B` -/

/-- Canonical `VName` for `False` (definitionally equal to `Spec.Cert.vNameFalse`). -/
@[expose] def stdFalseName : VName := VName.mkStr1 "False"

/-- Names declared by a `VDecl`. -/
@[expose] def declDeclaredNames : VDecl → List VName
  | .ax nm _ _ => [nm]
  | .defn nm _ _ _ => [nm]
  | .thm nm _ _ _ => [nm]
  | .opaq nm _ _ _ => [nm]
  | .quot => [vNameQuot, vNameQuotMk, vNameQuotLift, vNameQuotInd]
  | .induct d => d.allDeclaredNames

/-- Standard-prelude hook discipline: if a declaration introduces one of the built-in kernel-hook
names (`Eq`, `Iff`, `Nonempty`, `Quot`, `Quot.mk`, `False`), it must be its canonical Lean 4
prelude declaration (`canonEqDecl`, `canonIffDecl`, `canonNonemptyDecl`, `.quot`,
`canonFalseDecl`). -/
@[expose] def RespectsStdHooks (d : VDecl) : Prop :=
  (vNameEq ∈ declDeclaredNames d → d = .induct canonEqDecl) ∧
  (vNameIff ∈ declDeclaredNames d → d = .induct canonIffDecl) ∧
  (vNameNonempty ∈ declDeclaredNames d → d = .induct canonNonemptyDecl) ∧
  (vNameQuot ∈ declDeclaredNames d → d = .quot) ∧
  (vNameQuotMk ∈ declDeclaredNames d → d = .quot) ∧
  (stdFalseName ∈ declDeclaredNames d → d = .induct canonFalseDecl)

/-- Unbounded `<= std3` environment well-formedness (`VEnv.WFStd3`) where any declaration
introducing the built-in kernel hook names respects `RespectsStdHooks`. -/
inductive WFStd3StdHooks : VEnv → Prop where
  | empty : WFStd3StdHooks VEnv.empty
  | decl {env env' : VEnv} {d : VDecl} :
      WFStd3StdHooks env →
      d.IsStd3Safe →
      RespectsStdHooks d →
      VEnv.AddDecl env d env' →
      WFStd3StdHooks env'

theorem WFStd3StdHooks.toWFStd3 {env : VEnv} (h : WFStd3StdHooks env) : env.WFStd3 := by
  induction h with
  | empty => exact .empty
  | decl _ hsafe _ hadd ih => exact .decl ih hsafe hadd

theorem WFStd3StdHooks.closed {env : VEnv} (h : WFStd3StdHooks env) : env.Closed :=
  h.toWFStd3.closed

/-- Universe-bounded single-step `<= std3` environment extension `AddDeclB`. -/
inductive AddDeclB (InBound : Nat → Prop) : VBudget → VEnv → VDecl → VBudget → VEnv → Prop where
  | axPropext {bud bud' : VBudget} {env : VEnv} :
      env.constants vNamePropext = none →
      env.constants vNameEq ≠ none →
      env.constants vNameIff ≠ none →
      (∀ c us, c ≠ vNamePropext → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      AddDeclB InBound bud env (.ax vNamePropext 0 vPropextType)
        bud' (env.addConstRaw vNamePropext ⟨0, vPropextType⟩)
  | axQuotSound {bud bud' : VBudget} {env : VEnv} :
      env.constants vNameQuotSound = none →
      env.constants vNameEq ≠ none →
      env.constants vNameQuot ≠ none →
      env.constants vNameQuotMk ≠ none →
      (∀ c us, c ≠ vNameQuotSound → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ u, bud'.okConst vNameQuotSound [u] → InBound u) →
      AddDeclB InBound bud env (.ax vNameQuotSound 1 vQuotSoundType)
        bud' (env.addConstRaw vNameQuotSound ⟨1, vQuotSoundType⟩)
  | axClassicalChoice {bud bud' : VBudget} {env : VEnv} :
      env.constants vNameClassicalChoice = none →
      env.constants vNameNonempty ≠ none →
      (∀ c us, c ≠ vNameClassicalChoice → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ u, bud'.okConst vNameClassicalChoice [u] → InBound u) →
      AddDeclB InBound bud env (.ax vNameClassicalChoice 1 vClassicalChoiceType)
        bud' (env.addConstRaw vNameClassicalChoice ⟨1, vClassicalChoiceType⟩)
  | defn {bud bud' : VBudget} {env : VEnv} {name : VName} {uvars : Nat} {ty val : VExpr} :
      env.constants name = none →
      RespectsStdHooks (.defn name uvars ty val) →
      ty.WF uvars 0 →
      val.WF uvars 0 →
      ty.hasConst (fun n => (env.constants n).isNone) = false →
      val.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ c us, c ≠ name → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
        bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ us, us.length = uvars →
        (bud'.okConst name us ∨ bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val,
          ty⟩ us) →
        HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty) →
      AddDeclB InBound bud env (.defn name uvars ty val)
        bud' ((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
          ⟨uvars, .const name (VLevel.params uvars), val, ty⟩)
  | thm {bud bud' : VBudget} {env : VEnv} {name : VName} {uvars : Nat} {ty val : VExpr} :
      env.constants name = none →
      RespectsStdHooks (.thm name uvars ty val) →
      ty.WF uvars 0 →
      val.WF uvars 0 →
      ty.hasConst (fun n => (env.constants n).isNone) = false →
      val.hasConst (fun n => (env.constants n).isNone) = false →
      (∀ c us, c ≠ name → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ us, us.length = uvars → bud'.okConst name us →
        HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty) →
      AddDeclB InBound bud env (.thm name uvars ty val)
        bud' (env.addConstRaw name ⟨uvars, ty⟩)
  | quot {bud bud' : VBudget} {env : VEnv} :
      QuotPrecond env →
      (∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
        bud'.okConst c us → bud.okConst c us) →
      (∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq → bud'.okDefEq df us → bud.okDefEq df us) →
      (∀ u, (bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
        bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u]) → InBound u) →
      (∀ u w, (bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w]) →
        InBound u ∧ InBound w) →
      AddDeclB InBound bud env .quot bud' env.addQuot
  | induct {bud : VBudget} {env : VEnv} {decl : VInductDecl} {okInd : List Nat → Prop} :
      InductWFB InBound bud env decl okInd →
      RespectsStdHooks (.induct decl) →
      AddDeclB InBound bud env (.induct decl)
        (addInductBudget (InBound := InBound) bud decl okInd) (decl.addInduct env)

/-- Empty budget (accepts no constants or defeqs; base of `WFStd3B`). -/
@[expose] def VBudget.empty : VBudget :=
  { okConst := fun _ _ => False, okDefEq := fun _ _ => False }

/-- Universe-bounded `<= std3` environment well-formedness (`WFStd3B InBound bud env`). -/
inductive WFStd3B (InBound : Nat → Prop) : VBudget → VEnv → Prop where
  | empty {bud : VBudget} : WFStd3B InBound bud VEnv.empty
  | decl {bud bud' : VBudget} {env env' : VEnv} {d : VDecl} :
      WFStd3B InBound bud env →
      AddDeclB InBound bud env d bud' env' →
      WFStd3B InBound bud' env'

/-- Every universe-bounded `WFStd3B` environment is closed (`env.Closed`), independently of any
semantic hierarchy `SemHierarchy InBound`. -/
theorem WFStd3B.closed {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    (hwf : WFStd3B InBound bud env) : env.Closed := by
  induction hwf with
  | empty => exact VEnv.closed_empty
  | decl _ hadd ih =>
    cases hadd with
    | axPropext _ _ _ _ _ => exact VEnv.closed_addConstRaw ih vPropextType_wf
    | axQuotSound _ _ _ _ _ _ _ => exact VEnv.closed_addConstRaw ih vQuotSoundType_wf
    | axClassicalChoice _ _ _ _ _ => exact VEnv.closed_addConstRaw ih vClassicalChoiceType_wf
    | defn _ _ htwf hvwf _ _ _ _ _ =>
      exact VEnv.closed_addDefEq (VEnv.closed_addConstRaw ih htwf)
        ⟨VLevel.params_wf _, trivial⟩ hvwf htwf
    | thm _ _ htwf _ _ _ _ _ _ => exact VEnv.closed_addConstRaw ih htwf
    | quot _ _ _ _ _ => exact VEnv.closed_addQuot ih
    | induct hwfb _ => exact VInductDecl.closed_addInduct ih hwfb.wf

/-! ## 2. Lifting Unbounded `VEnv.IsDefEq` / `WFStd3StdHooks` to `WFStd3B (fun _ =>
    True) VBudget.top` -/

/-- Every `VEnv.IsDefEq` derivation lifts directly to `IsDefEqB (fun _ => True) VBudget.top`. -/
theorem isDefEq_to_isDefEqB_top {env : VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {e1 e2 A : VExpr} (h : env.IsDefEq U Γ e1 e2 A) :
    IsDefEqB (fun _ => True) VBudget.top env U v Γ e1 e2 A :=
  isDefEq_to_isDefEqB_unbounded h

/-- Every `VTelescopeWF` lifts to `VTelescopeWFB (fun _ => True) VBudget.top`. -/
theorem vTelescopeWF_to_wfb_top {env : VEnv} {U : Nat} {v : Nat → Nat} :
    ∀ {Γ tele : List VExpr}, VTelescopeWF env U Γ tele →
      VTelescopeWFB (fun _ => True) VBudget.top env U v Γ tele
  | _, _, .nil => .nil
  | _, _, .cons hA hrest =>
    .cons trivial (isDefEq_to_isDefEqB_top hA) (vTelescopeWF_to_wfb_top hrest)

/-- Every `VCtorFieldsWF` lifts to `VCtorFieldsWFB (fun _ => True) VBudget.top`. -/
theorem vCtorFieldsWF_to_wfb_top {decl : VInductDecl} {envInd : VEnv} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      VCtorFieldsWF decl envInd fi Γ fs ss →
      VCtorFieldsWFB (fun _ => True) VBudget.top decl envInd v fi Γ fs ss
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hwf hle hF hPos hrest =>
    .cons hwf hle trivial (isDefEq_to_isDefEqB_top hF) hPos (vCtorFieldsWF_to_wfb_top hrest)

/-- Every `VIndexArgsWF` lifts to `VIndexArgsWFB (fun _ => True) VBudget.top`. -/
theorem vIndexArgsWF_to_wfb_top {env : VEnv} {U P F : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    ∀ {prev args Js : List VExpr},
      VIndexArgsWF env U P F Γ prev args Js →
      VIndexArgsWFB (fun _ => True) VBudget.top env U P F v Γ prev args Js
  | _, _, _, .nil => .nil
  | _, _, _, .cons ha hrest =>
    .cons (isDefEq_to_isDefEqB_top ha) (vIndexArgsWF_to_wfb_top hrest)

/-- Every `VInductDecl.WF` lifts to `InductWFB (fun _ => True) VBudget.top`. -/
theorem vInductDecl_wf_to_wfb_top {env : VEnv} {decl : VInductDecl} (hwf : decl.WF env) :
    InductWFB (fun _ => True) VBudget.top env decl (fun _ => True) where
  wf := hwf
  ok_valid := fun us _ _ => by
    refine ⟨trivial, vTelescopeWF_to_wfb_top hwf.params_wf,
      fun it hit => vTelescopeWF_to_wfb_top (hwf.indices_wf it hit),
      fun it hit c hc => ?_⟩
    obtain ⟨hcf, _, hia⟩ := hwf.ctors_wf it hit c hc
    have hbud : addIndTypesBudget VBudget.top decl (fun _ => True) = VBudget.top := by
      simp only [addIndTypesBudget, VBudget.top]
      congr 1; funext c us; split <;> rfl
    rw [hbud]
    exact ⟨vCtorFieldsWF_to_wfb_top hcf, vIndexArgsWF_to_wfb_top hia⟩

/-- Every `WFStd3StdHooks` derivation satisfies `EnvUsesOnlyDeclared` and lifts to
`WFStd3B (fun _ => True) VBudget.top`! -/
theorem wfStd3StdHooks_to_wfStd3B_top {env : VEnv} (hwf : WFStd3StdHooks env) :
    EnvUsesOnlyDeclared env ∧ WFStd3B (fun _ => True) VBudget.top env := by
  induction hwf with
  | empty => exact ⟨envUsesOnlyDeclared_empty, .empty⟩
  | @decl env env' d _ hsafe hhooks hadd ih =>
    obtain ⟨huses, hB⟩ := ih
    cases hadd with
    | ax hfresh hty htwf =>
      rename_i name uvars ty u
      have hu := (isDefEq_usesOnlyDeclared huses (fun _ h => False.elim (List.not_mem_nil h)) hty).1
      have huses' : EnvUsesOnlyDeclared (env.addConstRaw name ⟨uvars, ty⟩) :=
        envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env (VEnv.le_addConstRaw hfresh)
          hu)
      refine ⟨huses', ?_⟩
      simp only [VDecl.IsStd3Safe] at hsafe
      rcases hsafe with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hEqC : env.constants vNameEq ≠ none := by
          intro h0; simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hu
        have hIffC : env.constants vNameIff ≠ none := by
          intro h0; simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hu
        exact .decl hB (.axPropext hfresh hEqC hIffC (fun _ _ _ _ => trivial)
          (fun _ _ _ => trivial))
      · have hEqC : env.constants vNameEq ≠ none := by
          intro h0; simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hu
        have hQC : env.constants vNameQuot ≠ none := by
          intro h0; simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hu
        have hMkC : env.constants vNameQuotMk ≠ none := by
          intro h0; simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hu
        exact .decl hB (.axQuotSound hfresh hEqC hQC hMkC (fun _ _ _ _ => trivial) (fun _ _ _ =>
          trivial) (fun _ _ => trivial))
      · have hNeC : env.constants vNameNonempty ≠ none := by
          intro h0; simp [vClassicalChoiceType, VExpr.hasConst, h0] at hu
        exact .decl hB (.axClassicalChoice hfresh hNeC (fun _ _ _ _ => trivial) (fun _ _ _ =>
          trivial) (fun _ _ => trivial))
    | defn hfresh hty hval htwf hvwf =>
      rename_i name uvars ty val u
      have huT := (isDefEq_usesOnlyDeclared huses (fun _ h =>
        False.elim (List.not_mem_nil h)) hty).1
      have huV := (isDefEq_usesOnlyDeclared huses (fun _ h =>
        False.elim (List.not_mem_nil h)) hval).1
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses1 := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle huT)
      have huses' := envUsesOnlyDeclared_addDefEq
        (df := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) huses1
        (by simp [VExpr.hasConst,
          VEnv.addConstRaw]) (hasConst_le_env hle huV) (hasConst_le_env hle huT)
      exact ⟨huses', .decl hB (.defn hfresh hhooks htwf hvwf huT huV
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ =>
          isDefEq_to_isDefEqB_top hval))⟩
    | thm hfresh hty hval htwf hvwf =>
      rename_i name uvars ty val
      have huT := (isDefEq_usesOnlyDeclared huses (fun _ h =>
        False.elim (List.not_mem_nil h)) hty).1
      have huV := (isDefEq_usesOnlyDeclared huses (fun _ h =>
        False.elim (List.not_mem_nil h)) hval).1
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses' := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle huT)
      exact ⟨huses', .decl hB (.thm hfresh hhooks htwf hvwf huT huV
        (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ =>
          isDefEq_to_isDefEqB_top hval))⟩
    | opaq _ _ _ _ _ => exact False.elim hsafe
    | quot hp =>
      exact ⟨envUsesOnlyDeclared_addQuot hp huses, .decl hB (.quot hp
        (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ => trivial) (fun _ _ _ => ⟨trivial, trivial⟩))⟩
    | induct hdwf =>
      rename_i decl
      have hbud := addInductBudget_top decl
      refine ⟨envUsesOnlyDeclared_addInduct huses hdwf, ?_⟩
      rw [← hbud]
      exact .decl hB (.induct (vInductDecl_wf_to_wfb_top hdwf) hhooks)

/-! ## 3. Canonical Hook Invariant (`HasAllStdHooks`) & `DefEqSubtermOk` Helpers -/

/-- Combined canonical semantic hook invariant on `(env, M)`: whenever any of `Eq`, `Iff`,
`Nonempty`, `Quot`, or `False` has been declared in `env`, `M` gives it canonical semantics! -/
@[expose] noncomputable def HasAllStdHooks {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (env : VEnv) (M : ConstInterp H) : Prop :=
  ((env.constants vNameEq).isSome →
    HasCanonicalEq H M ∧ H.rawApp (M.val vNameEq [0]) (H.USetoid 0 H.inBound_zero) = H.empty) ∧
  ((env.constants vNameIff).isSome → HasCanonicalIff H M) ∧
  ((env.constants vNameNonempty).isSome → HasCanonicalNonempty H M) ∧
  ((env.constants vNameQuot).isSome → HasCanonicalQuot H M) ∧
  ((env.constants stdFalseName).isSome → HasCanonicalFalse H M stdFalseName)

private theorem hasAllStdHooks_empty {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) : HasAllStdHooks H VEnv.empty M :=
  ⟨fun h => by simp [VEnv.empty] at h,
   fun h => by simp [VEnv.empty] at h,
   fun h => by simp [VEnv.empty] at h,
   fun h => by simp [VEnv.empty] at h,
   fun h => by simp [VEnv.empty] at h⟩

private theorem hasAllStdHooks_addConstRaw_nonHook {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {nm : VName} {ci : VConstant} {f : List Nat → H.Val}
    (hh : HasAllStdHooks H env M)
    (h1 : nm ≠ vNameEq) (h2 : nm ≠ vNameIff) (h3 : nm ≠ vNameNonempty)
    (h4 : nm ≠ vNameQuot) (h5 : nm ≠ vNameQuotMk) (h6 : nm ≠ stdFalseName) :
    HasAllStdHooks H (env.addConstRaw nm ci) (M.update nm f) := by
  have hupd : ∀ c us, c ≠ nm → (M.update nm f).val c us = M.val c us := fun c us hne => by
    simp [ConstInterp.update, hne]
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · simp only [VEnv.addConstRaw, Ne.symm h1, ↓reduceIte] at hc
    obtain ⟨heq, heq0⟩ := hh.1 hc
    refine ⟨fun u hu S a b hS ha hb => ?_, ?_⟩
    · rw [hupd _ _ (Ne.symm h1)]; exact heq u hu S a b hS ha hb
    · rw [hupd _ _ (Ne.symm h1)]; exact heq0
  · simp only [VEnv.addConstRaw, Ne.symm h2, ↓reduceIte] at hc
    intro a b ha hb; rw [hupd _ _ (Ne.symm h2)]; exact hh.2.1 hc a b ha hb
  · simp only [VEnv.addConstRaw, Ne.symm h3, ↓reduceIte] at hc
    intro u hu S hS; rw [hupd _ _ (Ne.symm h3)]; exact hh.2.2.1 hc u hu S hS
  · simp only [VEnv.addConstRaw, Ne.symm h4, ↓reduceIte] at hc
    obtain ⟨hq1, hq2⟩ := hh.2.2.2.1 hc
    exact ⟨fun u hu S r hS hr => by rw [hupd _ _ (Ne.symm h4)]; exact hq1 u hu S r hS hr,
           fun u hu S r a hS hr ha => by rw [hupd _ _ (Ne.symm h5)]; exact hq2 u hu S r a hS hr ha⟩
  · simp only [VEnv.addConstRaw, Ne.symm h6, ↓reduceIte] at hc
    dsimp only [HasCanonicalFalse]; rw [hupd _ _ (Ne.symm h6)]; exact hh.2.2.2.2 hc

private theorem defEqSubtermOk_addDefn {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    {nm : VName} {uvars : Nat} {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M) (hfresh : env.constants nm = none)
    (htwf : ty.WF uvars 0)
    (hvalUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty) :
    DefEqSubtermOk H bud'
      ((env.addConstRaw nm ⟨uvars, ty⟩).addDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩)
      (M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val) := by
  let env' := (env.addConstRaw nm ⟨uvars, ty⟩).addDefEq ⟨uvars, .const nm (VLevel.params uvars),
    val, ty⟩
  let M' := M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val
  have hleC : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c := by
    intro c hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some ci =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [env', VEnv.addDefEq, VEnv.addConstRaw, hne, h0]
  have hAgree : ∀ c vs, (env.constants c).isSome = true → M'.val c vs = M.val c vs := by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some ci =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [M', ConstInterp.update, hne]
  have hAgreeNone : ∀ c vs, (env.constants c).isNone = false → M'.val c vs = M.val c vs := by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ => exact hAgree c vs (by simp [h0])
  intro df us hdf hlen hok
  rcases hdf with hdfOld | rfl
  · have hne : df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := by
      intro hEq; subst hEq
      have hno := (huses.2 _ hdfOld).1
      simp [VExpr.hasConst, hfresh] at hno
    obtain ⟨hL, hR⟩ := hsub df us hdfOld hlen (hbudD df us hne hok)
    have hu := huses.2 df hdfOld
    have hTyEq : evalExpr H M' (fun i => us.getD i 0) [] df.type =
        evalExpr H M (fun i => us.getD i 0) [] df.type :=
      evalExpr_hasConst_false H _ hu.2.2 hAgreeNone []
    dsimp only; rw [hTyEq]
    exact ⟨semTyped_congr_env_const hleC hAgree huses hu.1 hL,
           semTyped_congr_env_const hleC hAgree huses hu.2.1 hR⟩
  · refine ⟨?_, ?_⟩
    · simp only [SemTyped, VEnv.addDefEq, VEnv.addConstRaw, ↓reduceIte, VExpr.instL_id htwf.1]
    · have hst := (hvalTy us hlen hok).semTyped hcl hM hsub .nil
      have hTyEq : evalExpr H M' (fun i => us.getD i 0) [] ty =
          evalExpr H M (fun i => us.getD i 0) [] ty := by
        have htyU := (isDefEq_usesOnlyDeclared huses (fun _ h =>
          False.elim (List.not_mem_nil h)) (hvalTy us hlen hok).toIsDefEq).2.2
        exact evalExpr_hasConst_false H _ htyU hAgreeNone []
      dsimp only; rw [hTyEq]
      exact semTyped_congr_env_const hleC hAgree huses hvalUses hst.1

private theorem defEqSubtermOk_addQuot {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hsub : DefEqSubtermOk H bud env M)
    (hp : QuotPrecond env)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq → bud'.okDefEq df us →
      bud.okDefEq df us) :
    DefEqSubtermOk H bud' env.addQuot (interpQuot H M) := by
  have hle := VEnv.le_addQuot hp
  have hleC : ∀ c, (env.constants c).isSome = true → env.addQuot.constants c = env.constants c := by
    intro c hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some ci => exact hle.1 c ci h0
  have hAgree : ∀ c vs, (env.constants c).isSome = true → (interpQuot H M).val c vs = M.val c vs :=
    by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have h1 : c ≠ vNameQuot := fun h => by rw [h, hp.2.2.1] at h0; cases h0
      have h2 : c ≠ vNameQuotMk := fun h => by rw [h, hp.2.2.2.1] at h0; cases h0
      have h3 : c ≠ vNameQuotLift := fun h => by rw [h, hp.2.2.2.2.1] at h0; cases h0
      have h4 : c ≠ vNameQuotInd := fun h => by rw [h, hp.2.2.2.2.2] at h0; cases h0
      simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]
  have hAgreeNone : ∀ c vs,
    (env.constants c).isNone = false → (interpQuot H M).val c vs = M.val c vs := by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ => exact hAgree c vs (by simp [h0])
  intro df us hdf hlen hok
  rcases hdf with hdfOld | hmem
  · have hne1 : df ≠ vQuotLiftDefEq := by
      intro h; subst h; have h0 := (huses.2 _ hdfOld).1
      simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at h0
    have hne2 : df ≠ vQuotIndDefEq := by
      intro h; subst h; have h0 := (huses.2 _ hdfOld).1
      simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at h0
    obtain ⟨hL, hR⟩ := hsub df us hdfOld hlen (hbudD df us hne1 hne2 hok)
    have hu := huses.2 df hdfOld
    have hTyEq : evalExpr H (interpQuot H M) (fun i => us.getD i 0) [] df.type =
        evalExpr H M (fun i => us.getD i 0) [] df.type :=
      evalExpr_hasConst_false H _ hu.2.2 hAgreeNone []
    dsimp only; rw [hTyEq]
    exact ⟨semTyped_congr_env_const hleC hAgree huses hu.1 hL,
           semTyped_congr_env_const hleC hAgree huses hu.2.1 hR⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact ⟨trivial, trivial⟩

/-! ## 4. Master Model Existence & Consistency Theorems (`wfStd3B_model_exists`,
    `wfStd3B_consistent`) -/

/-- **Master Soundness & Model-Existence Theorem (`wfStd3B_model_exists`)**:
for ANY `SemHierarchy InBound` and ANY universe-bounded `<= std3` environment
`WFStd3B InBound bud env`, there exists a sound semantic interpretation `M : ConstInterp H`
satisfying `EnvModel H bud env M`, `DefEqSubtermOk H bud env M`, and `HasAllStdHooks H env M`! -/
theorem wfStd3B_model_exists {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : VEnv} (hwf : WFStd3B InBound bud env) :
    env.Closed ∧ EnvUsesOnlyDeclared env ∧
    ∃ M : ConstInterp H,
      EnvModel H bud env M ∧
      DefEqSubtermOk H bud env M ∧
      HasAllStdHooks H env M := by
  induction hwf with
  | empty =>
    exact ⟨VEnv.closed_empty, envUsesOnlyDeclared_empty, ⟨fun _ _ => H.empty⟩,
      ⟨(fun _ _ _ h => nomatch h), (fun _ _ h => False.elim h)⟩,
      (fun _ _ h => False.elim h), hasAllStdHooks_empty H _⟩
  | @decl bud bud' env env' d _ hadd ih =>
    obtain ⟨hcl, huses, M, hM, hsub, hhooks⟩ := ih
    cases hadd with
    | axPropext hfresh hEqC hIffC hbudC hbudD =>
      have htyWf : vPropextType.WF 0 0 := vPropextType_wf
      have hEqS : (env.constants vNameEq).isSome = true := by
        cases h0 : env.constants vNameEq with
        | none => exact False.elim (hEqC h0)
        | some _ => rfl
      have hIffS : (env.constants vNameIff).isSome = true := by
        cases h0 : env.constants vNameIff with
        | none => exact False.elim (hIffC h0)
        | some _ => rfl
      have htyUses : vPropextType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vPropextType, VExpr.apps, VExpr.hasConst, List.foldl_cons, List.foldl_nil,
          Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameIff with
        | none => exact False.elim (hIffC h1)
        | some _ =>
          cases h2 : env.constants vNameEq with
          | none => exact False.elim (hEqC h2)
          | some _ => rfl
      have hM' : EnvModel H bud' (env.addConstRaw vNamePropext ⟨0, vPropextType⟩)
          (M.update vNamePropext fun _ => H.empty) :=
        envModel_addConstRaw_fresh huses hM hfresh hbudC hbudD htyUses fun us hlen _ => by
          have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen
          subst hnil
          have heq := evalExpr_vPropextType_eq_propTrue (hhooks.1 hEqS).1 (hhooks.2.1 hIffS)
          have hfn : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
          dsimp only; rw [hfn, heq]
          exact ⟨H.isSetoid_propTrue, by
            rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]⟩
      refine ⟨VEnv.closed_addConstRaw hcl htyWf,
        envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env (VEnv.le_addConstRaw hfresh)
          htyUses),
        _, hM',
        defEqSubtermOk_addConstRaw_fresh huses hfresh (fun df us _ hok => hbudD df us hok)
          (fun c us hc => by
            have hne : c ≠ vNamePropext := fun h => by rw [h, hfresh] at hc; cases hc
            simp [ConstInterp.update, hne]) hsub, ?_⟩
      exact hasAllStdHooks_addConstRaw_nonHook hhooks
        (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_of_ne (by decide))
        (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_of_ne (by decide))
        (VName.mkStr1_ne_mkStr2 "propext" "Quot" "mk") (VName.mkStr1_ne_of_ne (by decide))
    | axQuotSound hfresh hEqC hQuotC hQuotMkC hbudC hbudD hbudSound =>
      have hEqS : (env.constants vNameEq).isSome = true := by
        cases h0 : env.constants vNameEq with
        | none => exact False.elim (hEqC h0)
        | some _ => rfl
      have hQS : (env.constants vNameQuot).isSome = true := by
        cases h0 : env.constants vNameQuot with
        | none => exact False.elim (hQuotC h0)
        | some _ => rfl
      have htyUses : vQuotSoundType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, List.foldl_cons,
          List.foldl_nil, Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameEq with
        | none => exact False.elim (hEqC h1)
        | some _ =>
          cases h2 : env.constants vNameQuot with
          | none => exact False.elim (hQuotC h2)
          | some _ =>
            cases h3 : env.constants vNameQuotMk with
            | none => exact False.elim (hQuotMkC h3)
            | some _ => rfl
      refine ⟨VEnv.closed_addConstRaw hcl vQuotSoundType_wf,
        envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env (VEnv.le_addConstRaw hfresh)
          htyUses),
        _, envModel_addQuotSound huses hM hfresh hEqC hQuotC hQuotMkC
          (hhooks.1 hEqS).1 (hhooks.2.2.2.1 hQS) hbudC hbudD hbudSound,
        defEqSubtermOk_addConstRaw_fresh huses hfresh (fun df us _ hok => hbudD df us hok)
          (fun c us hc => by
            have hne : c ≠ vNameQuotSound := fun h => by rw [h, hfresh] at hc; cases hc
            simp [ConstInterp.update, hne]) hsub, ?_⟩
      exact hasAllStdHooks_addConstRaw_nonHook hhooks
        (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "sound").symm
        (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "sound").symm
        (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "sound").symm
        (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "sound").symm
        (VName.mkStr2_ne_of_snd_ne (by decide))
        (VName.mkStr1_ne_mkStr2 "False" "Quot" "sound").symm
    | axClassicalChoice hfresh hNeC hbudC hbudD hbudChoice =>
      have hNeS : (env.constants vNameNonempty).isSome = true := by
        cases h0 : env.constants vNameNonempty with
        | none => exact False.elim (hNeC h0)
        | some _ => rfl
      have htyUses : vClassicalChoiceType.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vClassicalChoiceType, VExpr.hasConst, Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameNonempty with
        | none => exact False.elim (hNeC h1)
        | some _ => rfl
      refine ⟨VEnv.closed_addConstRaw hcl vClassicalChoiceType_wf,
        envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env (VEnv.le_addConstRaw hfresh)
          htyUses),
        _, envModel_addClassicalChoice huses hM hfresh hNeC (hhooks.2.2.1 hNeS) hbudC hbudD
          hbudChoice,
        defEqSubtermOk_addConstRaw_fresh huses hfresh (fun df us _ hok => hbudD df us hok)
          (fun c us hc => by
            have hne : c ≠ vNameClassicalChoice := fun h => by rw [h, hfresh] at hc; cases hc
            simp [ConstInterp.update, hne]) hsub, ?_⟩
      exact hasAllStdHooks_addConstRaw_nonHook hhooks
        (VName.mkStr1_ne_mkStr2 "Eq" "Classical" "choice").symm
        (VName.mkStr1_ne_mkStr2 "Iff" "Classical" "choice").symm
        (VName.mkStr1_ne_mkStr2 "Nonempty" "Classical" "choice").symm
        (VName.mkStr1_ne_mkStr2 "Quot" "Classical" "choice").symm
        (VName.mkStr2_ne_of_fst_ne (by decide))
        (VName.mkStr1_ne_mkStr2 "False" "Classical" "choice").symm
    | defn hfresh hstd htwf hvwf htyUses hvalUses hbudC hbudD hvalTy =>
      rename_i name uvars ty val
      have hcl' : ((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
          ⟨uvars, .const name (VLevel.params uvars), val, ty⟩).Closed :=
        VEnv.closed_addDefEq (VEnv.closed_addConstRaw hcl htwf)
          ⟨VLevel.params_wf _, trivial⟩ hvwf htwf
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses1 := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle htyUses)
      have huses' := envUsesOnlyDeclared_addDefEq
        (df := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) huses1
        (by simp [VExpr.hasConst, VEnv.addConstRaw]) (hasConst_le_env hle hvalUses)
        (hasConst_le_env hle htyUses)
      have hneEq : name ≠ vNameEq := fun h => by
        have h0 := hstd.1 (by simp [declDeclaredNames, h]); cases h0
      have hneIff : name ≠ vNameIff := fun h => by
        have h0 := hstd.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneNe : name ≠ vNameNonempty := fun h => by
        have h0 := hstd.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneQ : name ≠ vNameQuot := fun h => by
        have h0 := hstd.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneQMk : name ≠ vNameQuotMk := fun h => by
        have h0 := hstd.2.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneFalse : name ≠ stdFalseName := fun h => by
        have h0 := hstd.2.2.2.2.2 (by simp [declDeclaredNames, h]); cases h0
      have hM' := envModel_addDefn hcl huses hM hfresh hbudC hbudD htyUses hvalUses hvalTy
      have hsub' := defEqSubtermOk_addDefn hcl huses hM hsub hfresh htwf hvalUses hbudD
        (fun us hlen hok => hvalTy us hlen (Or.inr hok))
      refine ⟨hcl', huses', _, hM', hsub', ?_⟩
      exact hasAllStdHooks_addConstRaw_nonHook hhooks hneEq hneIff hneNe hneQ hneQMk hneFalse
    | thm hfresh hstd htwf hvwf htyUses hvalUses hbudC hbudD hvalTy =>
      rename_i name uvars ty val
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses' := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle htyUses)
      have hneEq : name ≠ vNameEq := fun h => by
        have h0 := hstd.1 (by simp [declDeclaredNames, h]); cases h0
      have hneIff : name ≠ vNameIff := fun h => by
        have h0 := hstd.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneNe : name ≠ vNameNonempty := fun h => by
        have h0 := hstd.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneQ : name ≠ vNameQuot := fun h => by
        have h0 := hstd.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneQMk : name ≠ vNameQuotMk := fun h => by
        have h0 := hstd.2.2.2.2.1 (by simp [declDeclaredNames, h]); cases h0
      have hneFalse : name ≠ stdFalseName := fun h => by
        have h0 := hstd.2.2.2.2.2 (by simp [declDeclaredNames, h]); cases h0
      refine ⟨VEnv.closed_addConstRaw hcl htwf, huses', _,
        envModel_addThmOrOpaq hcl huses hM hfresh hbudC hbudD htyUses hvalTy,
        defEqSubtermOk_addConstRaw_fresh huses hfresh (fun df us _ hok => hbudD df us hok)
          (fun c us hc => by
            have hne : c ≠ name := fun h => by rw [h, hfresh] at hc; cases hc
            simp [ConstInterp.update, hne]) hsub, ?_⟩
      exact hasAllStdHooks_addConstRaw_nonHook hhooks hneEq hneIff hneNe hneQ hneQMk hneFalse
    | quot hp hbudC hbudD hbudQ hbudL =>
      have hEqS : (env.constants vNameEq).isSome = true := by rw [hp.1]; rfl
      have hM' := envModel_addQuot huses hM hp (hhooks.1 hEqS).1 hbudC hbudD hbudQ hbudL
      have hsub' := defEqSubtermOk_addQuot huses hsub hp hbudD
      refine ⟨VEnv.closed_addQuot hcl, envUsesOnlyDeclared_addQuot hp huses, _, hM', hsub', ?_⟩
      have hqOld : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
          (interpQuot H M).val c us = M.val c us := fun c us h1 h2 h3 h4 => by
        simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]
      have hqConstOld : ∀ c,
        c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
          env.addQuot.constants c = env.constants c := fun c h1 h2 h3 h4 => by
        simp [VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4]
      refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun _ =>
        interpQuot_hasCanonicalQuot M, fun hc => ?_⟩
      · rw [hqConstOld vNameEq (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "Eq"
          "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind")]
              at hc
        obtain ⟨heq, heq0⟩ := hhooks.1 hc
        have hEqVal : ∀ us, (interpQuot H M).val vNameEq us = M.val vNameEq us := fun us =>
          hqOld vNameEq us (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "Eq" "Quot"
            "mk")
            (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind")
        exact ⟨fun u hu S a b hS ha hb => by rw [hEqVal]; exact heq u hu S a b hS ha hb,
               by rw [hEqVal]; exact heq0⟩
      · rw [hqConstOld vNameIff (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "Iff"
          "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "Iff" "Quot"
              "ind")] at hc
        intro a b ha hb
        rw [hqOld vNameIff _ (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "Iff"
          "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Iff" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "Iff" "Quot"
              "ind")]
        exact hhooks.2.1 hc a b ha hb
      · rw [hqConstOld vNameNonempty (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2
          "Nonempty" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "Nonempty"
              "Quot" "ind")] at hc
        intro u hu S hS
        rw [hqOld vNameNonempty _ (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2
          "Nonempty" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "Nonempty" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "Nonempty"
              "Quot" "ind")]
        exact hhooks.2.2.1 hc u hu S hS
      · rw [hqConstOld stdFalseName (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2
          "False" "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "False" "Quot"
              "ind")] at hc
        dsimp only [HasCanonicalFalse]
        rw [hqOld stdFalseName _ (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "False"
          "Quot" "mk")
            (VName.mkStr1_ne_mkStr2 "False" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "False" "Quot"
              "ind")]
        exact hhooks.2.2.2.2 hc
    | induct hwfb hstd =>
      rename_i decl _
      refine ⟨VInductDecl.closed_addInduct hcl hwfb.wf,
        envUsesOnlyDeclared_addInduct huses hwfb.wf,
        _, envModel_addInduct hcl huses hM hsub hwfb,
        defEqSubtermOk_addInduct huses hwfb.wf hsub, ?_⟩
      refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
      · by_cases hmem : vNameEq ∈ decl.allDeclaredNames
        · have heq := hstd.1 hmem; cases heq
          exact addInductInterp_hasCanonicalEq M
        · rw [addInduct_lookup_old hmem] at hc
          obtain ⟨heq, heq0⟩ := hhooks.1 hc
          exact ⟨fun u hu S a b hS ha hb =>
            by rw [addInductInterp_old hmem]; exact heq u hu S a b hS ha hb,
                 by rw [addInductInterp_old hmem]; exact heq0⟩
      · by_cases hmem : vNameIff ∈ decl.allDeclaredNames
        · have heq := hstd.2.1 hmem; cases heq
          exact addInductInterp_hasCanonicalIff M
        · rw [addInduct_lookup_old hmem] at hc
          intro a b ha hb; rw [addInductInterp_old hmem]; exact hhooks.2.1 hc a b ha hb
      · by_cases hmem : vNameNonempty ∈ decl.allDeclaredNames
        · have heq := hstd.2.2.1 hmem; cases heq
          exact addInductInterp_hasCanonicalNonempty M
        · rw [addInduct_lookup_old hmem] at hc
          intro u hu S hS; rw [addInductInterp_old hmem]; exact hhooks.2.2.1 hc u hu S hS
      · have hnotQ : vNameQuot ∉ decl.allDeclaredNames := fun h => by
          have h0 := hstd.2.2.2.1 h; cases h0
        have hnotQMk : vNameQuotMk ∉ decl.allDeclaredNames := fun h => by
          have h0 := hstd.2.2.2.2.1 h; cases h0
        rw [addInduct_lookup_old hnotQ] at hc
        obtain ⟨hq1, hq2⟩ := hhooks.2.2.2.1 hc
        exact ⟨fun u hu S r hS hr => by rw [addInductInterp_old hnotQ]; exact hq1 u hu S r hS hr,
               fun u hu S r a hS hr ha => by
                 rw [addInductInterp_old hnotQMk]
                 exact hq2 u hu S r a hS hr ha⟩
      · by_cases hmem : stdFalseName ∈ decl.allDeclaredNames
        · have heq := hstd.2.2.2.2.2 hmem; cases heq
          exact addInductInterp_hasCanonicalFalse M
        · rw [addInduct_lookup_old hmem] at hc
          dsimp only [HasCanonicalFalse]; rw [addInductInterp_old hmem]; exact hhooks.2.2.2.2 hc

/-- **Core Semantic Consistency Theorem (`wfStd3B_consistent`)**:
in any `SemHierarchy InBound`, no closed term can inhabit `False` in any `WFStd3B InBound bud env`
environment where `False` is declared! -/
theorem wfStd3B_consistent {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : VEnv} (hwf : WFStd3B InBound bud env)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeB InBound bud env 0 (fun _ => 0) [] t (.const stdFalseName []) := by
  rintro ⟨t, ht⟩
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists H hwf
  have hsd := ht.sound hcl hM .nil
  have hFalseS : (env.constants stdFalseName).isSome = true := by rw [hFalse]; rfl
  have hCanF : M.val stdFalseName [] = H.propFalse := hhooks.2.2.2.2 hFalseS
  have hTyEq : evalExpr H M (fun _ => 0) [] (.const stdFalseName []) = H.propFalse := by
    simp only [evalExpr, List.map_nil, hCanF]
  rw [hTyEq] at hsd
  have hmem := H.isSetoid_propFalse.sEq_mem_left hsd.2.2
  rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hmem
  exact H.not_mem_empty _ hmem


/-! ## 5. Semantic Setoid Compatibility (`TypeCompat`, `SetoidCompat`, & `SemHasType`) -/

section TypeCompatSec

variable {InBound : Nat → Prop} {H : SemHierarchy InBound}

private theorem sPi_patch_elem {S g x y : H.Val} {B : H.Val → H.Val}
    (hR : H.IsRespFam S B) (hg : H.mem g (H.car (H.sPi S B)))
    (hx : H.mem x (H.car S)) (hy : H.mem y (H.car (B x))) :
    let g' := H.rawLam (H.car S) fun z =>
      @dite _ (H.sEq S x z) (Classical.propDecidable _) (fun _ => y) (fun _ => H.rawApp g z)
    H.mem g' (H.car (H.sPi S B)) ∧ H.rawApp g' x = y := by
  intro g'
  have hgm := (H.mem_car_sPi hR).mp hg
  have happ : H.rawApp g' x = y := by
    rw [H.rawApp_rawLam hx, dite_eq_left (hR.1.sEq_refl hx)]
  refine ⟨(H.mem_car_sPi hR).mpr ⟨?_, ?_⟩, happ⟩
  · apply H.rawLam_mem_rawPi
    intro z hz
    by_cases hxz : H.sEq S x z
    · rw [dite_eq_left hxz, ← hR.2.2 x z hxz]; exact hy
    · rw [dite_eq_right hxz]; exact (H.mem_rawPi.mp hgm.1).2 z hz
  · intro z1 z2 hz12
    have hz1 := hR.1.sEq_mem_left hz12
    have hz2 := hR.1.sEq_mem_right hz12
    rw [H.rawApp_rawLam hz1, H.rawApp_rawLam hz2]
    by_cases hx1 : H.sEq S x z1
    · have hx2 : H.sEq S x z2 := hR.1.sEq_trans hx1 hz12
      rw [dite_eq_left hx1, dite_eq_left hx2, ← hR.2.2 x z1 hx1]
      exact (hR.2.1 x hx).sEq_refl hy
    · have hx2 : ¬ H.sEq S x z2 := fun h => hx1 (hR.1.sEq_trans h (hR.1.sEq_symm hz12))
      rw [dite_eq_right hx1, dite_eq_right hx2]
      exact hgm.2 z1 z2 hz12

private theorem rawApp_eq_empty_of_not_mem_dom {g A x : H.Val} {B : H.Val → H.Val}
    (hg : H.mem g (H.rawPi A B)) (hnx : ¬ H.mem x A) : H.rawApp g x = H.empty := by
  apply H.ext; intro z
  rw [H.mem_rawApp]
  refine ⟨fun h => ?_, fun h => False.elim (H.not_mem_empty z h)⟩
  obtain ⟨x', hx', _, _, hp⟩ := (H.mem_rawPi.mp hg).1 _ h
  obtain ⟨rfl, _⟩ := H.pair_inj hp
  exact False.elim (hnx hx')

/-- General `sPi` codomain injectivity across potentially distinct domains `S1, S2`:
if `sPi S1 B1 = sPi S2 B2` is inhabited, then `B1 x = B2 x` for every `x ∈ car S1 ∩ car S2`! -/
theorem sPi_inj_codomain_diff_dom {S1 S2 g0 : H.Val} {B1 B2 : H.Val → H.Val}
    (h1 : H.IsSetoid (H.sPi S1 B1)) (h2 : H.IsSetoid (H.sPi S2 B2))
    (heq : H.sPi S1 B1 = H.sPi S2 B2)
    (hg0 : H.mem g0 (H.car (H.sPi S1 B1)))
    {x : H.Val} (hx1 : H.mem x (H.car S1)) (hx2 : H.mem x (H.car S2)) :
    B1 x = B2 x := by
  have hR1 : H.IsRespFam S1 B1 := H.isSetoid_sPi_iff.mp h1
  have hR2 : H.IsRespFam S2 B2 := H.isSetoid_sPi_iff.mp h2
  have hg02 : H.mem g0 (H.car (H.sPi S2 B2)) := heq ▸ hg0
  have hcarEq : H.car (B1 x) = H.car (B2 x) := by
    apply H.ext; intro y
    constructor
    · intro hy
      obtain ⟨hg', happ⟩ := sPi_patch_elem hR1 hg0 hx1 hy
      rw [heq] at hg'
      have h2m := (H.mem_rawPi.mp ((H.mem_car_sPi hR2).mp hg').1).2 x hx2
      rwa [happ] at h2m
    · intro hy
      obtain ⟨hg', happ⟩ := sPi_patch_elem hR2 hg02 hx2 hy
      rw [← heq] at hg'
      have h1m := (H.mem_rawPi.mp ((H.mem_car_sPi hR1).mp hg').1).2 x hx1
      rwa [happ] at h1m
  apply (hR1.2.1 x hx1).ext (hR2.2.1 x hx2) hcarEq
  intro y1 y2
  have hdir : ∀ {Sa Sb : H.Val} {Ba Bb : H.Val → H.Val} (hRa : H.IsRespFam Sa Ba)
      (hRb : H.IsRespFam Sb Bb) (hab : H.sPi Sa Ba = H.sPi Sb Bb)
      (hga : H.mem g0 (H.car (H.sPi Sa Ba))) (hxa : H.mem x (H.car Sa))
      (hxb : H.mem x (H.car Sb)),
      H.sEq (Ba x) y1 y2 → H.sEq (Bb x) y1 y2 := by
    intro Sa Sb Ba Bb hRa hRb hab hga hxa hxb hy12
    have hy1 := (hRa.2.1 x hxa).sEq_mem_left hy12
    have hy2 := (hRa.2.1 x hxa).sEq_mem_right hy12
    obtain ⟨hg1, ha1⟩ := sPi_patch_elem hRa hga hxa hy1
    obtain ⟨hg2, ha2⟩ := sPi_patch_elem hRa hga hxa hy2
    have hgm := (H.mem_car_sPi hRa).mp hga
    have hgsEq : H.sEq (H.sPi Sa Ba)
        (H.rawLam (H.car Sa) fun z => @dite _ (H.sEq Sa x z) (Classical.propDecidable _)
          (fun _ => y1) (fun _ => H.rawApp g0 z))
        (H.rawLam (H.car Sa) fun z => @dite _ (H.sEq Sa x z) (Classical.propDecidable _)
          (fun _ => y2) (fun _ => H.rawApp g0 z)) := by
      rw [H.sEq_sPi hRa]
      refine ⟨hg1, hg2, fun z hz => ?_⟩
      rw [H.rawApp_rawLam hz, H.rawApp_rawLam hz]
      by_cases hxz : H.sEq Sa x z
      · rw [dite_eq_left hxz, dite_eq_left hxz, ← hRa.2.2 x z hxz]; exact hy12
      · rw [dite_eq_right hxz, dite_eq_right hxz]
        exact (hRa.2.1 z hz).sEq_refl ((H.mem_rawPi.mp hgm.1).2 z hz)
    rw [hab, H.sEq_sPi hRb] at hgsEq
    have hbx := hgsEq.2.2 x hxb
    rwa [ha1, ha2] at hbx
  exact ⟨hdir hR1 hR2 heq hg0 hx1 hx2, hdir hR2 hR1 heq.symm hg02 hx2 hx1⟩

/-- If `sPi S1 B1 = sPi S2 B2` is inhabited and `x ∈ car S1 \ car S2`, then `B1 x = propTrue`! -/
theorem sPi_codomain_eq_propTrue_of_not_mem {S1 S2 g0 : H.Val} {B1 B2 : H.Val → H.Val}
    (h1 : H.IsSetoid (H.sPi S1 B1)) (h2 : H.IsSetoid (H.sPi S2 B2))
    (heq : H.sPi S1 B1 = H.sPi S2 B2)
    (hg0 : H.mem g0 (H.car (H.sPi S1 B1)))
    {x : H.Val} (hx1 : H.mem x (H.car S1)) (hnx2 : ¬ H.mem x (H.car S2)) :
    B1 x = H.propTrue := by
  have hR1 : H.IsRespFam S1 B1 := H.isSetoid_sPi_iff.mp h1
  have hR2 : H.IsRespFam S2 B2 := H.isSetoid_sPi_iff.mp h2
  have hg02 := (H.mem_car_sPi hR2).mp (heq ▸ hg0)
  have h0e : H.rawApp g0 x = H.empty := rawApp_eq_empty_of_not_mem_dom hg02.1 hnx2
  have heMem : H.mem H.empty (H.car (B1 x)) := by
    rw [← h0e]; exact (H.mem_rawPi.mp ((H.mem_car_sPi hR1).mp hg0).1).2 x hx1
  have hcar : H.car (B1 x) = H.singleton H.empty := by
    apply H.ext; intro y
    rw [H.mem_singleton]
    refine ⟨fun hy => ?_, fun hy => hy ▸ heMem⟩
    obtain ⟨hg', happ⟩ := sPi_patch_elem hR1 hg0 hx1 hy
    have hg'2 := (H.mem_car_sPi hR2).mp (heq ▸ hg')
    rw [← happ]
    exact rawApp_eq_empty_of_not_mem_dom hg'2.1 hnx2
  apply (hR1.2.1 x hx1).ext H.isSetoid_propTrue
  · simpa [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid] using hcar
  · intro y1 y2
    rw [SemHierarchy.propTrue, H.sEq_sDisc, H.mem_singleton]
    constructor
    · intro h12
      have m1 := (hR1.2.1 x hx1).sEq_mem_left h12
      have m2 := (hR1.2.1 x hx1).sEq_mem_right h12
      rw [hcar, H.mem_singleton] at m1 m2
      exact ⟨m1, m1.trans m2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact (hR1.2.1 x hx1).sEq_refl heMem

/-- If an inhabited `sPi S B` is discrete, then every fiber `B x` (`x ∈ car S`) is discrete! -/
theorem isDiscrete_sPi_codomain {S g0 : H.Val} {B : H.Val → H.Val}
    (hR : H.IsRespFam S B) (hg0 : H.mem g0 (H.car (H.sPi S B)))
    (hD : H.IsDiscrete (H.sPi S B)) {x : H.Val} (hx : H.mem x (H.car S)) :
    H.IsDiscrete (B x) := by
  intro y1 y2 hy12
  have hy1 := (hR.2.1 x hx).sEq_mem_left hy12
  have hy2 := (hR.2.1 x hx).sEq_mem_right hy12
  obtain ⟨hg1, ha1⟩ := sPi_patch_elem hR hg0 hx hy1
  obtain ⟨hg2, ha2⟩ := sPi_patch_elem hR hg0 hx hy2
  have hgm := (H.mem_car_sPi hR).mp hg0
  have hgsEq : H.sEq (H.sPi S B)
      (H.rawLam (H.car S) fun z => @dite _ (H.sEq S x z) (Classical.propDecidable _)
        (fun _ => y1) (fun _ => H.rawApp g0 z))
      (H.rawLam (H.car S) fun z => @dite _ (H.sEq S x z) (Classical.propDecidable _)
        (fun _ => y2) (fun _ => H.rawApp g0 z)) := by
    rw [H.sEq_sPi hR]
    refine ⟨hg1, hg2, fun z hz => ?_⟩
    rw [H.rawApp_rawLam hz, H.rawApp_rawLam hz]
    by_cases hxz : H.sEq S x z
    · rw [dite_eq_left hxz, dite_eq_left hxz, ← hR.2.2 x z hxz]; exact hy12
    · rw [dite_eq_right hxz, dite_eq_right hxz]
      exact (hR.2.1 z hz).sEq_refl ((H.mem_rawPi.mp hgm.1).2 z hz)
  have hge := hD _ _ hgsEq
  rw [← ha1, ← ha2, hge]

/-- `sPi` never equals a semantic universe `USetoid k` (`propFalse ∉ rawPi`). -/
theorem sPi_ne_USetoid {S : H.Val} {B : H.Val → H.Val} {k : Nat} {hk : InBound k}
    (hR : H.IsRespFam S B) : H.sPi S B ≠ H.USetoid k hk := by
  intro heq
  have hpfU : H.mem H.propFalse (H.car (H.USetoid k hk)) :=
    H.mem_USetoid_of_le (Nat.zero_le k) (hk1 := H.inBound_zero) (hk2 := hk)
      (H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl)))
  rw [← heq, H.mem_car_sPi hR] at hpfU
  have hsMem : H.mem (H.singleton H.empty) H.propFalse := by
    simp [SemHierarchy.propFalse, SemHierarchy.sDisc, SemHierarchy.mkSetoid, SemHierarchy.pair,
      H.mem_insert]
  obtain ⟨x, _, z, _, hpair⟩ := (H.mem_rawPi.mp hpfU.1).1 _ hsMem
  have h1 : H.mem (H.singleton x) (H.singleton H.empty) := by
    rw [hpair]; exact H.mem_insert.mpr (Or.inl rfl)
  have h2 : H.singleton x = H.empty := H.mem_singleton.mp h1
  have h3 : H.mem x H.empty := by rw [← h2]; exact H.mem_singleton.mpr rfl
  exact H.not_mem_empty x h3

/-- `H.USetoid k` is never `H.propTrue` (since `propFalse ≠ propTrue` both inhabit `USetoid k`). -/
theorem uSetoid_ne_propTrue {k : Nat} {hk : InBound k} : H.USetoid k hk ≠ H.propTrue := by
  intro heq
  have hf : H.mem H.propFalse (H.car (H.USetoid k hk)) :=
    H.mem_USetoid_of_le (Nat.zero_le k) (hk1 := H.inBound_zero) (hk2 := hk)
      (H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl)))
  have ht : H.mem H.propTrue (H.car (H.USetoid k hk)) :=
    H.mem_USetoid_of_le (Nat.zero_le k) (hk1 := H.inBound_zero) (hk2 := hk)
      (H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inr rfl)))
  rw [heq, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at hf ht
  exact H.propFalse_ne_propTrue (hf.trans ht.symm)

private theorem sPi_codomain_eq_propTrue_of_eq_propTrue {S g0 : H.Val} {B : H.Val → H.Val}
    (hR : H.IsRespFam S B) (hg0 : H.mem g0 (H.car (H.sPi S B)))
    (heq : H.sPi S B = H.propTrue) {x : H.Val} (hx : H.mem x (H.car S)) :
    B x = H.propTrue := by
  have hS0 : H.IsRespFam H.propFalse (fun _ => H.propTrue) :=
    ⟨H.isSetoid_propFalse, fun _ h => False.elim (H.not_mem_empty _
      (by simpa [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] using h)),
     fun _ _ h => False.elim (H.not_mem_empty _
      (by simpa [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] using
        H.isSetoid_propFalse.sEq_mem_left h))⟩
  have hPT : H.sPi H.propFalse (fun _ => H.propTrue) = H.propTrue :=
    sPi_eq_propTrue_of_all H.isSetoid_propFalse fun _ h =>
      False.elim (H.not_mem_empty _
        (by simpa [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] using h))
  exact sPi_codomain_eq_propTrue_of_not_mem (H.isSetoid_sPi_of_resp hR)
    (H.isSetoid_sPi_of_resp hS0) (heq.trans hPT.symm) hg0 hx
    (fun hm => H.not_mem_empty _
      (by simpa [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] using hm))

/-- Symmetric setoid-equivalence compatibility on shared elements. -/
@[expose] def SetoidCompat {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (S1 S2 : H.Val) : Prop :=
  (∀ x y, H.sEq S1 x y → H.mem x (H.car S2) → H.sEq S2 x y) ∧
  (∀ x y, H.sEq S2 x y → H.mem x (H.car S1) → H.sEq S1 x y)

/-- Structural semantic type compatibility (`TypeCompat H S1 S2`):
closed under reflexivity, universe sorts (`USetoid k1 ~ USetoid k2`), and inhabited 2-domain
dependent products `sPi` whose fibers agree on the overlap and equal `propTrue` outside the
overlap! Never confuses a `USetoid` with an `sPi` or `propTrue`. -/
inductive TypeCompat {InBound : Nat → Prop} (H : SemHierarchy InBound) : H.Val → H.Val → Prop where
  | refl {S : H.Val} : TypeCompat H S S
  | sort {k1 k2 : Nat} {h1 : InBound k1} {h2 : InBound k2} :
      TypeCompat H (H.USetoid k1 h1) (H.USetoid k2 h2)
  | sPi {S1 S2 : H.Val} {B1 B2 : H.Val → H.Val} :
      H.IsRespFam S1 B1 →
      H.IsRespFam S2 B2 →
      (∃ g, H.mem g (H.car (H.sPi S1 B1))) →
      (∃ g, H.mem g (H.car (H.sPi S2 B2))) →
      (∀ x, H.mem x (H.car S1) → ¬ H.mem x (H.car S2) → B1 x = H.propTrue) →
      (∀ x, H.mem x (H.car S2) → ¬ H.mem x (H.car S1) → B2 x = H.propTrue) →
      (∀ x, H.mem x (H.car S1) → H.mem x (H.car S2) → TypeCompat H (B1 x) (B2 x)) →
      TypeCompat H (H.sPi S1 B1) (H.sPi S2 B2)

theorem TypeCompat.symm {S1 S2 : H.Val} (h : TypeCompat H S1 S2) : TypeCompat H S2 S1 := by
  induction h with
  | refl => exact .refl
  | sort => exact .sort
  | sPi hR1 hR2 hg1 hg2 h1 h2 _ ih =>
    exact .sPi hR2 hR1 hg2 hg1 h2 h1 fun x hx2 hx1 => ih x hx1 hx2

theorem TypeCompat.eq_propTrue_left {S1 S2 : H.Val} (h : TypeCompat H S1 S2)
    (h2 : S2 = H.propTrue) : S1 = H.propTrue := by
  induction h with
  | refl => exact h2
  | sort => exact False.elim (uSetoid_ne_propTrue h2)
  | @sPi Sa Sb Ba Bb hR1 hR2 _ hg2 h1 _ _ ih =>
    obtain ⟨g2, hg2m⟩ := hg2
    apply sPi_eq_propTrue_of_all hR1.1
    intro x hx1
    by_cases hx2 : H.mem x (H.car Sb)
    · exact ih x hx1 hx2 (sPi_codomain_eq_propTrue_of_eq_propTrue hR2 hg2m h2 hx2)
    · exact h1 x hx1 hx2

theorem TypeCompat.eq_propTrue_right {S1 S2 : H.Val} (h : TypeCompat H S1 S2)
    (h1 : S1 = H.propTrue) : S2 = H.propTrue :=
  h.symm.eq_propTrue_left h1

theorem TypeCompat.toSetoidCompat {S1 S2 : H.Val} (h : TypeCompat H S1 S2) :
    SetoidCompat H S1 S2 := by
  have hOneDir : ∀ {Sa Sb : H.Val} {Ba Bb : H.Val → H.Val},
      H.IsRespFam Sa Ba → H.IsRespFam Sb Bb →
      (∀ x, H.mem x (H.car Sa) → ¬ H.mem x (H.car Sb) → H.IsDiscrete (Ba x)) →
      (∀ x, H.mem x (H.car Sa) → H.mem x (H.car Sb) → SetoidCompat H (Ba x) (Bb x)) →
      ∀ g1 g2, H.sEq (H.sPi Sa Ba) g1 g2 → H.mem g1 (H.car (H.sPi Sb Bb)) →
        H.sEq (H.sPi Sb Bb) g1 g2 := by
    intro Sa Sb Ba Bb hRa hRb haOnly hab g1 g2 h12 hg1b
    obtain ⟨hg1a, hg2a, hpt12⟩ := (H.sEq_sPi hRa).mp h12
    have hg1bM := (H.mem_car_sPi hRb).mp hg1b
    have hg1aM := (H.mem_car_sPi hRa).mp hg1a
    have hg2aM := (H.mem_car_sPi hRa).mp hg2a
    have hptB : ∀ x, H.mem x (H.car Sb) → H.sEq (Bb x) (H.rawApp g1 x) (H.rawApp g2 x) := by
      intro x hxb
      by_cases hxa : H.mem x (H.car Sa)
      · exact (hab x hxa hxb).1 _ _ (hpt12 x hxa) ((H.mem_rawPi.mp hg1bM.1).2 x hxb)
      · rw [rawApp_eq_empty_of_not_mem_dom hg1aM.1 hxa,
          rawApp_eq_empty_of_not_mem_dom hg2aM.1 hxa]
        have heM : H.mem H.empty (H.car (Bb x)) := by
          rw [← rawApp_eq_empty_of_not_mem_dom hg1aM.1 hxa]
          exact (H.mem_rawPi.mp hg1bM.1).2 x hxb
        exact (hRb.2.1 x hxb).sEq_refl heM
    have hg2b : H.mem g2 (H.car (H.sPi Sb Bb)) := by
      rw [H.mem_car_sPi hRb]
      refine ⟨H.mem_rawPi.mpr ⟨fun p hp => ?_, fun x hxb =>
        (hRb.2.1 x hxb).sEq_mem_right (hptB x hxb)⟩, fun x y hxy => ?_⟩
      · obtain ⟨x, hxa, z, _, rfl⟩ := (H.mem_rawPi.mp hg2aM.1).1 p hp
        have hzApp : H.mem z (H.rawApp g2 x) := H.mem_rawApp.mpr hp
        have hxb : H.mem x (H.car Sb) := by
          by_cases h : H.mem x (H.car Sb)
          · exact h
          · have h1e := rawApp_eq_empty_of_not_mem_dom hg1bM.1 h
            have h2e : H.rawApp g1 x = H.rawApp g2 x := haOnly x hxa h _ _ (hpt12 x hxa)
            rw [← h2e, h1e] at hzApp
            exact False.elim (H.not_mem_empty z hzApp)
        exact ⟨x, hxb, z, H.mem_sUnion.mpr ⟨H.rawApp g2 x,
          (hRb.2.1 x hxb).sEq_mem_right (hptB x hxb), hzApp⟩, rfl⟩
      · have hxb := hRb.1.sEq_mem_left hxy
        have hyb := hRb.1.sEq_mem_right hxy
        have hS := hRb.2.1 x hxb
        have hs1 := hS.sEq_symm (hptB x hxb)
        have hs2 := hg1bM.2 x y hxy
        have hs3 : H.sEq (Bb x) (H.rawApp g1 y) (H.rawApp g2 y) := by
          rw [hRb.2.2 x y hxy]; exact hptB y hyb
        exact hS.sEq_trans hs1 (hS.sEq_trans hs2 hs3)
    exact (H.sEq_sPi hRb).mpr ⟨hg1b, hg2b, hptB⟩
  induction h with
  | refl => exact ⟨fun _ _ h _ => h, fun _ _ h _ => h⟩
  | sort =>
    exact ⟨fun x y h1 hx2 => (H.sEq_USetoid.mp h1).2 ▸ H.sEq_USetoid.mpr ⟨hx2, rfl⟩,
           fun x y h2 hx1 => (H.sEq_USetoid.mp h2).2 ▸ H.sEq_USetoid.mpr ⟨hx1, rfl⟩⟩
  | sPi hR1 hR2 _ _ h1 h2 _ ih =>
    exact ⟨hOneDir hR1 hR2 (fun x hxa hxb => h1 x hxa hxb ▸ H.isDiscrete_propTrue) ih,
           hOneDir hR2 hR1 (fun x hxb hxa => h2 x hxb hxa ▸ H.isDiscrete_propTrue)
             fun x hx2 hx1 => ⟨(ih x hx1 hx2).2, (ih x hx1 hx2).1⟩⟩

/-- Codomain projection of `TypeCompat` across inhabited `sPi` types with shared argument `x`. -/
theorem TypeCompat.sPi_codomain {S1 S2 g1 g2 : H.Val} {B1 B2 : H.Val → H.Val}
    (hR1 : H.IsRespFam S1 B1) (hR2 : H.IsRespFam S2 B2)
    (hc : TypeCompat H (H.sPi S1 B1) (H.sPi S2 B2))
    (hg1 : H.mem g1 (H.car (H.sPi S1 B1))) (hg2 : H.mem g2 (H.car (H.sPi S2 B2)))
    {x : H.Val} (hx1 : H.mem x (H.car S1)) (hx2 : H.mem x (H.car S2)) :
    TypeCompat H (B1 x) (B2 x) := by
  have hS1 := H.isSetoid_sPi_of_resp hR1
  have hS2 := H.isSetoid_sPi_of_resp hR2
  generalize hE1 : H.sPi S1 B1 = T1 at hc
  generalize hE2 : H.sPi S2 B2 = T2 at hc
  cases hc with
  | refl =>
    rw [sPi_inj_codomain_diff_dom hS1 hS2 (hE1.trans hE2.symm) hg1 hx1 hx2]; exact .refl
  | sort => exact False.elim (sPi_ne_USetoid hR1 hE1)
  | @sPi Sa Sb Fa Fb hRa hRb _ _ haOnly hbOnly hab =>
    have hSa := H.isSetoid_sPi_of_resp hRa
    have hSb := H.isSetoid_sPi_of_resp hRb
    by_cases hxa : H.mem x (H.car Sa)
    · by_cases hxb : H.mem x (H.car Sb)
      · rw [sPi_inj_codomain_diff_dom hS1 hSa hE1 hg1 hx1 hxa,
            sPi_inj_codomain_diff_dom hS2 hSb hE2 hg2 hx2 hxb]
        exact hab x hxa hxb
      · rw [sPi_inj_codomain_diff_dom hS1 hSa hE1 hg1 hx1 hxa,
            sPi_codomain_eq_propTrue_of_not_mem hS2 hSb hE2 hg2 hx2 hxb,
            haOnly x hxa hxb]
        exact .refl
    · rw [sPi_codomain_eq_propTrue_of_not_mem hS1 hSa hE1 hg1 hx1 hxa]
      by_cases hxb : H.mem x (H.car Sb)
      · rw [sPi_inj_codomain_diff_dom hS2 hSb hE2 hg2 hx2 hxb, hbOnly x hxb hxa]; exact .refl
      · rw [sPi_codomain_eq_propTrue_of_not_mem hS2 hSb hE2 hg2 hx2 hxb]; exact .refl

/-- If `TypeCompat (sPi S1 B1) (sPi S2 B2)` holds and `x ∈ car S1 \ car S2`, then
`B1 x = H.propTrue`! -/
theorem TypeCompat.sPi_codomain_propTrue_of_not_mem {S1 S2 g1 g2 : H.Val} {B1 B2 : H.Val → H.Val}
    (hR1 : H.IsRespFam S1 B1) (hR2 : H.IsRespFam S2 B2)
    (hc : TypeCompat H (H.sPi S1 B1) (H.sPi S2 B2))
    (hg1 : H.mem g1 (H.car (H.sPi S1 B1))) (hg2 : H.mem g2 (H.car (H.sPi S2 B2)))
    {x : H.Val} (hx1 : H.mem x (H.car S1)) (hnx2 : ¬ H.mem x (H.car S2)) :
    B1 x = H.propTrue := by
  have hS1 := H.isSetoid_sPi_of_resp hR1
  have hS2 := H.isSetoid_sPi_of_resp hR2
  generalize hE1 : H.sPi S1 B1 = T1 at hc
  generalize hE2 : H.sPi S2 B2 = T2 at hc
  cases hc with
  | refl => exact sPi_codomain_eq_propTrue_of_not_mem hS1 hS2 (hE1.trans hE2.symm) hg1 hx1 hnx2
  | sort => exact False.elim (sPi_ne_USetoid hR1 hE1)
  | @sPi Sa Sb Fa Fb hRa hRb _ _ haOnly _ hab =>
    have hSa := H.isSetoid_sPi_of_resp hRa
    have hSb := H.isSetoid_sPi_of_resp hRb
    by_cases hxa : H.mem x (H.car Sa)
    · rw [sPi_inj_codomain_diff_dom hS1 hSa hE1 hg1 hx1 hxa]
      by_cases hxb : H.mem x (H.car Sb)
      · exact (hab x hxa hxb).eq_propTrue_left
          (sPi_codomain_eq_propTrue_of_not_mem hSb hS2 hE2.symm (hE2 ▸ hg2) hxb hnx2)
      · exact haOnly x hxa hxb
    · exact sPi_codomain_eq_propTrue_of_not_mem hS1 hSa hE1 hg1 hx1 hxa

/-- Unconditional transitivity of `TypeCompat` on arbitrary `SemHierarchy` setoids! -/
theorem TypeCompat.trans {S1 S2 S3 : H.Val}
    (h12 : TypeCompat H S1 S2) (h23 : TypeCompat H S2 S3) : TypeCompat H S1 S3 := by
  induction h12 generalizing S3 with
  | refl => exact h23
  | @sort k1 k2 h1 h2 =>
    generalize hE : H.USetoid k2 h2 = M at h23
    cases h23 with
    | refl => rw [← hE]; exact .sort
    | sort => exact .sort
    | sPi hRc _ _ _ _ _ _ => exact False.elim (sPi_ne_USetoid hRc hE.symm)
  | @sPi Sa Sb Ba Bb hRa hRb hga hgb haOnly hbOnly hab ih =>
    generalize hE : H.sPi Sb Bb = M at h23
    cases h23 with
    | refl => rw [← hE]; exact .sPi hRa hRb hga hgb haOnly hbOnly hab
    | sort => exact False.elim (sPi_ne_USetoid hRb hE)
    | @sPi Sc Sd Fc Fd hRc hRd hgc hgd hcOnly hdOnly hcd =>
      have hSb := H.isSetoid_sPi_of_resp hRb
      have hSc := H.isSetoid_sPi_of_resp hRc
      obtain ⟨gb, hgbM⟩ := hgb
      obtain ⟨gc, hgcM⟩ := hgc
      refine .sPi hRa hRd hga hgd ?_ ?_ ?_
      · intro x hxa hnxd
        by_cases hxb : H.mem x (H.car Sb)
        · by_cases hxc : H.mem x (H.car Sc)
          · have hEq := sPi_inj_codomain_diff_dom hSb hSc hE hgbM hxb hxc
            exact (hab x hxa hxb).eq_propTrue_left (hEq.trans (hcOnly x hxc hnxd))
          · exact (hab x hxa hxb).eq_propTrue_left
              (sPi_codomain_eq_propTrue_of_not_mem hSb hSc hE hgbM hxb hxc)
        · exact haOnly x hxa hxb
      · intro x hxd hnxa
        by_cases hxc : H.mem x (H.car Sc)
        · by_cases hxb : H.mem x (H.car Sb)
          · have hEq := sPi_inj_codomain_diff_dom hSc hSb hE.symm hgcM hxc hxb
            exact (hcd x hxc hxd).eq_propTrue_right (hEq.trans (hbOnly x hxb hnxa))
          · exact (hcd x hxc hxd).eq_propTrue_right
              (sPi_codomain_eq_propTrue_of_not_mem hSc hSb hE.symm hgcM hxc hxb)
        · exact hdOnly x hxd hxc
      · intro x hxa hxd
        by_cases hxb : H.mem x (H.car Sb)
        · by_cases hxc : H.mem x (H.car Sc)
          · have hEq := sPi_inj_codomain_diff_dom hSb hSc hE hgbM hxb hxc
            exact ih x hxa hxb (hEq ▸ hcd x hxc hxd)
          · have h1 := (hab x hxa hxb).eq_propTrue_left
              (sPi_codomain_eq_propTrue_of_not_mem hSb hSc hE hgbM hxb hxc)
            rw [h1, hdOnly x hxd hxc]; exact .refl
        · by_cases hxc : H.mem x (H.car Sc)
          · have h2 := (hcd x hxc hxd).eq_propTrue_right
              (sPi_codomain_eq_propTrue_of_not_mem hSc hSb hE.symm hgcM hxc hxb)
            rw [haOnly x hxa hxb, h2]; exact .refl
          · rw [haOnly x hxa hxb, hdOnly x hxd hxc]; exact .refl

/-- Head-spine semantic typing invariant `SemHasType` ensuring uniqueness of semantic types up to
`TypeCompat` (`0` recursion into `.app` arguments!). -/
@[expose] noncomputable def SemHasType {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (env : VEnv) (M : ConstInterp H) (v : Nat → Nat) :
    List H.Val → List H.Val → VExpr → H.Val → Prop
  | _, ρT, .bvar i, T =>
      ∀ hi : i < ρT.length, TypeCompat H T ρT[i]
  | _, _, .sort _, T =>
      ∃ k hk, TypeCompat H T (H.USetoid k hk)
  | _, _, .const c ls, T =>
      match env.constants c with
      | some ci => TypeCompat H T (evalExpr H M v [] (ci.type.instL ls))
      | none => True
  | ρ, ρT, .app f a, T =>
      ∃ A B, H.IsRespFam A B ∧
        TypeCompat H T (B (evalExpr H M v ρ a)) ∧
        H.mem (evalExpr H M v ρ f) (H.car (H.sPi A B)) ∧
        H.mem (evalExpr H M v ρ a) (H.car A) ∧
        SemHasType H env M v ρ ρT f (H.sPi A B)
  | ρ, ρT, .lam A b, T =>
      ∃ B, H.IsRespFam (evalExpr H M v ρ A) B ∧
        TypeCompat H T (H.sPi (evalExpr H M v ρ A) B) ∧
        H.mem (evalExpr H M v ρ (.lam A b)) (H.car (H.sPi (evalExpr H M v ρ A) B)) ∧
        ∀ x, H.mem x (H.car (evalExpr H M v ρ A)) →
          SemHasType H env M v (x :: ρ) (evalExpr H M v ρ A :: ρT) b (B x)
  | _, _, .forallE _ _, T =>
      ∃ k hk, TypeCompat H T (H.USetoid k hk)

theorem SemHasType.compat {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {e : VExpr} {ρ ρT : List H.Val} {T1 T2 : H.Val},
      SemHasType H env M v ρ ρT e T1 → TypeCompat H T1 T2 → SemHasType H env M v ρ ρT e T2
  | .bvar _, _, _, _, _, h, hc => fun hi => hc.symm.trans (h hi)
  | .sort _, _, _, _, _, ⟨k, hk, h⟩, hc => ⟨k, hk, hc.symm.trans h⟩
  | .const c _, _, _, _, _, h, hc => by
    simp only [SemHasType] at h ⊢
    cases h0 : env.constants c with
    | none => trivial
    | some ci => rw [h0] at h; exact hc.symm.trans h
  | .app _ _, _, _, _, _, ⟨A, B, hR, hT, hf, ha, hsf⟩, hc =>
    ⟨A, B, hR, hc.symm.trans hT, hf, ha, hsf⟩
  | .lam _ _, _, _, _, _, ⟨B, hR, hT, hm, hsb⟩, hc =>
    ⟨B, hR, hc.symm.trans hT, hm, hsb⟩
  | .forallE _ _, _, _, _, _, ⟨k, hk, h⟩, hc => ⟨k, hk, hc.symm.trans h⟩

/-- Uniqueness of semantic types up to `TypeCompat` for any closed, declared-const `VExpr`. -/
theorem SemHasType.unique {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {e : VExpr} {ρ ρT : List H.Val} {T1 T2 : H.Val},
      e.ClosedN ρT.length →
      e.hasConst (fun n => (env.constants n).isNone) = false →
      SemHasType H env M v ρ ρT e T1 →
      SemHasType H env M v ρ ρT e T2 →
      TypeCompat H T1 T2
  | .bvar i, _, _, _, _, hcl, _, h1, h2 => (h1 hcl).trans (h2 hcl).symm
  | .sort _, _, _, _, _, _, _, ⟨k1, hk1, h1⟩, ⟨k2, hk2, h2⟩ =>
    h1.trans ((TypeCompat.sort (h1 := hk1) (h2 := hk2)).trans h2.symm)
  | .const c _, _, _, _, _, _, hno, h1, h2 => by
    simp only [VExpr.hasConst] at hno
    simp only [SemHasType] at h1 h2
    cases hc : env.constants c with
    | none => simp [hc] at hno
    | some ci => rw [hc] at h1 h2; exact h1.trans h2.symm
  | .app f a, _, _, _, _, hcl, hno,
      ⟨A1, B1, hR1, hT1, hf1, ha1, hsf1⟩, ⟨A2, B2, hR2, hT2, hf2, ha2, hsf2⟩ => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    have hPiC := SemHasType.unique hcl.1 hno.1 hsf1 hsf2
    have hBC := hPiC.sPi_codomain hR1 hR2 hf1 hf2 ha1 ha2
    exact hT1.trans (hBC.trans hT2.symm)
  | .lam A b, _, _, _, _, hcl, hno,
      ⟨B1, hR1, hT1, hm1, hsb1⟩, ⟨B2, hR2, hT2, hm2, hsb2⟩ => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    have hPiC : TypeCompat H (H.sPi (evalExpr H M v _ A) B1) (H.sPi (evalExpr H M v _ A) B2) :=
      .sPi hR1 hR2 ⟨_, hm1⟩ ⟨_, hm2⟩
        (fun _ hx hnx => False.elim (hnx hx))
        (fun _ hx hnx => False.elim (hnx hx))
        (fun x hx _ => SemHasType.unique hcl.2 hno.2 (hsb1 x hx) (hsb2 x hx))
    exact hT1.trans (hPiC.trans hT2.symm)
  | .forallE _ _, _, _, _, _, _, _, ⟨k1, hk1, h1⟩, ⟨k2, hk2, h2⟩ =>
    h1.trans ((TypeCompat.sort (h1 := hk1) (h2 := hk2)).trans h2.symm)

theorem semHasType_liftN {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {e : VExpr} {ρa ρm ρb ρTa ρTm ρTb : List H.Val} {T : H.Val},
      ρa.length = ρTa.length → ρm.length = ρTm.length →
      SemHasType H env M v (ρa ++ ρb) (ρTa ++ ρTb) e T →
      SemHasType H env M v (ρa ++ ρm ++ ρb) (ρTa ++ ρTm ++ ρTb) (e.liftN ρm.length ρa.length) T
  | .bvar i, ρa, ρm, ρb, ρTa, ρTm, ρTb, T, hTa, hTm, h => by
    simp only [VExpr.liftN]
    split
    · rename_i hige
      intro hi'
      have h1 : i < (ρTa ++ ρTb).length := by simp at hi' ⊢; omega
      have hget1 : (ρTa ++ ρTb)[i] = ρTb[i - ρTa.length]'(by simp at h1; omega) :=
        List.getElem_append_right (by omega)
      have hget2 :
          (ρTa ++ ρTm ++ ρTb)[i + ρm.length] = ρTb[i - ρTa.length]'(by simp at h1; omega) := by
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp [hTm]; omega
      rw [hget2, ← hget1]; exact h h1
    · rename_i hilt
      intro hi'
      have h1 : i < (ρTa ++ ρTb).length := by simp; omega
      have hget1 : (ρTa ++ ρTb)[i] = ρTa[i]'(by omega) := List.getElem_append_left (by omega)
      have hget2 : (ρTa ++ ρTm ++ ρTb)[i] = ρTa[i]'(by omega) := by
        have hlt : i < (ρTa ++ ρTm).length := by simp; omega
        rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
      rw [hget2, ← hget1]; exact h h1
  | .sort _, _, _, _, _, _, _, _, _, _, h => h
  | .const _ _, _, _, _, _, _, _, _, _, _, h => h
  | .app f a, ρa, ρm, ρb, ρTa, ρTm, ρTb, _, hTa, hTm, ⟨A, B, hR, hT, hf, ha, hsf⟩ => by
    simp only [VExpr.liftN, SemHasType]
    rw [evalExpr_liftN H M v f ρa ρm ρb, evalExpr_liftN H M v a ρa ρm ρb]
    exact ⟨A, B, hR, hT, hf, ha, semHasType_liftN hTa hTm hsf⟩
  | .lam A b, ρa, ρm, ρb, ρTa, ρTm, ρTb, _, hTa, hTm, ⟨B, hR, hT, hm, hsb⟩ => by
    simp only [VExpr.liftN, SemHasType]
    have hAeq := evalExpr_liftN H M v A ρa ρm ρb
    have hLamEq : evalExpr H M v (ρa ++ ρm ++ ρb)
        (.lam (A.liftN ρm.length ρa.length) (b.liftN ρm.length (ρa.length + 1))) =
        evalExpr H M v (ρa ++ ρb) (.lam A b) := evalExpr_liftN H M v (.lam A b) ρa ρm ρb
    rw [hLamEq, hAeq]
    exact ⟨B, hR, hT, hm, fun x hx =>
      semHasType_liftN (ρa := x :: ρa) (ρm := ρm) (ρb := ρb)
        (ρTa := evalExpr H M v (ρa ++ ρb) A :: ρTa) (ρTm := ρTm) (ρTb := ρTb)
        (by simp [hTa]) hTm (hsb x hx)⟩
  | .forallE _ _, _, _, _, _, _, _, _, _, _, h => h

theorem semHasType_inst {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {e e0 : VExpr} {ρa ρb ρTa ρTb : List H.Val} {A0 T : H.Val},
      ρa.length = ρTa.length →
      SemHasType H env M v (ρa ++ evalExpr H M v ρb e0 :: ρb) (ρTa ++ A0 :: ρTb) e T →
      SemHasType H env M v ρb ρTb e0 A0 →
      SemHasType H env M v (ρa ++ ρb) (ρTa ++ ρTb) (e.inst e0 ρa.length) T
  | .bvar i, e0, ρa, ρb, ρTa, ρTb, A0, T, hTa, h, he0 => by
    simp only [VExpr.inst]
    split
    · rename_i hilt
      intro hi'
      have h1 : i < (ρTa ++ A0 :: ρTb).length := by simp; omega
      have hget1 : (ρTa ++ A0 :: ρTb)[i] = ρTa[i]'(by omega) := List.getElem_append_left (by omega)
      have hget2 : (ρTa ++ ρTb)[i] = ρTa[i]'(by omega) := List.getElem_append_left (by omega)
      rw [hget2, ← hget1]; exact h h1
    · split
      · rename_i _ heq
        subst heq
        have h1 : ρa.length < (ρTa ++ A0 :: ρTb).length := by simp [hTa]
        have hget : (ρTa ++ A0 :: ρTb)[ρa.length] = A0 := by
          rw [List.getElem_append_right (by omega)]; simp [hTa]
        have hTC : TypeCompat H T A0 := hget ▸ h h1
        have hlift := semHasType_liftN (ρa := []) (ρm := ρa) (ρb := ρb)
          (ρTa := []) (ρTm := ρTa) (ρTb := ρTb) rfl hTa he0
        simpa using hlift.compat hTC.symm
      · rename_i hge hne
        intro hi'
        have hgt : ρa.length < i := by omega
        have h1 : i < (ρTa ++ A0 :: ρTb).length := by simp at hi' ⊢; omega
        have hget1 : (ρTa ++ A0 :: ρTb)[i] = ρTb[i - 1 - ρTa.length]'(by simp at hi'; omega) := by
          rw [List.getElem_append_right (by omega)]
          have hsub : i - ρTa.length = (i - 1 - ρTa.length) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
        have hget2 : (ρTa ++ ρTb)[i - 1] = ρTb[i - 1 - ρTa.length]'(by simp at hi'; omega) :=
          List.getElem_append_right (by omega)
        rw [hget2, ← hget1]; exact h h1
  | .sort _, _, _, _, _, _, _, _, _, h, _ => h
  | .const _ _, _, _, _, _, _, _, _, _, h, _ => h
  | .app f a, e0, ρa, ρb, ρTa, ρTb, A0, _, hTa, ⟨A, B, hR, hT, hf, ha, hsf⟩, he0 => by
    simp only [VExpr.inst, SemHasType]
    rw [evalExpr_inst H M v f e0 ρa ρb, evalExpr_inst H M v a e0 ρa ρb]
    exact ⟨A, B, hR, hT, hf, ha, semHasType_inst hTa hsf he0⟩
  | .lam A b, e0, ρa, ρb, ρTa, ρTb, A0, _, hTa, ⟨B, hR, hT, hm, hsb⟩, he0 => by
    simp only [VExpr.inst, SemHasType]
    have hAeq := evalExpr_inst H M v A e0 ρa ρb
    have hLamEq :
        evalExpr H M v (ρa ++ ρb) (.lam (A.inst e0 ρa.length) (b.inst e0 (ρa.length + 1))) =
        evalExpr H M v (ρa ++ evalExpr H M v ρb e0 :: ρb) (.lam A b) :=
      evalExpr_inst H M v (.lam A b) e0 ρa ρb
    rw [hLamEq, hAeq]
    exact ⟨B, hR, hT, hm, fun x hx =>
      semHasType_inst (ρa := x :: ρa) (ρb := ρb)
        (ρTa := evalExpr H M v (ρa ++ evalExpr H M v ρb e0 :: ρb) A :: ρTa) (ρTb := ρTb)
        (by simp [hTa]) (hsb x hx) he0⟩
  | .forallE _ _, _, _, _, _, _, _, _, _, h, _ => h

theorem semHasType_closed0_instL {env : VEnv} {M : ConstInterp H} {U : Nat} {v : Nat → Nat}
    {ls : List VLevel} (hcl : env.Closed) :
    ∀ {e : VExpr} {ρ ρT : List H.Val} {T : H.Val},
      e.WF U 0 →
      SemHasType H env M (fun i => (ls.map (VLevel.eval v)).getD i 0) [] [] e T →
      SemHasType H env M v ρ ρT (e.instL ls) T := by
  let vLs := fun i => (ls.map (VLevel.eval v)).getD i 0
  have hvEq : ∀ i, i < U → (ls.getD i .zero).eval v = vLs i := fun i _ => by
    simp only [vLs, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl
  have hconv : ∀ (e : VExpr), e.LevelWF U → ∀ (ρa ρb : List H.Val), e.ClosedN ρa.length →
      evalExpr H M v (ρa ++ ρb) (e.instL ls) = evalExpr H M vLs ρa e := fun e hlwf ρa ρb hclE => by
    rw [evalExpr_closedN H M v (VExpr.closedN_instL hclE), evalExpr_instL]
    exact evalExpr_levelWF H M hlwf hvEq ρa
  have hgen : ∀ {e : VExpr} {ρa ρb ρTa ρTb : List H.Val} {T : H.Val},
      ρa.length = ρTa.length → e.LevelWF U → e.ClosedN ρa.length →
      SemHasType H env M vLs ρa ρTa e T →
      SemHasType H env M v (ρa ++ ρb) (ρTa ++ ρTb) (e.instL ls) T := by
    intro e
    induction e with
    | bvar i =>
      intro ρa ρb ρTa ρTb T hTa _ hclE h hi'
      have h1 : i < ρTa.length := hTa ▸ hclE
      have hget : (ρTa ++ ρTb)[i] = ρTa[i]'h1 := List.getElem_append_left h1
      rw [hget]; exact h h1
    | sort _ => intro _ _ _ _ _ _ _ _ h; exact h
    | const c us =>
      intro _ _ _ _ T _ hlwf _ h
      simp only [VExpr.instL, SemHasType] at h ⊢
      cases hc : env.constants c with
      | none => trivial
      | some ci =>
        simp only [hc] at h ⊢
        have hciWf := hcl.1 c ci hc
        have heq : evalExpr H M v [] (ci.type.instL (us.map (VLevel.inst ls))) =
            evalExpr H M vLs [] (ci.type.instL us) := by
          rw [← VExpr.instL_instL, evalExpr_instL]
          apply evalExpr_levelWF H M (VExpr.levelWF_instL ci.type hlwf) hvEq []
        rwa [heq]
    | app f a ihf _ =>
      intro ρa ρb ρTa ρTb T hTa hlwf hclE ⟨A, B, hR, hT, hf, ha, hsf⟩
      simp only [VExpr.instL, SemHasType]
      rw [hconv f hlwf.1 ρa ρb hclE.1, hconv a hlwf.2 ρa ρb hclE.2]
      exact ⟨A, B, hR, hT, hf, ha, ihf hTa hlwf.1 hclE.1 hsf⟩
    | lam A b _ ihb =>
      intro ρa ρb ρTa ρTb T hTa hlwf hclE ⟨B, hR, hT, hm, hsb⟩
      simp only [VExpr.instL, SemHasType]
      have hAeq := hconv A hlwf.1 ρa ρb hclE.1
      have hLeq : evalExpr H M v (ρa ++ ρb) (.lam (A.instL ls) (b.instL ls)) =
          evalExpr H M vLs ρa (.lam A b) := hconv (.lam A b) hlwf ρa ρb hclE
      rw [hLeq, hAeq]
      exact ⟨B, hR, hT, hm, fun x hx =>
        ihb (ρa := x :: ρa) (ρb := ρb) (ρTa := evalExpr H M vLs ρa A :: ρTa) (ρTb := ρTb)
          (by simp [hTa]) hlwf.2 hclE.2 (hsb x hx)⟩
    | forallE _ _ _ _ => intro _ _ _ _ _ _ _ _ h; exact h
  intro e ρ ρT T hwf hsem
  exact hgen (ρa := []) (ρb := ρ) (ρTa := []) (ρTb := ρT) rfl hwf.1 hwf.2 hsem

theorem semHasType_congr_env {env env' : VEnv} {M M' : ConstInterp H} {v : Nat → Nat}
    (hle : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c)
    (hM : ∀ c us, (env.constants c).isSome = true → M'.val c us = M.val c us)
    (huses : EnvUsesOnlyDeclared env) :
    ∀ {e : VExpr} {ρ ρT : List H.Val} {T : H.Val},
      e.hasConst (fun n => (env.constants n).isNone) = false →
      SemHasType H env M v ρ ρT e T →
      SemHasType H env' M' v ρ ρT e T := by
  have hMN : ∀ c us, (env.constants c).isNone = false → M'.val c us = M.val c us := by
    intro c us hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ => exact hM c us (by simp [h0])
  intro e
  induction e with
  | bvar _ => intro _ _ _ _ h; exact h
  | sort _ => intro _ _ _ _ h; exact h
  | const c ls =>
    intro _ _ T hno h
    simp only [VExpr.hasConst] at hno
    simp only [SemHasType] at h ⊢
    cases hc : env.constants c with
    | none => simp [hc] at hno
    | some ci =>
      have hc' : env'.constants c = some ci := by rw [hle c (by simp [hc]), hc]
      simp only [hc] at h; simp only [hc']
      have hEq : evalExpr H M' v [] (ci.type.instL ls) = evalExpr H M v [] (ci.type.instL ls) :=
        evalExpr_hasConst_false H v (by rw [hasConst_instL]; exact huses.1 c ci hc) hMN []
      rwa [hEq]
  | app f a ihf _ =>
    intro ρ ρT T hno ⟨A, B, hR, hT, hf, ha, hsf⟩
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [SemHasType]
    rw [evalExpr_hasConst_false H v hno.1 hMN ρ, evalExpr_hasConst_false H v hno.2 hMN ρ]
    exact ⟨A, B, hR, hT, hf, ha, ihf hno.1 hsf⟩
  | lam A b _ ihb =>
    intro ρ ρT T hno ⟨B, hR, hT, hm, hsb⟩
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [SemHasType]
    have hAeq := evalExpr_hasConst_false H v hno.1 hMN ρ
    have hLeq : evalExpr H M' v ρ (.lam A b) = evalExpr H M v ρ (.lam A b) :=
      evalExpr_hasConst_false H v (by simp [VExpr.hasConst, hno.1, hno.2]) hMN ρ
    rw [hLeq, hAeq]
    exact ⟨B, hR, hT, hm, fun x hx => ihb hno.2 (hsb x hx)⟩
  | forallE _ _ _ _ => intro _ _ _ _ h; exact h

/-! ## 6. Telescope Helpers for `SemHasType`, `DefEqSemHasType`, & `OneCtorProjSem` -/

/-- Pointwise membership of a value list `xs` (outermost first) in a telescope `tele`. -/
inductive TeleMem {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    List H.Val → List VExpr → List H.Val → Prop where
  | nil {ρ : List H.Val} : TeleMem H M v ρ [] []
  | cons {ρ : List H.Val} {A : VExpr} {rest : List VExpr} {x : H.Val} {xs : List H.Val} :
      H.mem x (H.car (evalExpr H M v ρ A)) →
      TeleMem H M v (x :: ρ) rest xs →
      TeleMem H M v ρ (A :: rest) (x :: xs)

/-- Semantic binder types pushed by a telescope `tele` instantiated by `xs` (innermost first). -/
@[expose] noncomputable def teleTypes {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    List H.Val → List VExpr → List H.Val → List H.Val
  | _, [], _ => []
  | _, _ :: _, [] => []
  | ρ, A :: rest, x :: xs => teleTypes H M v (x :: ρ) rest xs ++ [evalExpr H M v ρ A]

theorem teleMem_length {M : ConstInterp H} {v : Nat → Nat} {ρ : List H.Val}
    {tele : List VExpr} {xs : List H.Val} (h : TeleMem H M v ρ tele xs) :
    xs.length = tele.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem teleTypes_length {M : ConstInterp H} {v : Nat → Nat} {ρ : List H.Val}
    {tele : List VExpr} {xs : List H.Val} (h : TeleMem H M v ρ tele xs) :
    (teleTypes H M v ρ tele xs).length = tele.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [teleTypes, ih]

theorem teleMem_of_teleRel {M : ConstInterp H} {v : Nat → Nat} {ρ1 ρ2 : List H.Val}
    {tele : List VExpr} {xs1 xs2 : List H.Val} (h : TeleRel H M v ρ1 ρ2 tele xs1 xs2) :
    TeleMem H M v ρ1 tele xs1 := by
  induction h with
  | nil => exact .nil
  | cons _ hS hx _ ih => exact .cons (hS.sEq_mem_left hx) ih

theorem teleMem_to_teleRel {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {ret : VExpr} {xs : List H.Val},
      H.IsSetoid (evalExpr H M v ρ (VExpr.foralls tele ret)) →
      TeleMem H M v ρ tele xs →
      TeleRel H M v ρ ρ tele xs xs
  | _, [], _, _, _, .nil => .nil
  | ρ, A :: rest, ret, x :: xs, hS, .cons hx htl => by
    have hR := H.isSetoid_sPi_iff.mp hS
    exact .cons rfl hR.1 (hR.1.sEq_refl hx) (teleMem_to_teleRel (hR.2.1 x hx) htl)

theorem teleMem_append {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {t1 t2 : List VExpr} {x1 x2 : List H.Val},
      TeleMem H M v ρ t1 x1 → TeleMem H M v (x1.reverse ++ ρ) t2 x2 →
      TeleMem H M v ρ (t1 ++ t2) (x1 ++ x2)
  | _, [], _, [], _, .nil, h2 => by simpa using h2
  | ρ, A :: r1, t2, x :: xs1, x2, .cons hx h1, h2 => by
    refine .cons hx (teleMem_append h1 ?_)
    simpa [List.reverse_cons, List.append_assoc] using h2

theorem teleMem_split_append {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {t1 t2 : List VExpr} {xs : List H.Val},
      TeleMem H M v ρ (t1 ++ t2) xs →
      ∃ x1 x2, xs = x1 ++ x2 ∧ TeleMem H M v ρ t1 x1 ∧ TeleMem H M v (x1.reverse ++ ρ) t2 x2
  | _, [], _, xs, h => ⟨[], xs, rfl, .nil, by simpa using h⟩
  | ρ, A :: r1, t2, x :: xs, .cons hx htl => by
    obtain ⟨x1, x2, rfl, h1, h2⟩ := teleMem_split_append htl
    exact ⟨x :: x1, x2, rfl, .cons hx h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩

theorem teleTypes_append {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {t1 t2 : List VExpr} {x1 x2 : List H.Val},
      TeleMem H M v ρ t1 x1 →
      teleTypes H M v ρ (t1 ++ t2) (x1 ++ x2) =
        teleTypes H M v (x1.reverse ++ ρ) t2 x2 ++ teleTypes H M v ρ t1 x1
  | _, [], _, [], _, .nil => by simp [teleTypes]
  | ρ, A :: r1, t2, x :: xs1, x2, .cons _ h1 => by
    simp only [List.cons_append, teleTypes, teleTypes_append h1, List.reverse_cons,
      List.append_assoc, List.nil_append]

theorem teleMem_congr_M {M1 M2 : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ : List H.Val} {tele : List VExpr} {xs : List H.Val},
      (∀ A ∈ tele, ∀ ρ', evalExpr H M1 v ρ' A = evalExpr H M2 v ρ' A) →
      TeleMem H M1 v ρ tele xs → TeleMem H M2 v ρ tele xs
  | _, [], _, _, .nil => .nil
  | ρ, A :: _, _ :: _, hEq, .cons hx htl =>
    .cons (hEq A List.mem_cons_self ρ ▸ hx)
      (teleMem_congr_M (fun B hB => hEq B (List.mem_cons_of_mem A hB)) htl)

/-- Peel `VExpr.lams tele body` at `VExpr.foralls tele tyBody` into `SemHasType` on `body`. -/
theorem semHasType_lams_of_isSetoid_foralls {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {tele : List VExpr} {body tyBody : VExpr} {ρ ρT : List H.Val},
      H.IsSetoid (evalExpr H M v ρ (VExpr.foralls tele tyBody)) →
      H.mem (evalExpr H M v ρ (VExpr.lams tele body))
        (H.car (evalExpr H M v ρ (VExpr.foralls tele tyBody))) →
      (∀ xs, TeleMem H M v ρ tele xs →
        SemHasType H env M v (xs.reverse ++ ρ) (teleTypes H M v ρ tele xs ++ ρT)
          body (evalExpr H M v (xs.reverse ++ ρ) tyBody)) →
      SemHasType H env M v ρ ρT (VExpr.lams tele body)
        (evalExpr H M v ρ (VExpr.foralls tele tyBody))
  | [], body, tyBody, ρ, ρT, _, _, hbody => by
    simpa [VExpr.lams, VExpr.foralls, teleTypes] using hbody [] .nil
  | A :: rest, body, tyBody, ρ, ρT, hS, hmem, hbody => by
    simp only [VExpr.lams, VExpr.foralls, List.foldr_cons, evalExpr] at hS hmem ⊢
    have hR := H.isSetoid_sPi_iff.mp hS
    refine ⟨fun x => evalExpr H M v (x :: ρ) (VExpr.foralls rest tyBody), hR, .refl, hmem,
      fun x hx => ?_⟩
    have hmem_x : H.mem (evalExpr H M v (x :: ρ) (VExpr.lams rest body))
        (H.car (evalExpr H M v (x :: ρ) (VExpr.foralls rest tyBody))) := by
      have happ := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 x hx
      rwa [H.rawApp_rawLam hx] at happ
    exact semHasType_lams_of_isSetoid_foralls (hR.2.1 x hx) hmem_x fun xs hxs => by
      have h1 := hbody (x :: xs) (.cons hx hxs)
      simpa [List.reverse_cons, List.append_assoc, teleTypes] using h1

/-- Feed `args` satisfying `TeleMem` into a `VExpr.foralls tele ret`-typed `head` for
`SemHasType`. -/
theorem semHasType_apps_of_foralls {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {tele : List VExpr} {args : List VExpr} {head ret : VExpr} {ρ ρT ρ0 : List H.Val},
      H.IsSetoid (evalExpr H M v ρ0 (VExpr.foralls tele ret)) →
      H.mem (evalExpr H M v ρ head) (H.car (evalExpr H M v ρ0 (VExpr.foralls tele ret))) →
      SemHasType H env M v ρ ρT head (evalExpr H M v ρ0 (VExpr.foralls tele ret)) →
      TeleMem H M v ρ0 tele (args.map (evalExpr H M v ρ)) →
      SemHasType H env M v ρ ρT (VExpr.apps head args)
        (evalExpr H M v ((args.map (evalExpr H M v ρ)).reverse ++ ρ0) ret)
  | [], [], head, ret, ρ, ρT, ρ0, _, _, hsh, .nil => hsh
  | A :: rest, a :: as, head, ret, ρ, ρT, ρ0, hS, hmem, hsh, .cons ha htl => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS hmem hsh
    have hR := H.isSetoid_sPi_iff.mp hS
    have hmem_app : H.mem (evalExpr H M v ρ (.app head a))
        (H.car (evalExpr H M v (evalExpr H M v ρ a :: ρ0) (VExpr.foralls rest ret))) :=
      (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 (evalExpr H M v ρ a) ha
    have hsh_app : SemHasType H env M v ρ ρT (.app head a)
        (evalExpr H M v (evalExpr H M v ρ a :: ρ0) (VExpr.foralls rest ret)) :=
      ⟨evalExpr H M v ρ0 A, fun x => evalExpr H M v (x :: ρ0) (VExpr.foralls rest ret),
        hR, .refl, hmem, ha, hsh⟩
    have ih := semHasType_apps_of_foralls (hR.2.1 _ ha) hmem_app hsh_app htl
    simpa [VExpr.apps, List.map_cons, List.reverse_cons, List.append_assoc] using ih

/-- Fold `H.mem` through `VExpr.foralls tele ret` via `foldApps`. -/
theorem foldApps_mem_of_foralls {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {tele : List VExpr} {ret : VExpr} {ρ0 : List H.Val} {f : H.Val} {xs : List H.Val},
      H.IsSetoid (evalExpr H M v ρ0 (VExpr.foralls tele ret)) →
      H.mem f (H.car (evalExpr H M v ρ0 (VExpr.foralls tele ret))) →
      TeleMem H M v ρ0 tele xs →
      H.mem (foldApps H f xs) (H.car (evalExpr H M v (xs.reverse ++ ρ0) ret))
  | [], _, _, _, [], _, hmem, .nil => hmem
  | A :: rest, ret, ρ0, f, x :: xs, hS, hmem, .cons hx htl => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS hmem
    have hR := H.isSetoid_sPi_iff.mp hS
    have hfx := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 x hx
    simpa [foldApps_cons, List.reverse_cons, List.append_assoc] using
      foldApps_mem_of_foralls (hR.2.1 x hx) hfx htl

private theorem foldApps_empty_val {xs : List H.Val} : foldApps H H.empty xs = H.empty := by
  induction xs with
  | nil => rfl
  | cons x _ ih => rw [foldApps_cons, H.rawApp_empty, ih]

/-- Non-empty `foldApps` through a `foralls` type immediately yields `TeleMem`! -/
theorem foldApps_ne_empty_teleMem {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {tele : List VExpr} {ret : VExpr} {ρ0 : List H.Val} {f : H.Val} {xs : List H.Val},
      xs.length = tele.length →
      H.IsSetoid (evalExpr H M v ρ0 (VExpr.foralls tele ret)) →
      H.mem f (H.car (evalExpr H M v ρ0 (VExpr.foralls tele ret))) →
      foldApps H f xs ≠ H.empty →
      TeleMem H M v ρ0 tele xs
  | [], _, _, _, [], _, _, _, _ => .nil
  | A :: rest, ret, ρ0, f, x :: xs, hlen, hS, hmem, hne => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS hmem
    have hR := H.isSetoid_sPi_iff.mp hS
    have hx : H.mem x (H.car (evalExpr H M v ρ0 A)) := by
      by_cases h : H.mem x (H.car (evalExpr H M v ρ0 A))
      · exact h
      · have h0 := rawApp_eq_empty_of_not_mem_dom ((H.mem_car_sPi hR).mp hmem).1 h
        rw [foldApps_cons, h0, foldApps_empty_val] at hne
        exact False.elim (hne rfl)
    have hfx := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 x hx
    exact .cons hx (foldApps_ne_empty_teleMem (Nat.succ.inj hlen) (hR.2.1 x hx) hfx hne)

/-- If `SemHasType` holds on `VExpr.apps head args` with head type `H.propTrue`, then
`T_end = H.propTrue`! -/
theorem semHasType_apps_eq_propTrue {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {args : List VExpr} {head : VExpr} {ρ ρT : List H.Val} {T_end : H.Val},
      (∀ T_h, SemHasType H env M v ρ ρT head T_h → T_h = H.propTrue) →
      SemHasType H env M v ρ ρT (VExpr.apps head args) T_end →
      T_end = H.propTrue
  | [], _, _, _, _, hhead, hsem => hhead _ hsem
  | a :: _, head, _, _, _, hhead, hsem =>
    semHasType_apps_eq_propTrue (head := .app head a) (fun _ ⟨_, _, hR', hT', hf', ha', hsf'⟩ =>
      hT'.eq_propTrue_left
        (sPi_codomain_eq_propTrue_of_eq_propTrue hR' hf' (hhead _ hsf') ha')) hsem

/-- Peeling `SemHasType` across `VExpr.apps head args` where `head` has a `VExpr.foralls tele ret`
type extracts either `TeleMem` on `args` (plus `TypeCompat` at `T_end`!) or `T_end = H.propTrue`! -/
theorem semHasType_apps_peel_foralls {env : VEnv} {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {args tele : List VExpr} {head ret : VExpr} {ρ ρT ρ0 : List H.Val} {T_end : H.Val},
      args.length = tele.length →
      H.IsSetoid (evalExpr H M v ρ0 (VExpr.foralls tele ret)) →
      H.mem (evalExpr H M v ρ head) (H.car (evalExpr H M v ρ0 (VExpr.foralls tele ret))) →
      (∀ T_h, SemHasType H env M v ρ ρT head T_h →
        TypeCompat H T_h (evalExpr H M v ρ0 (VExpr.foralls tele ret))) →
      SemHasType H env M v ρ ρT (VExpr.apps head args) T_end →
      (TeleMem H M v ρ0 tele (args.map (evalExpr H M v ρ)) ∧
        TypeCompat H T_end (evalExpr H M v ((args.map (evalExpr H M v ρ)).reverse ++ ρ0) ret)) ∨
      T_end = H.propTrue
  | [], [], _, _, _, _, _, _, _, _, _, hhead, hsem => Or.inl ⟨.nil, hhead _ hsem⟩
  | [], _ :: _, _, _, _, _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, _, _, _, hlen, _, _, _, _ => by cases hlen
  | a :: as, A :: rest, head, ret, ρ, ρT, ρ0, T_end, hlen, hS, hmem, hhead, hsem => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS hmem hhead
    have hR := H.isSetoid_sPi_iff.mp hS
    by_cases ha : H.mem (evalExpr H M v ρ a) (H.car (evalExpr H M v ρ0 A))
    · have hfx : H.mem (evalExpr H M v ρ (.app head a))
          (H.car (evalExpr H M v (evalExpr H M v ρ a :: ρ0) (VExpr.foralls rest ret))) :=
        (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 (evalExpr H M v ρ a) ha
      have hhead' : ∀ T_ha, SemHasType H env M v ρ ρT (.app head a) T_ha →
          TypeCompat H T_ha
            (evalExpr H M v (evalExpr H M v ρ a :: ρ0) (VExpr.foralls rest ret)) := by
        intro T_ha ⟨A', B', hR', hT', hf', ha', hsf'⟩
        exact hT'.trans ((hhead _ hsf').sPi_codomain hR' hR hf' hmem ha' ha)
      rcases semHasType_apps_peel_foralls (head := .app head a) (Nat.succ.inj hlen)
        (hR.2.1 _ ha) hfx hhead' hsem with ⟨htl, hTC⟩ | hPT
      · exact Or.inl ⟨.cons ha htl, by simpa [List.reverse_cons, List.append_assoc] using hTC⟩
      · exact Or.inr hPT
    · right
      exact semHasType_apps_eq_propTrue (head := .app head a)
        (fun _ ⟨A', B', hR', hT', hf', ha', hsf'⟩ =>
          hT'.eq_propTrue_left
            ((hhead _ hsf').sPi_codomain_propTrue_of_not_mem hR' hR hf' hmem ha' ha))
        hsem

/-- Side invariant on `env`'s `defeqs`: every closed `df` satisfies `SemHasType` on `df.lhs` and
`df.rhs` at `evalExpr df.type`. -/
@[expose] noncomputable def DefEqSemHasType {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : VEnv) (M : ConstInterp H) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    let T := evalExpr H M v [] df.type
    SemHasType H env M v [] [] df.lhs T ∧ SemHasType H env M v [] [] df.rhs T

theorem eq_propTrue_foralls_teleMem {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {tele : List VExpr} {ret : VExpr} {ρ : List H.Val} {f : H.Val} {xs : List H.Val},
      H.IsSetoid (evalExpr H M v ρ (VExpr.foralls tele ret)) →
      H.mem f (H.car (evalExpr H M v ρ (VExpr.foralls tele ret))) →
      evalExpr H M v ρ (VExpr.foralls tele ret) = H.propTrue →
      TeleMem H M v ρ tele xs →
      evalExpr H M v (xs.reverse ++ ρ) ret = H.propTrue
  | [], _, _, _, [], _, _, hPT, .nil => hPT
  | A :: rest, ret, ρ, f, x :: xs, hS, hmem, hPT, .cons hx htl => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS hmem hPT
    have hR := H.isSetoid_sPi_iff.mp hS
    have hfx := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 x hx
    have hPT' := sPi_codomain_eq_propTrue_of_eq_propTrue hR hmem hPT hx
    simpa [List.reverse_cons, List.append_assoc] using
      eq_propTrue_foralls_teleMem (hR.2.1 x hx) hfx hPT' htl

/-- Evaluating `VExpr.lams doms body` on `xs` whose type `VExpr.foralls tele ret` is
`TypeCompat` with `SemHasType` on the lambda produces either `evalExpr (xs.reverse ++ ρ) body`
or `(H.empty ∧ evalExpr (xs.reverse ++ ρ_r) ret = H.propTrue)`! -/
theorem foldApps_lams_eval_or_propTrue {env : VEnv} {M : ConstInterp H} {v v_r : Nat → Nat} :
    ∀ {doms tele : List VExpr} {body ret : VExpr} {ρ ρT ρ_r : List H.Val} {xs : List H.Val},
      doms.length = tele.length →
      H.IsSetoid (evalExpr H M v_r ρ_r (VExpr.foralls tele ret)) →
      H.mem (evalExpr H M v ρ (VExpr.lams doms body))
        (H.car (evalExpr H M v_r ρ_r (VExpr.foralls tele ret))) →
      SemHasType H env M v ρ ρT (VExpr.lams doms body)
        (evalExpr H M v_r ρ_r (VExpr.foralls tele ret)) →
      TeleMem H M v_r ρ_r tele xs →
      foldApps H (evalExpr H M v ρ (VExpr.lams doms body)) xs =
        evalExpr H M v (xs.reverse ++ ρ) body ∨
      (foldApps H (evalExpr H M v ρ (VExpr.lams doms body)) xs = H.empty ∧
        evalExpr H M v_r (xs.reverse ++ ρ_r) ret = H.propTrue)
  | [], [], _, _, _, _, _, [], _, _, _, _, .nil => Or.inl rfl
  | [], _ :: _, _, _, _, _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, _, _, _, hlen, _, _, _, _ => by cases hlen
  | D :: dRest, A :: aRest, body, ret, ρ, ρT, ρ_r, x :: xs, hlen, hS, hmem, hsh, .cons hx htl => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS hmem hsh
    simp only [VExpr.lams, List.foldr_cons, evalExpr] at hmem hsh ⊢
    have hR := H.isSetoid_sPi_iff.mp hS
    obtain ⟨B', hR', hTC', hLamM', hsb'⟩ := hsh
    by_cases hxD : H.mem x (H.car (evalExpr H M v ρ D))
    · have hfx : H.mem (evalExpr H M v (x :: ρ) (VExpr.lams dRest body))
          (H.car (evalExpr H M v_r (x :: ρ_r) (VExpr.foralls aRest ret))) := by
        have h0 := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 x hx
        rwa [H.rawApp_rawLam hxD] at h0
      have hTC_x : TypeCompat H
          (evalExpr H M v_r (x :: ρ_r) (VExpr.foralls aRest ret)) (B' x) :=
        hTC'.sPi_codomain hR hR' hmem hLamM' hx hxD
      have hsh_x : SemHasType H env M v (x :: ρ) (evalExpr H M v ρ D :: ρT)
          (VExpr.lams dRest body) (evalExpr H M v_r (x :: ρ_r) (VExpr.foralls aRest ret)) :=
        (hsb' x hxD).compat hTC_x.symm
      rw [foldApps_cons, H.rawApp_rawLam hxD]
      simpa [VExpr.lams, List.reverse_cons, List.append_assoc] using
        foldApps_lams_eval_or_propTrue (Nat.succ.inj hlen) (hR.2.1 x hx) hfx hsh_x htl
    · right
      have h0 : H.rawApp (H.rawLam (H.car (evalExpr H M v ρ D))
          fun x => evalExpr H M v (x :: ρ) (List.foldr VExpr.lam body dRest)) x = H.empty := by
        apply H.ext; intro z
        rw [H.mem_rawApp, H.mem_rawLam]
        refine ⟨fun ⟨x', hx', _, _, hp⟩ => ?_, fun h => False.elim (H.not_mem_empty z h)⟩
        obtain ⟨rfl, _⟩ := H.pair_inj hp
        exact False.elim (hxD hx')
      rw [foldApps_cons, h0, foldApps_empty_val]
      refine ⟨rfl, ?_⟩
      have hPTx := hTC'.sPi_codomain_propTrue_of_not_mem hR hR' hmem hLamM' hx hxD
      have hfx := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 x hx
      simpa [List.reverse_cons, List.append_assoc] using
        eq_propTrue_foralls_teleMem (hR.2.1 x hx) hfx hPTx htl

theorem evalExpr_bvar_rev_append {M : ConstInterp H} {v : Nat → Nat}
    {xs ρ : List H.Val} {k : Nat} (hk : k < xs.length) :
    evalExpr H M v (xs.reverse ++ ρ) (.bvar k) = xs.getD (xs.length - 1 - k) H.empty := by
  have h1 : k < xs.reverse.length := by simp [hk]
  have h2 : xs.length - 1 - k < xs.length := by omega
  simp only [evalExpr, List.getD, List.getElem?_append_left h1, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, List.getElem_reverse]

/-- Specialization of `foldApps_lams_eval_or_propTrue` to projection minor lambdas
`VExpr.lams doms (.bvar (doms.length - 1 - curIdx))`. -/
theorem foldApps_lams_bvar_of_typeCompat {env : VEnv} {M : ConstInterp H} {v v_r : Nat → Nat}
    {doms tele : List VExpr} {ret : VExpr} {ρ ρT ρ_r : List H.Val} {xs : List H.Val}
    {k curIdx : Nat}
    (hlen : doms.length = tele.length) (hk : k < doms.length)
    (hcur : doms.length - 1 - k = curIdx)
    (hS : H.IsSetoid (evalExpr H M v_r ρ_r (VExpr.foralls tele ret)))
    (hmem : H.mem (evalExpr H M v ρ (VExpr.lams doms (.bvar k)))
      (H.car (evalExpr H M v_r ρ_r (VExpr.foralls tele ret))))
    (hsh : SemHasType H env M v ρ ρT (VExpr.lams doms (.bvar k))
      (evalExpr H M v_r ρ_r (VExpr.foralls tele ret)))
    (htm : TeleMem H M v_r ρ_r tele xs) :
    foldApps H (evalExpr H M v ρ (VExpr.lams doms (.bvar k))) xs = xs.getD curIdx H.empty ∨
    (foldApps H (evalExpr H M v ρ (VExpr.lams doms (.bvar k))) xs = H.empty ∧
      evalExpr H M v_r (xs.reverse ++ ρ_r) ret = H.propTrue) := by
  rcases foldApps_lams_eval_or_propTrue hlen hS hmem hsh htm with heq | hPT
  · left
    have hxsLen : xs.length = doms.length := (teleMem_length htm).trans hlen.symm
    rw [heq, evalExpr_bvar_rev_append (hxsLen ▸ hk), hxsLen, hcur]
  · exact Or.inr hPT

/-- Patching a curried function `g ∈ car (foralls tele ret)` at a single telescope tuple `xs`
to return any `u ∈ car (ret[xs])`! -/
theorem tele_patch_elem {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {tele : List VExpr} {ret : VExpr} {ρ : List H.Val} {g : H.Val} {xs : List H.Val} {u : H.Val},
      H.IsSetoid (evalExpr H M v ρ (VExpr.foralls tele ret)) →
      H.mem g (H.car (evalExpr H M v ρ (VExpr.foralls tele ret))) →
      TeleMem H M v ρ tele xs →
      H.mem u (H.car (evalExpr H M v (xs.reverse ++ ρ) ret)) →
      ∃ g', H.mem g' (H.car (evalExpr H M v ρ (VExpr.foralls tele ret))) ∧ foldApps H g' xs = u
  | [], _, _, _, [], u, _, _, .nil, hu => ⟨u, hu, rfl⟩
  | A :: rest, ret, ρ, g, x :: xs, u, hS, hg, .cons hx htl, hu => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS hg ⊢
    have hR := H.isSetoid_sPi_iff.mp hS
    have hgx := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hg).1).2 x hx
    have hu' : H.mem u (H.car (evalExpr H M v (xs.reverse ++ x :: ρ) ret)) := by
      simpa [List.reverse_cons, List.append_assoc] using hu
    obtain ⟨g_rest, hg_rest, hfold⟩ := tele_patch_elem (hR.2.1 x hx) hgx htl hu'
    obtain ⟨hg', happ⟩ := sPi_patch_elem hR hg hx hg_rest
    exact ⟨_, hg', by rw [foldApps_cons, happ, hfold]⟩

/-- If `car (foralls tele ret) ⊆ car A1`, `SemHasType (lams doms body) A1`, and `ret[xs]` has
a non-empty element `u ≠ H.empty`, then `foldApps (evalExpr (lams doms body)) xs` evaluates
cleanly to `evalExpr (xs.reverse ++ ρ) body`! -/
theorem foldApps_lams_eval_of_sub_car {env : VEnv} {M : ConstInterp H} {v v_r : Nat → Nat} :
    ∀ {doms tele : List VExpr} {body ret : VExpr} {ρ ρT ρ_r : List H.Val}
      {A1 : H.Val} {xs : List H.Val} {u : H.Val},
      doms.length = tele.length →
      H.IsSetoid (evalExpr H M v_r ρ_r (VExpr.foralls tele ret)) →
      H.mem (evalExpr H M v ρ (VExpr.lams doms body))
        (H.car (evalExpr H M v_r ρ_r (VExpr.foralls tele ret))) →
      (∀ g, H.mem g (H.car (evalExpr H M v_r ρ_r (VExpr.foralls tele ret))) → H.mem g (H.car A1)) →
      SemHasType H env M v ρ ρT (VExpr.lams doms body) A1 →
      TeleMem H M v_r ρ_r tele xs →
      H.mem u (H.car (evalExpr H M v_r (xs.reverse ++ ρ_r) ret)) →
      u ≠ H.empty →
      foldApps H (evalExpr H M v ρ (VExpr.lams doms body)) xs =
        evalExpr H M v (xs.reverse ++ ρ) body
  | [], [], _, _, _, _, _, _, [], _, _, _, _, _, _, .nil, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by cases hlen
  | D :: dRest, A :: aRest, body, ret, ρ, ρT, ρ_r, A1, x :: xs, u,
      hlen, hS, hmem, hsub, hsh, .cons hx htl, hu, hune => by
    simp only [VExpr.foralls, List.foldr_cons, evalExpr] at hS hmem hsub
    simp only [VExpr.lams, List.foldr_cons, evalExpr] at hmem hsh ⊢
    have hR := H.isSetoid_sPi_iff.mp hS
    obtain ⟨B', hR', hTC', hLamM', hsb'⟩ := hsh
    obtain ⟨g_u, hguM, hguFold⟩ := tele_patch_elem (tele := A :: aRest) hS hmem (.cons hx htl) hu
    have hgu1 : H.mem g_u (H.car A1) := hsub g_u hguM
    have hguAppNe : H.rawApp g_u x ≠ H.empty := by
      intro h0; rw [foldApps_cons, h0, foldApps_empty_val] at hguFold; exact hune hguFold.symm
    have hstep : ∃ A1', H.mem x (H.car (evalExpr H M v ρ D)) ∧
        TypeCompat H A1' (B' x) ∧
        (∀ g', H.mem g' (H.car (evalExpr H M v_r (x :: ρ_r) (VExpr.foralls aRest ret))) →
          H.mem g' (H.car A1')) := by
      generalize hE2 : H.sPi (evalExpr H M v ρ D) B' = T2 at hTC'
      cases hTC' with
      | refl =>
        rw [← hE2] at hgu1 hsub
        have hxD : H.mem x (H.car (evalExpr H M v ρ D)) := by
          by_cases h : H.mem x (H.car (evalExpr H M v ρ D))
          · exact h
          · exact False.elim (hguAppNe (rawApp_eq_empty_of_not_mem_dom
              ((H.mem_car_sPi hR').mp hgu1).1 h))
        refine ⟨B' x, hxD, .refl, fun g' hg' => ?_⟩
        obtain ⟨hgpM, hgpApp⟩ := sPi_patch_elem hR hmem hx hg'
        have hgp1 := hsub _ hgpM
        rw [← hgpApp]
        exact (H.mem_rawPi.mp ((H.mem_car_sPi hR').mp hgp1).1).2 x hxD
      | sort => exact False.elim (sPi_ne_USetoid hR' hE2)
      | @sPi Sa Sb Fa Fb hRa hRb _ _ haOnly _ hab =>
        have hxSa : H.mem x (H.car Sa) := by
          by_cases h : H.mem x (H.car Sa)
          · exact h
          · exact False.elim (hguAppNe (rawApp_eq_empty_of_not_mem_dom
              ((H.mem_car_sPi hRa).mp hgu1).1 h))
        have hxSb : H.mem x (H.car Sb) := by
          by_cases h : H.mem x (H.car Sb)
          · exact h
          · have h1 := (H.mem_rawPi.mp ((H.mem_car_sPi hRa).mp hgu1).1).2 x hxSa
            rw [haOnly x hxSa h, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
              H.mem_singleton] at h1
            exact False.elim (hguAppNe h1)
        have hSD := H.isSetoid_sPi_of_resp hR'
        have hSb := H.isSetoid_sPi_of_resp hRb
        have hxD : H.mem x (H.car (evalExpr H M v ρ D)) := by
          by_cases h : H.mem x (H.car (evalExpr H M v ρ D))
          · exact h
          · have hFbT := sPi_codomain_eq_propTrue_of_not_mem hSb hSD hE2.symm (hE2 ▸ hLamM') hxSb h
            have hFaT := (hab x hxSa hxSb).eq_propTrue_left hFbT
            have h1 := (H.mem_rawPi.mp ((H.mem_car_sPi hRa).mp hgu1).1).2 x hxSa
            rw [hFaT, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
              H.mem_singleton] at h1
            exact False.elim (hguAppNe h1)
        have hFbEq : Fb x = B' x :=
          sPi_inj_codomain_diff_dom hSb hSD hE2.symm (hE2 ▸ hLamM') hxSb hxD
        refine ⟨Fa x, hxD, hFbEq ▸ hab x hxSa hxSb, fun g' hg' => ?_⟩
        obtain ⟨hgpM, hgpApp⟩ := sPi_patch_elem hR hmem hx hg'
        have hgp1 := hsub _ hgpM
        rw [← hgpApp]
        exact (H.mem_rawPi.mp ((H.mem_car_sPi hRa).mp hgp1).1).2 x hxSa
    obtain ⟨A1', hxD, hTCA1', hsub'⟩ := hstep
    have hfx : H.mem (evalExpr H M v (x :: ρ) (VExpr.lams dRest body))
        (H.car (evalExpr H M v_r (x :: ρ_r) (VExpr.foralls aRest ret))) := by
      have h0 := (H.mem_rawPi.mp ((H.mem_car_sPi hR).mp hmem).1).2 x hx
      rwa [H.rawApp_rawLam hxD] at h0
    rw [foldApps_cons, H.rawApp_rawLam hxD]
    have hu' : H.mem u (H.car (evalExpr H M v_r (xs.reverse ++ x :: ρ_r) ret)) := by
      simpa [List.reverse_cons, List.append_assoc] using hu
    simpa [VExpr.lams, List.reverse_cons, List.append_assoc] using
      foldApps_lams_eval_of_sub_car (Nat.succ.inj hlen) (hR.2.1 x hx) hfx hsub'
        ((hsb' x hxD).compat hTCA1'.symm) htl hu' hune

/-- Specialization of `foldApps_lams_eval_of_sub_car` to projection minor lambdas. -/
theorem foldApps_lams_bvar_of_sub_car {env : VEnv} {M : ConstInterp H} {v v_r : Nat → Nat}
    {doms tele : List VExpr} {ret : VExpr} {ρ ρT ρ_r : List H.Val}
    {A1 : H.Val} {xs : List H.Val} {u : H.Val} {k curIdx : Nat}
    (hlen : doms.length = tele.length) (hk : k < doms.length)
    (hcur : doms.length - 1 - k = curIdx)
    (hS : H.IsSetoid (evalExpr H M v_r ρ_r (VExpr.foralls tele ret)))
    (hmem : H.mem (evalExpr H M v ρ (VExpr.lams doms (.bvar k)))
      (H.car (evalExpr H M v_r ρ_r (VExpr.foralls tele ret))))
    (hsub : ∀ g, H.mem g (H.car (evalExpr H M v_r ρ_r (VExpr.foralls tele ret))) →
      H.mem g (H.car A1))
    (hsh : SemHasType H env M v ρ ρT (VExpr.lams doms (.bvar k)) A1)
    (htm : TeleMem H M v_r ρ_r tele xs)
    (hu : H.mem u (H.car (evalExpr H M v_r (xs.reverse ++ ρ_r) ret)))
    (hune : u ≠ H.empty) :
    foldApps H (evalExpr H M v ρ (VExpr.lams doms (.bvar k))) xs = xs.getD curIdx H.empty := by
  have heq := foldApps_lams_eval_of_sub_car hlen hS hmem hsub hsh htm hu hune
  have hxsLen : xs.length = doms.length := (teleMem_length htm).trans hlen.symm
  rw [heq, evalExpr_bvar_rev_append (hxsLen ▸ hk), hxsLen, hcur]

/-- Pure semantic projection-extraction contract for every 1-type, 1-constructor inductive field
`(I, np, ni, nf, nrecs, curIdx)` in `oneCtor`. Depends ONLY on `env.constants I`,
`env.constants I.mkRec`, `M.val I`, and `M.val I.mkRec`, so it transfers across arbitrary fresh
environment extensions in 15 lines! -/
@[expose] noncomputable def OneCtorProjSem {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : VEnv) (M : ConstInterp H)
    (oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ {I : VName} {np ni nf nrecs curIdx : Nat},
    oneCtor I np ni nf nrecs curIdx →
    curIdx < nf ∧
    (∀ {us : List Nat} {ps idxs : List H.Val} {ici : VConstant},
      env.constants I = some ici →
      us.length = ici.uvars → bud.okConst I us →
      ps.length = np → idxs.length = ni →
      H.IsDiscrete (foldApps H (M.val I us) (ps ++ idxs))) ∧
    (∀ {us_rec : List Nat} {rci : VConstant},
      env.constants I.mkRec = some rci →
      us_rec.length = rci.uvars → bud.okConst I.mkRec us_rec →
      ∃ (rPre rPost mTele : List VExpr) (mRet rRet : VExpr),
        rci.type = VExpr.foralls (rPre ++ [VExpr.foralls mTele mRet] ++ rPost) rRet ∧
        rPre.length = np + 1 ∧ rPost.length = ni + 1 ∧
        mTele.length = nf + nrecs ∧
        (∀ ps motive x y,
          evalExpr H M (fun i => us_rec.getD i 0) (x :: motive :: ps) (VExpr.foralls rPost rRet) =
          evalExpr H M (fun i => us_rec.getD i 0) (y :: motive :: ps) (VExpr.foralls rPost rRet)) ∧
        ∀ {ps idxs : List H.Val} {motive minor major : H.Val},
          ps.length = np → idxs.length = ni →
          TeleMem H M (fun i => us_rec.getD i 0) []
            (rPre ++ [VExpr.foralls mTele mRet] ++ rPost)
            (ps ++ [motive, minor] ++ idxs ++ [major]) →
          (∀ (args : List H.Val),
            TeleMem H M (fun i => us_rec.getD i 0) (motive :: ps.reverse) mTele args →
            evalExpr H M (fun i => us_rec.getD i 0) (args.reverse ++ motive :: ps.reverse) mRet =
              evalExpr H M (fun i => us_rec.getD i 0)
                ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse) rRet →
            foldApps H minor args = args.getD curIdx H.empty ∨
              (foldApps H minor args = H.empty ∧
                evalExpr H M (fun i => us_rec.getD i 0)
                  (args.reverse ++ motive :: ps.reverse) mRet = H.propTrue)) →
          let res := foldApps H (M.val I.mkRec us_rec) (ps ++ [motive, minor] ++ idxs ++ [major])
          let target :=
            @ite _ (major = H.empty) (Classical.propDecidable _) H.empty
              ((decodeList H nf (H.snd (H.fst major))).reverse.getD curIdx H.empty)
          res = target ∨
            (res = H.empty ∧
              evalExpr H M (fun i => us_rec.getD i 0)
                ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse) rRet = H.propTrue))

theorem hasConst_foralls_false {p : VName → Bool} :
    ∀ {tele : List VExpr} {ret : VExpr},
      (VExpr.foralls tele ret).hasConst p = false →
      (∀ A ∈ tele, A.hasConst p = false) ∧ ret.hasConst p = false
  | [], _, h => ⟨fun _ hm => False.elim (List.not_mem_nil hm), h⟩
  | A :: rest, ret, h => by
    simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff] at h
    have ⟨hR, hRet⟩ := hasConst_foralls_false h.2
    refine ⟨fun B hB => ?_, hRet⟩
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact h.1
    · exact hR B hB'

private theorem hasConst_foralls_of_parts {p : VName → Bool} :
    ∀ {tele : List VExpr} {ret : VExpr},
      (∀ A ∈ tele, A.hasConst p = false) → ret.hasConst p = false →
      (VExpr.foralls tele ret).hasConst p = false
  | [], _, _, hr => hr
  | A :: rest, ret, ht, hr => by
    simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff]
    exact ⟨ht A List.mem_cons_self,
      hasConst_foralls_of_parts (fun B hB => ht B (List.mem_cons_of_mem A hB)) hr⟩

/-- Uniform monotonicity of `OneCtorProjSem` across any fresh extension `(env, M) ↦ (env', M')`! -/
theorem oneCtorProjSem_mono {bud bud' : VBudget} {env env' : VEnv} {M M' : ConstInterp H}
    {oneCtor : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (huses : EnvUsesOnlyDeclared env)
    (h1c : OneCtorProjSem H bud env M oneCtor)
    (hdom : ∀ {I np ni nf nrecs curIdx}, oneCtor I np ni nf nrecs curIdx →
      (env.constants I).isSome = true ∧ (env.constants I.mkRec).isSome = true)
    (hle : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c)
    (hM : ∀ c us, (env.constants c).isSome = true → M'.val c us = M.val c us)
    (hbud : ∀ c us, (env.constants c).isSome = true → bud'.okConst c us → bud.okConst c us) :
    OneCtorProjSem H bud' env' M' oneCtor := by
  have hMN : ∀ c us, (env.constants c).isNone = false → M'.val c us = M.val c us := by
    intro c us hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ => exact hM c us (by simp [h0])
  intro I np ni nf nrecs curIdx hmem
  obtain ⟨hIs, hRs⟩ := hdom hmem
  refine ⟨(h1c hmem).1, fun {us ps idxs ici} hI' hlen hok hp hi => ?_,
    fun {us_rec rci} hRec' hlen hok => ?_⟩
  · have hI : env.constants I = some ici := by rwa [hle I hIs] at hI'
    rw [hM I _ hIs]
    exact (h1c hmem).2.1 hI hlen (hbud I _ hIs hok) hp hi
  · have hRec : env.constants I.mkRec = some rci := by rwa [hle I.mkRec hRs] at hRec'
    obtain ⟨rPre, rPost, mTele, mRet, rRet, htyEq, hPreL, hPostL, hmLen, hPostConst, hEval⟩ :=
      (h1c hmem).2.2 hRec hlen (hbud I.mkRec _ hRs hok)
    have htyU := huses.1 _ _ hRec
    rw [htyEq] at htyU
    obtain ⟨hTeleU, hRetU⟩ := hasConst_foralls_false htyU
    have hmForallU :
        (VExpr.foralls mTele mRet).hasConst (fun n => (env.constants n).isNone) = false :=
      hTeleU _ (by simp)
    obtain ⟨hmTeleU, hmRetU⟩ := hasConst_foralls_false hmForallU
    have hrPostU :
        (VExpr.foralls rPost rRet).hasConst (fun n => (env.constants n).isNone) = false :=
      hasConst_foralls_of_parts (fun A hA => hTeleU A (by simp [hA])) hRetU
    refine ⟨rPre, rPost, mTele, mRet, rRet, htyEq, hPreL, hPostL, hmLen, ?_,
      fun {ps idxs motive minor major} hp hi htm hmin => ?_⟩
    · intro ps motive x y
      rw [evalExpr_hasConst_false H _ hrPostU hMN, evalExpr_hasConst_false H _ hrPostU hMN]
      exact hPostConst ps motive x y
    · let v_r := fun i => us_rec.getD i 0
      have htm0 : TeleMem H M v_r [] (rPre ++ [VExpr.foralls mTele mRet] ++ rPost)
          (ps ++ [motive, minor] ++ idxs ++ [major]) :=
        teleMem_congr_M (fun A hA ρ => evalExpr_hasConst_false H v_r (hTeleU A hA) hMN ρ) htm
      have hmin0 : ∀ args, TeleMem H M v_r (motive :: ps.reverse) mTele args →
          evalExpr H M v_r (args.reverse ++ motive :: ps.reverse) mRet =
            evalExpr H M v_r ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse) rRet →
          foldApps H minor args = args.getD curIdx H.empty ∨
            (foldApps H minor args = H.empty ∧
              evalExpr H M v_r (args.reverse ++ motive :: ps.reverse) mRet = H.propTrue) := by
        intro args ha hmrEq
        have ha' := teleMem_congr_M
          (fun A hA ρ => (evalExpr_hasConst_false H v_r (hmTeleU A hA) hMN ρ).symm) ha
        have hmrEq' : evalExpr H M' v_r (args.reverse ++ motive :: ps.reverse) mRet =
            evalExpr H M' v_r ((ps ++ [motive, minor] ++ idxs ++ [major]).reverse) rRet := by
          rw [evalExpr_hasConst_false H v_r hmRetU hMN, evalExpr_hasConst_false H v_r hRetU hMN]
          exact hmrEq
        rcases hmin args ha' hmrEq' with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by rwa [evalExpr_hasConst_false H v_r hmRetU hMN] at h2⟩
      have hres := hEval hp hi htm0 hmin0
      rw [hM I.mkRec _ hRs]
      rcases hres with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by rwa [evalExpr_hasConst_false H v_r hRetU hMN]⟩

end TypeCompatSec

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
