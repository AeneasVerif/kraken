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
  | axPropext {bud bud' : VBudget} {env : VEnv} {u : VLevel} :
      env.constants vNamePropext = none →
      InBound (u.eval fun _ => 0) →
      HasTypeB InBound bud env 0 (fun _ => 0) [] vPropextType (.sort u) →
      (∀ c us, c ≠ vNamePropext → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      AddDeclB InBound bud env (.ax vNamePropext 0 vPropextType)
        bud' (env.addConstRaw vNamePropext ⟨0, vPropextType⟩)
  | axPropext1 {bud bud' : VBudget} {env : VEnv} :
      env.constants vNamePropext = none →
      env.constants vNameEq ≠ none →
      env.constants vNameIff ≠ none →
      (∀ c us, c ≠ vNamePropext → bud'.okConst c us → bud.okConst c us) →
      (∀ df us, bud'.okDefEq df us → bud.okDefEq df us) →
      AddDeclB InBound bud env (.ax vNamePropext 0 vPropextType1)
        bud' (env.addConstRaw vNamePropext ⟨0, vPropextType1⟩)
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
      · exact .decl hB (.axPropext hfresh trivial (isDefEq_to_isDefEqB_top hty) (fun _ _ _ _ =>
          trivial) (fun _ _ _ => trivial))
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
    | axPropext hfresh hBu hty hbudC hbudD =>
      -- `vPropextType` (`Eq.{0} Prop a b`) is semantically untypable under canonical `Eq` + `Iff`!
      have hu := (isDefEq_usesOnlyDeclared huses (fun _ h =>
        False.elim (List.not_mem_nil h)) hty.toIsDefEq).1
      have hEqS : (env.constants vNameEq).isSome = true := by
        cases h0 : env.constants vNameEq with
        | none => simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hu
        | some _ => rfl
      have hIffS : (env.constants vNameIff).isSome = true := by
        cases h0 : env.constants vNameIff with
        | none => simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hu
        | some _ => rfl
      exact False.elim (vPropextType_untypable_of_canonical_eq hcl hM (hhooks.2.1 hIffS)
        (hhooks.1 hEqS).2 hBu hty)
    | axPropext1 hfresh hEqC hIffC hbudC hbudD =>
      have htyWf : vPropextType1.WF 0 0 := VExpr.wf_of_wfBool (by decide)
      have hEqS : (env.constants vNameEq).isSome = true := by
        cases h0 : env.constants vNameEq with
        | none => exact False.elim (hEqC h0)
        | some _ => rfl
      have hIffS : (env.constants vNameIff).isSome = true := by
        cases h0 : env.constants vNameIff with
        | none => exact False.elim (hIffC h0)
        | some _ => rfl
      have htyUses : vPropextType1.hasConst (fun n => (env.constants n).isNone) = false := by
        simp only [vPropextType1, VExpr.apps, VExpr.hasConst, List.foldl_cons, List.foldl_nil,
          Bool.or_false, Bool.false_or]
        cases h1 : env.constants vNameIff with
        | none => exact False.elim (hIffC h1)
        | some _ =>
          cases h2 : env.constants vNameEq with
          | none => exact False.elim (hEqC h2)
          | some _ => rfl
      have hM' : EnvModel H bud' (env.addConstRaw vNamePropext ⟨0, vPropextType1⟩)
          (M.update vNamePropext fun _ => H.empty) :=
        envModel_addConstRaw_fresh huses hM hfresh hbudC hbudD htyUses fun us hlen _ => by
          have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen
          subst hnil
          have heq := evalExpr_vPropextType1_eq_propTrue (hhooks.1 hEqS).1 (hhooks.2.1 hIffS)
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

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
