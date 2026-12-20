/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotTop
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 General Inductive Plug-In Hook (`InductPluginSpec` & `gEnvIndState_addCustomInduct`)
(`SingleFile/UnivGEnvIndCustom`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) general inductive extension engine and
clean plug-in hook for BOTH:
- Phase-1 non-recursive inductives in `UnivGEnvIndInduct` (enums, `Unit`/`PUnit`, 1-field structs,
  `Eq.{u}`, `True`, `False`, `And`), AND
- Recursive W-type inductives from sibling `SF-E6-GEnvRecInd`!

1. **`addInductBudget_old_const_iff` & `addInductBudget_old_defeq_iff`**: proves `addInductBudget`
   agrees identically with `bud` on all existing constants and defeqs of `env`.
2. **`InductPluginSpec` & `gEnvIndState_addCustomInduct`**: minimal, composable plug-in contract
   extending ANY `GEnvIndState H bud env` to `GEnvIndState H bud' (decl.addInduct env)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndCustom

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuot
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotAdd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotFinal
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotTop
open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndCustom leaked arch imports: {arch.toList}"

public section

/-! ## 1. `addInductBudget` Old-Constant / Old-DefEq Agreement Lemmas -/

theorem addInductBudget_old_const_iff {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwf : decl.WF env) {c : VName} {ci : VConstant} {us : List Nat}
    (hc : env.constants c = some ci) :
    (addInductBudget (InBound := InBound) bud decl okInd).okConst c us ↔ bud.okConst c us := by
  have hNotMem : c ∉ decl.allDeclaredNames := fun hm => by
    rw [hwf.names_fresh c hm] at hc; cases hc
  have hSplit : ∀ n, n ∈ decl.indNames ∨
      n ∈ (decl.types.flatMap fun it => it.ctors.map VInductCtor.name) ∨
      n ∈ (decl.types.map fun it => it.name.mkRec) → n ∈ decl.allDeclaredNames := by
    intro n h
    simp only [VInductDecl.allDeclaredNames, VInductDecl.indNames, List.mem_append] at h ⊢
    rcases h with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  have h1 : (decl.indNames.contains c) = false := by
    cases h : decl.indNames.contains c with
    | false => rfl
    | true => exact False.elim (hNotMem (hSplit c (Or.inl (List.mem_of_elem_eq_true h))))
  have h2 : ((decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false := by
    cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
    | false => rfl
    | true => exact False.elim (hNotMem (hSplit c (Or.inr (Or.inl (List.mem_of_elem_eq_true h)))))
  have h3 : ((decl.types.map fun it => it.name.mkRec).contains c) = false := by
    cases h : (decl.types.map fun it => it.name.mkRec).contains c with
    | false => rfl
    | true => exact False.elim (hNotMem (hSplit c (Or.inr (Or.inr (List.mem_of_elem_eq_true h)))))
  simp only [addInductBudget, h1, h2, h3, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

theorem addInductBudget_old_defeq_iff {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hUses : EnvUsesOnlyDeclared env) (hwf : decl.WF env) {df : VDefEq} {us : List Nat}
    (hd : env.defeqs df) :
    (addInductBudget (InBound := InBound) bud decl okInd).okDefEq df us ↔ bud.okDefEq df us := by
  have hNotMem : df ∉ decl.allDefEqs := (allDefEqs_lam_headed_and_fresh hUses hwf).2 df hd
  simp only [VInductDecl.allDefEqs, List.mem_append, not_or] at hNotMem
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hNotMem
  simp only [addInductBudget]
  rw [ite_eq_right (by rintro (ha | hb); exact h1 ha; exact h2 hb),
      ite_eq_right (by rintro (ha | hb | hc); exact h3 ha; exact h4 hb; exact h5 hc)]

/-! ## 2. General `DefEqsSynInvB` / `DefEqsLamInvCastB` Lifting for `decl.addInduct env` -/

theorem defEqsSynInvB_addInduct {InBound : Nat → Prop} {bud bud' : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} (hcl : env.Closed) (hUses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hBudC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hSyn : DefEqsSynInvB InBound bud env)
    (hLamNew : ∀ df us, df ∈ decl.allDefEqs → us.length = df.uvars → bud'.okDefEq df us →
      let v0 := fun i => us.getD i 0
      (∀ A b, df.lhs = .lam A b →
        ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
          HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [A] b B) ∧
      (∀ A b, df.rhs = .lam A b →
        ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
          HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [A] b B))
    (hTyEquivNew : ∀ {c ci ls1 ls2 U v},
      c ∈ decl.allDeclaredNames →
      (decl.addInduct env).constants c = some ci →
      ls1.length = ci.uvars → ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 →
      bud'.okConst c (ls1.map (VLevel.eval v)) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqB InBound bud' (decl.addInduct env) U v []
          (ci.type.instL ls1) (ci.type.instL ls2) (.sort u)) :
    DefEqsSynInvB InBound bud' (decl.addInduct env) := by
  let env' := decl.addInduct env
  have hle : env.LE env' := VInductDecl.le_addInduct hwf
  have hCl' : env'.Closed := VInductDecl.closed_addInduct hcl hwf
  have hAmb : AmbientExt bud env bud' env' := ⟨hle, hCl', hBudC, hBudD⟩
  have hLamHead := (allDefEqs_lam_headed_and_fresh hUses hwf).1
  have hDfSplit : ∀ df, env'.defeqs df → env.defeqs df ∨ df ∈ decl.allDefEqs := by
    intro df hd
    simp only [env', VInductDecl.addInduct, Spec.VEnv.addDefEqList, addInduct_prefix_defeqs] at hd
    exact hd
  have hConstSplit : ∀ c ci, env'.constants c = some ci →
      env.constants c = some ci ∨ c ∈ decl.allDeclaredNames := by
    intro c ci hc
    by_cases hm : c ∈ decl.allDeclaredNames
    · exact Or.inr hm
    · left
      have hEq : env'.constants c = env.constants c := by
        simpa [env'] using addInduct_lookup_old (env := env) (decl := decl) hm
      rwa [hEq] at hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro df us hd hlen hok
    rcases hDfSplit df hd with hd0 | hdNew
    · obtain ⟨h1, h2⟩ := hSyn.pi_inv df us hd0 hlen ((hBudD df us hd0).mp hok)
      exact ⟨fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h1 A B h;
          ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hB⟩,
        fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h2 A B h;
          ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hB⟩⟩
    · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLamHead df hdNew
      exact ⟨fun _ _ h => (by rw [hL] at h; cases h), fun _ _ h => (by rw [hR] at h; cases h)⟩
  · intro df hd
    rcases hDfSplit df hd with hd0 | hdNew
    · exact hSyn.no_sort df hd0
    · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLamHead df hdNew
      exact ⟨fun _ h => (by rw [hL] at h; cases h), fun _ h => (by rw [hR] at h; cases h)⟩
  · intro df hd
    rcases hDfSplit df hd with hd0 | hdNew
    · exact hSyn.no_forallE df hd0
    · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLamHead df hdNew
      exact ⟨fun _ _ h => (by rw [hL] at h; cases h), fun _ _ h => (by rw [hR] at h; cases h)⟩
  · intro df hd
    rcases hDfSplit df hd with hd0 | hdNew
    · exact hSyn.no_app df hd0
    · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLamHead df hdNew
      exact ⟨fun _ _ h => (by rw [hL] at h; cases h), fun _ _ h => (by rw [hR] at h; cases h)⟩
  · intro df us hd hlen hok
    rcases hDfSplit df hd with hd0 | hdNew
    · obtain ⟨h1, h2⟩ := hSyn.const_ty df us hd0 hlen ((hBudD df us hd0).mp hok)
      exact ⟨fun c ls h => let ⟨ci, hc, a, b, d⟩ := h1 c ls h; ⟨ci, hle.1 _ _ hc, a, b, d⟩,
             fun c ls h => let ⟨ci, hc, a, b, d⟩ := h2 c ls h; ⟨ci, hle.1 _ _ hc, a, b, d⟩⟩
    · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLamHead df hdNew
      exact ⟨fun _ _ h => (by rw [hL] at h; cases h), fun _ _ h => (by rw [hR] at h; cases h)⟩
  · intro df us hd hlen hok
    rcases hDfSplit df hd with hd0 | hdNew
    · obtain ⟨h1, h2⟩ := hSyn.lam_ty df us hd0 hlen ((hBudD df us hd0).mp hok)
      exact ⟨fun A b h => let ⟨u, B, a, bu, eq, hA, hb⟩ := h1 A b h;
          ⟨u, B, a, bu, eq, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hb⟩,
        fun A b h => let ⟨u, B, a, bu, eq, hA, hb⟩ := h2 A b h;
          ⟨u, B, a, bu, eq, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hb⟩⟩
    · exact hLamNew df us hdNew hlen hok
  · intro c ci ls1 ls2 U v hc h1 h2 hw1 hw2 heq hok
    rcases hConstSplit c ci hc with hc0 | hNew
    · obtain ⟨u, hBu, hd⟩ := hSyn.const_ty_equiv hc0 h1 h2 hw1 hw2 heq ((hBudC c ci _ hc0).mp hok)
      exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hd⟩
    · exact hTyEquivNew hNew hc h1 h2 hw1 hw2 heq hok

theorem defEqsLamInvCastB_addInduct {InBound : Nat → Prop} {bud bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {decl : VInductDecl}
    (hcl : env.Closed) (hwf : decl.WF env)
    (hBudC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    (hLamNew : ∀ df us, df ∈ decl.allDefEqs → us.length = df.uvars → bud'.okDefEq df us →
      let v0 := fun i => us.getD i 0
      (∀ A b, df.lhs = .lam A b →
        ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
          HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [A] b B) ∧
      (∀ A b, df.rhs = .lam A b →
        ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
          HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [] A (.sort u) ∧
          HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [A] b B)) :
    DefEqsLamInvCastB InBound bud' (decl.addInduct env) oc := by
  have hAmb : AmbientExt bud env bud' (decl.addInduct env) :=
    ⟨VInductDecl.le_addInduct hwf, VInductDecl.closed_addInduct hcl hwf, hBudC, hBudD⟩
  intro df us hd hlen hok
  simp only [VInductDecl.addInduct, Spec.VEnv.addDefEqList, addInduct_prefix_defeqs] at hd
  rcases hd with hd0 | hdNew
  · obtain ⟨h1, h2⟩ := hLam df us hd0 hlen ((hBudD df us hd0).mp hok)
    exact ⟨fun A b h => let ⟨u, B, bu, hA, hb⟩ := h1 A b h;
        ⟨u, B, bu, isDefEqCastB_mono_ambient hAmb hA, isDefEqCastB_mono_ambient hAmb hb⟩,
      fun A b h => let ⟨u, B, bu, hA, hb⟩ := h2 A b h;
        ⟨u, B, bu, isDefEqCastB_mono_ambient hAmb hA, isDefEqCastB_mono_ambient hAmb hb⟩⟩
  · have hN := hLamNew df us hdNew hlen hok
    exact ⟨fun A b h => let ⟨u, B, _, bu, _, hA, hb⟩ := hN.1 A b h;
        ⟨u, B, bu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
      fun A b h => let ⟨u, B, _, bu, _, hA, hb⟩ := hN.2 A b h;
        ⟨u, B, bu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩

/-! ## 3. Clean Inductive Plug-In Hook (`InductPluginSpec` & `gEnvIndState_addCustomInduct`) -/

/-- Minimal, composable inductive extension plug-in contract for ANY `decl : VInductDecl`
(used by BOTH Phase-1 non-recursive inductives in `UnivGEnvIndInduct` AND general recursive W-type
inductives from `SF-E6-GEnvRecInd`!). -/
structure InductPluginSpec {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud bud' : VBudget) (env : Spec.VEnv) (decl : VInductDecl) : Prop where
  wf : decl.WF env
  no_quot : vNameQuot ∉ decl.allDeclaredNames
  old_const : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us)
  old_defeq : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us)
  lam_new : ∀ df us, df ∈ decl.allDefEqs → us.length = df.uvars → bud'.okDefEq df us →
    let v0 := fun i => us.getD i 0
    (∀ A b, df.lhs = .lam A b →
      ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
        HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [A] b B) ∧
    (∀ A b, df.rhs = .lam A b →
      ∃ u B, u.WF df.uvars ∧ InBound (u.eval v0) ∧ df.type = .forallE A B ∧
        HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound bud' (decl.addInduct env) df.uvars v0 [A] b B)
  ty_equiv_new : ∀ {c ci ls1 ls2 U v},
    c ∈ decl.allDeclaredNames →
    (decl.addInduct env).constants c = some ci →
    ls1.length = ci.uvars → ls2.length = ci.uvars →
    (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
    VLevel.ListEquiv ls1 ls2 →
    bud'.okConst c (ls1.map (VLevel.eval v)) →
    ∃ u, InBound (u.eval v) ∧
      IsDefEqB InBound bud' (decl.addInduct env) U v []
        (ci.type.instL ls1) (ci.type.instL ls2) (.sort u)
  sem_extend : ∀ (budA : VBudget) (envA : Spec.VEnv),
    AmbientExt bud' (decl.addInduct env) budA envA →
    ∀ (U : Nat) (v : Nat → Nat), (∀ i < U, 1 ≤ v i) →
    ∀ (M : VName → List VLevel → H.Val),
      GEnvModelOn H budA envA env U v M →
      GTagSpec H budA envA env U v M →
      ∃ M',
        (∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls) ∧
        (∀ {c : VName} {ls1 ls2 : List VLevel},
          (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
          M' c ls1 = M' c ls2) ∧
        (∀ {c ci ls}, c ∈ decl.allDeclaredNames →
          (decl.addInduct env).constants c = some ci →
          ls.length = ci.uvars → (∀ l ∈ ls, l.WF U) →
          budA.okConst c (ls.map (VLevel.eval v)) →
          (∃ u, u.WF U ∧ InBound (u.eval v) ∧
            H.mem (gEval H budA envA U v M' [] (ci.type.instL ls)) (gSortCar H budA envA U v u)) ∧
          GTypeSem H budA envA U v M' [] (ci.type.instL ls) ∧
          H.mem (M' c ls)
            (gEffCar H budA envA U v (gEval H budA envA U v M' [] (ci.type.instL ls))) ∧
          (∀ Δ, gSpineSyn H budA envA U v M' [] (ci.type.instL ls) Δ []) ∧
          (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (ci.type.instL ls))
            (M' c ls) Δ (.const c ls))) ∧
        (∀ {df ls}, df ∈ decl.allDefEqs →
          ls.length = df.uvars → (∀ l ∈ ls, l.WF U) →
          budA.okDefEq df (ls.map (VLevel.eval v)) →
          gEval H budA envA U v M' [] (df.lhs.instL ls) =
            gEval H budA envA U v M' [] (df.rhs.instL ls) ∧
          (∃ u, u.WF U ∧ InBound (u.eval v) ∧
            H.mem (gEval H budA envA U v M' [] (df.type.instL ls)) (gSortCar H budA envA U v u)) ∧
          GTypeSem H budA envA U v M' [] (df.type.instL ls) ∧
          H.mem (gEval H budA envA U v M' [] (df.lhs.instL ls))
            (gEffCar H budA envA U v (gEval H budA envA U v M' [] (df.type.instL ls))) ∧
          (∀ l, l.WF U → InBound (l.eval v) →
            H.mem (gEval H budA envA U v M' [] (df.lhs.instL ls)) (gSortCar H budA envA U v l) →
            GTypeSem H budA envA U v M' [] (df.lhs.instL ls) ∧
            GTypeSem H budA envA U v M' [] (df.rhs.instL ls)) ∧
          (∀ A B, df.lhs.instL ls = .forallE A B →
            ∀ Δ, gSpineSyn H budA envA U v M' [] (df.lhs.instL ls) Δ []) ∧
          (∀ A B, df.rhs.instL ls = .forallE A B →
            ∀ Δ, gSpineSyn H budA envA U v M' [] (df.rhs.instL ls) Δ []) ∧
          (∀ Δ, gSpineSyn H budA envA U v M' [] (df.type.instL ls) Δ []) ∧
          (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (df.type.instL ls))
            (gEval H budA envA U v M' [] (df.lhs.instL ls)) Δ (df.lhs.instL ls)) ∧
          (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] (df.type.instL ls))
            (gEval H budA envA U v M' [] (df.rhs.instL ls)) Δ (df.rhs.instL ls))) ∧
        (∀ {decl' : VInductDecl} {d : Nat} {hd : d < decl'.types.length} {ls : List VLevel}
            {argVals : List H.Val} {w : VLevel},
          (decl'.types[d]'hd).name ∈ decl.allDeclaredNames →
          (decl.addInduct env).constants (decl'.types[d]'hd).name =
            some ⟨decl'.uvars, decl'.indTypeExpr (decl'.types[d]'hd)⟩ →
          w.WF U → InBound (w.eval v) →
          H.mem (gApps H (M' (decl'.types[d]'hd).name ls) argVals) (gSortCar H budA envA U v w) →
          H.fst (gTag H (gApps H (M' (decl'.types[d]'hd).name ls) argVals)) ≠ H.natVal 0 ∧
          H.fst (gTag H (gApps H (M' (decl'.types[d]'hd).name ls) argVals)) ≠ H.natVal 1) ∧
        (∀ {decl' : VInductDecl} {d : Nat} {hd : d < decl'.types.length}
            {us1 us2 : List VLevel} {args1 args2 : List H.Val} {w1 w2 : VLevel},
          (decl'.types[d]'hd).name ∈ decl.allDeclaredNames →
          (decl.addInduct env).constants (decl'.types[d]'hd).name =
            some ⟨decl'.uvars, decl'.indTypeExpr (decl'.types[d]'hd)⟩ →
          (∀ l ∈ us1, l.WF U) → (∀ l ∈ us2, l.WF U) →
          w1.WF U → InBound (w1.eval v) → w2.WF U → InBound (w2.eval v) →
          H.mem (gApps H (M' (decl'.types[d]'hd).name us1) args1) (gSortCar H budA envA U v w1) →
          H.mem (gApps H (M' (decl'.types[d]'hd).name us2) args2) (gSortCar H budA envA U v w2) →
          (ha1 : args1.length = decl'.numParams + (decl'.types[d]'hd).indices.length) →
          (ha2 : args2.length = decl'.numParams + (decl'.types[d]'hd).indices.length) →
          gApps H (M' (decl'.types[d]'hd).name us1) args1 =
            gApps H (M' (decl'.types[d]'hd).name us2) args2 →
          VLevel.ListEquiv us1 us2 ∧
          (∀ (k : Nat) (hk1 : k < args1.length) (hk2 : k < args2.length),
            let tele := decl'.params ++ (decl'.types[d]'hd).indices
            let hkT : k < tele.length := by
              simp only [tele, List.length_append]; change k < decl'.numParams + _; omega
            let T1k := gEval H budA envA U v M' (args1.take k).reverse ((tele[k]'hkT).instL us1)
            let T2k := gEval H budA envA U v M' (args2.take k).reverse ((tele[k]'hkT).instL us2)
            gEffRel H budA envA U v T1k (args1[k]'hk1) =
              gEffRel H budA envA U v T2k (args2[k]'hk2)))

/-- **General Custom Inductive Plug-In Combinator (`gEnvIndState_addCustomInduct`)**:
extends ANY `GEnvIndState H bud env` by ANY inductive declaration `decl` accompanied by an
`InductPluginSpec H bud bud' env decl` (direct plug-in hook for `SF-E6-GEnvRecInd`'s recursive
W-type inductives AND all Phase-1 non-recursive inductives!). -/
theorem gEnvIndState_addCustomInduct {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} {decl : VInductDecl}
    (S : GEnvIndState H bud env) (P : InductPluginSpec H bud bud' env decl) :
    GEnvIndState H bud' (decl.addInduct env) := by
  let env' := decl.addInduct env
  have hle : env.LE env' := VInductDecl.le_addInduct P.wf
  have hCl' : env'.Closed := VInductDecl.closed_addInduct S.closed P.wf
  have hUses' : EnvUsesOnlyDeclared env' := envUsesOnlyDeclared_addInduct S.uses_only P.wf
  have hSyn' := defEqsSynInvB_addInduct S.closed S.uses_only P.wf P.old_const P.old_defeq S.syn_inv
    P.lam_new P.ty_equiv_new
  have hLam' := defEqsLamInvCastB_addInduct S.closed P.wf P.old_const P.old_defeq S.lam_inv_cast
    P.lam_new
  have hConstSplit : ∀ c ci, env'.constants c = some ci →
      env.constants c = some ci ∨ c ∈ decl.allDeclaredNames := by
    intro c ci hc
    by_cases hm : c ∈ decl.allDeclaredNames
    · exact Or.inr hm
    · left
      have hEq : env'.constants c = env.constants c := by
        simpa [env'] using addInduct_lookup_old (env := env) (decl := decl) hm
      rwa [hEq] at hc
  refine ⟨hCl', hUses', hSyn', hLam', ?_⟩
  intro budA envA hAmb1A U v hvPos
  have hAmb0A : AmbientExt bud env budA envA :=
    AmbientExt.trans hle P.old_const P.old_defeq hAmb1A
  obtain ⟨M, hM, hTag⟩ := S.ambient_model budA envA hAmb0A U v hvPos
  obtain ⟨M', hAgree, hConM', hNewC, hNewD, hHeadNew, hInjNew⟩ :=
    P.sem_extend budA envA hAmb1A U v hvPos M hM hTag
  have hM0' := hM.update_fresh S.uses_only hAgree
  have hTag0' := hTag.update_fresh H S.uses_only hAgree hConM'
  refine ⟨M', ⟨fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq, ?_, ?_⟩,
    ⟨hConM', ?_, ?_, ?_⟩⟩
  · intro c ci ls hc hlen hwf hok
    rcases hConstSplit c ci hc with hc0 | hNew
    · exact hM0'.const_ok hc0 hlen hwf hok
    · exact hNewC hNew hc hlen hwf hok
  · intro df ls hd hlen hwf hok
    simp only [VInductDecl.addInduct, Spec.VEnv.addDefEqList, addInduct_prefix_defeqs] at hd
    rcases hd with hd0 | hdNew
    · exact hM0'.defeq_ok hd0 hlen hwf hok
    · exact hNewD hdNew hlen hwf hok
  · intro decl' d hd ls argVals w hc hww hBw hmem
    rcases hConstSplit _ _ hc with hc0 | hNew
    · exact hTag0'.ind_head_ne hc0 hww hBw hmem
    · exact hHeadNew hNew hc hww hBw hmem
  · intro u αv rv hc hwu hBu hα hr
    rcases hConstSplit vNameQuot ⟨1, vQuotType⟩ hc with hc0 | hNew
    · exact hTag0'.quot_tag hc0 hwu hBu hα hr
    · exact False.elim (P.no_quot hNew)
  · intro decl' d hd us1 us2 args1 args2 w1 w2 hc hw1 hw2 hww1 hBw1 hww2 hBw2 hm1 hm2 ha1 ha2 hEv
    rcases hConstSplit _ _ hc with hc0 | hNew
    · exact hTag0'.ind_inj_sem hc0 hw1 hw2 hww1 hBw1 hww2 hBw2 hm1 hm2 ha1 ha2 hEv
    · exact hInjNew hNew hc hw1 hw2 hww1 hBw1 hww2 hBw2 hm1 hm2 ha1 ha2 hEv

/-! ## 4. General Glued `Eq.{u}` Combinators (for `InductPluginSpec` on `vEqDecl`) -/

@[expose] def vEqReflTy : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.bvar 0) (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]))

section EqCombinatorsSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)
variable (budA : VBudget) (envA : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Syntactic type set for `Eq.{u} α a b : Prop`. -/
@[expose] def gEqSyn (u : VLevel) (αv av bv : H.Val) : List VExpr → VExpr → Prop :=
  fun Δ T =>
    ∃ u' αe ae be, u.Equiv u' ∧ u'.WF U ∧ decKSet H (gSyn H αv) Δ αe ∧
      gEffRel H budA envA U v αv av Δ ae ∧ gEffRel H budA envA U v αv bv Δ be ∧
      TyEqGen InBound budA envA U v .zero Δ T (VExpr.apps (.const vNameEq [u']) [αe, ae, be])

/-- Glued semantic `Eq.{u} α a b` type in `Prop` with injective `gIndTag`. -/
@[expose] noncomputable def gEqType (u : VLevel) (αv av bv : H.Val) : H.Val :=
  gTaggedNeut H budA envA U v .zero
    (gIndTag H vNameEq [u]
      [decKSet H (gSyn H αv), gEffRel H budA envA U v αv av, gEffRel H budA envA U v αv bv])
    (encKSet H (gEqSyn H budA envA U v u αv av bv))

/-- Semantic value of `Eq.{u}` (guarded by `InBound (u.eval v)` for `ind_inj_sem`). -/
@[expose] noncomputable def gEqVal (u : VLevel) : H.Val :=
  @ite _ (InBound (u.eval v)) (Classical.propDecidable _)
    (gLam H budA envA U v (gSort H budA envA U v u) fun αv =>
      gLam H budA envA U v αv fun av =>
        gLam H budA envA U v αv fun bv => gEqType H budA envA U v u αv av bv)
    H.empty

/-- Semantic value of `Eq.refl.{u}` (returns `H.empty`, the unique `Prop` inhabitant). -/
@[expose] noncomputable def gEqReflVal (u : VLevel) : H.Val :=
  gLam H budA envA U v (gSort H budA envA U v u) fun αv => gLam H budA envA U v αv fun _ => H.empty

theorem gEqSyn_congr_lvl {u1 u2 : VLevel} (hu : u1.Equiv u2) (αv av bv : H.Val) :
    gEqSyn H budA envA U v u1 αv av bv = gEqSyn H budA envA U v u2 αv av bv := by
  funext Δ T; apply propext; constructor
  · rintro ⟨u', αe, ae, be, h1, hw, hα, ha, hb, hT⟩
    exact ⟨u', αe, ae, be, VLevel.equiv_trans (VLevel.equiv_symm hu) h1, hw, hα, ha, hb, hT⟩
  · rintro ⟨u', αe, ae, be, h1, hw, hα, ha, hb, hT⟩
    exact ⟨u', αe, ae, be, VLevel.equiv_trans hu h1, hw, hα, ha, hb, hT⟩

theorem gEqVal_congr_lvl {u1 u2 : VLevel} (hw1 : u1.WF U) (hw2 : u2.WF U)
    (hu : u1.Equiv u2) : gEqVal H budA envA U v u1 = gEqVal H budA envA U v u2 := by
  unfold gEqVal; have hev : u1.eval v = u2.eval v := hu v
  by_cases hB : InBound (u1.eval v)
  · rw [ite_eq_left hB, ite_eq_left (hev ▸ hB), gSort_congr_lvl_uncond H budA envA U v hw1 hw2 hu]
    refine gLam_congr H budA envA U v fun αv _ => gLam_congr H budA envA U v fun av _ =>
      gLam_congr H budA envA U v fun bv _ => ?_
    unfold gEqType
    rw [gIndTag_congr_lvl H (.cons hu .nil), gEqSyn_congr_lvl H budA envA U v hu]
  · rw [ite_eq_right hB, ite_eq_right (hev ▸ hB)]

theorem gEqVal_apps_mem_inv {u w : VLevel} {args : List H.Val}
    (hm : H.mem (gApps H (gEqVal H budA envA U v u) args) (gSortCar H budA envA U v w)) :
    ∃ αv av bv, args = [αv, av, bv] ∧ InBound (u.eval v) ∧
      H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u)) ∧
      gApps H (gEqVal H budA envA U v u) args = gEqType H budA envA U v u αv av bv := by
  unfold gEqVal at hm ⊢
  by_cases hBu : InBound (u.eval v)
  · rw [ite_eq_left hBu] at hm ⊢
    rcases args with _ | ⟨αv, _ | ⟨av, _ | ⟨bv, _ | ⟨_, _⟩⟩⟩⟩
    · exact False.elim (gLam_not_mem_gSortCar H _ _ _ _ _ _ _ hm)
    · by_cases hα : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u))
      · simp only [gApps_cons, gApps_nil, gApp_gLam H budA envA U v hα] at hm
        exact False.elim (gLam_not_mem_gSortCar H _ _ _ _ _ _ _ hm)
      · simp only [gApps_cons, gApps_nil, gApp_gLam_not_mem H budA envA U v hα] at hm
        exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)
    · by_cases hα : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u))
      · by_cases ha : H.mem av (gEffCar H budA envA U v αv)
        · simp only [gApps_cons, gApps_nil, gApp_gLam H budA envA U v hα,
            gApp_gLam H budA envA U v ha] at hm
          exact False.elim (gLam_not_mem_gSortCar H _ _ _ _ _ _ _ hm)
        · simp only [gApps_cons, gApps_nil, gApp_gLam H budA envA U v hα,
            gApp_gLam_not_mem H budA envA U v ha] at hm
          exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)
      · simp only [gApps_cons, gApps_nil, gApp_gLam_not_mem H budA envA U v hα, gApp_empty] at hm
        exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)
    · by_cases hα : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u))
      · by_cases ha : H.mem av (gEffCar H budA envA U v αv)
        · by_cases hb : H.mem bv (gEffCar H budA envA U v αv)
          · exact ⟨αv, av, bv, rfl, hBu, hα, by
              simp only [gApps_cons, gApps_nil, gApp_gLam H budA envA U v hα,
                gApp_gLam H budA envA U v ha, gApp_gLam H budA envA U v hb]⟩
          · simp only [gApps_cons, gApps_nil, gApp_gLam H budA envA U v hα,
              gApp_gLam H budA envA U v ha, gApp_gLam_not_mem H budA envA U v hb] at hm
            exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)
        · simp only [gApps_cons, gApps_nil, gApp_gLam H budA envA U v hα,
            gApp_gLam_not_mem H budA envA U v ha, gApp_empty] at hm
          exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)
      · simp only [gApps_cons, gApps_nil, gApp_gLam_not_mem H budA envA U v hα, gApp_empty] at hm
        exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)
    · exfalso
      by_cases hα : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u))
      · by_cases ha : H.mem av (gEffCar H budA envA U v αv)
        · by_cases hb : H.mem bv (gEffCar H budA envA U v αv)
          · simp only [gApps_cons, gApp_gLam H budA envA U v hα, gApp_gLam H budA envA U v ha,
              gApp_gLam H budA envA U v hb, gEqType, gTaggedNeut, VLevel.eval, ↓reduceIte,
              gApp_gType, gApps_empty] at hm
            exact not_mem_empty_gSortCar H _ _ _ _ _ hm
          · simp only [gApps_cons, gApp_gLam H budA envA U v hα, gApp_gLam H budA envA U v ha,
              gApp_gLam_not_mem H budA envA U v hb, gApp_empty, gApps_empty] at hm
            exact not_mem_empty_gSortCar H _ _ _ _ _ hm
        · simp only [gApps_cons, gApp_gLam H budA envA U v hα,
            gApp_gLam_not_mem H budA envA U v ha, gApp_empty, gApps_empty] at hm
          exact not_mem_empty_gSortCar H _ _ _ _ _ hm
      · simp only [gApps_cons, gApp_gLam_not_mem H budA envA U v hα, gApp_empty, gApps_empty] at hm
        exact not_mem_empty_gSortCar H _ _ _ _ _ hm
  · rw [ite_eq_right hBu, gApps_empty] at hm
    exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)

theorem gEqType_mem_gSortCar (hclA : envA.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEqA : envA.constants vNameEq = some ⟨1, vEqType⟩)
    {u : VLevel} (_hwu : u.WF U) (hBs : InBound (u.eval v + 1))
    (hokEqA : budA.okConst vNameEq [u.eval v])
    {αv av bv : H.Val} (hαv : H.mem αv (gSortCar H budA envA U v u))
    (hav : H.mem av (gEffCar H budA envA U v αv))
    (hbv : H.mem bv (gEffCar H budA envA U v αv)) :
    H.mem (gEqType H budA envA U v u αv av bv) (gSortCar H budA envA U v .zero) := by
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hTySyn : IsTySyn InBound budA envA U v .zero
      (decKSet H (encKSet H (gEqSyn H budA envA U v u αv av bv))) := by
    have hiff : ∀ Δ T, decKSet H (encKSet H (gEqSyn H budA envA U v u αv av bv)) Δ T ↔
        gEqSyn H budA envA U v u αv av bv Δ T := fun Δ T => decKSet_encKSet H _ Δ T
    obtain ⟨_, _, _, synα, _, _, _, _, hαeq, _, _, hTyα, _⟩ :=
      mem_gSortCar_isGTypeAt H budA envA U v hαv
    have hTmA := isTmSyn_of_gEffRel H hBu hαv hav
    have hTmB := isTmSyn_of_gEffRel H hBu hαv hbv
    refine ⟨fun Δ T h => by
        obtain ⟨_, _, _, _, _, _, _, _, _, hT⟩ := (hiff Δ T).mp h; exact hT.refl_l,
      fun Δ pre T h => by
        obtain ⟨u', αe, ae, be, hu', hwu', hαe, hae, hbe, hT⟩ := (hiff Δ T).mp h
        refine (hiff _ _).mpr ⟨u', αe.liftN pre.length 0, ae.liftN pre.length 0,
          be.liftN pre.length 0, hu', hwu', ?_, hTmA.2.1 Δ pre ae hae, hTmB.2.1 Δ pre be hbe, ?_⟩
        · rw [hαeq, gSyn_gType] at hαe ⊢; exact hTyα.2.1 Δ pre αe hαe
        · simpa [VExpr.apps, VExpr.liftN] using hT.weakenN (pre := pre) hclA,
      fun Δ1 Δ2 T hcc h => by
        obtain ⟨u', αe, ae, be, hu', hwu', hαe, hae, hbe, hT⟩ := (hiff Δ1 T).mp h
        refine (hiff _ _).mpr ⟨u', αe, ae, be, hu', hwu', ?_, hTmA.2.2.1 Δ1 Δ2 ae hcc hae,
          hTmB.2.2.1 Δ1 Δ2 be hcc hbe, hT.ctxConvB hclA hcc⟩
        · rw [hαeq, gSyn_gType] at hαe ⊢; exact hTyα.2.2.1 Δ1 Δ2 αe hcc hαe,
      fun Δ T1 T2 h1 h2 => by
        obtain ⟨u1, α1, a1, b1, hu1, hwu1, hα1, ha1, hb1, hT1⟩ := (hiff Δ T1).mp h1
        obtain ⟨u2, α2, a2, b2, hu2, hwu2, hα2, ha2, hb2, hT2⟩ := (hiff Δ T2).mp h2
        have hok1 : budA.okConst vNameEq [u1.eval v] := by rw [← hu1 v]; exact hokEqA
        have hEqC : IsDefEqB InBound budA envA U v Δ (.const vNameEq [u1]) (.const vNameEq [u2])
            (vEqType.instL [u1]) :=
          .constDF hcEqA rfl rfl (by simp [hwu1]) (by simp [hwu2])
            (.cons (VLevel.equiv_trans (VLevel.equiv_symm hu1) hu2) .nil)
            (by simpa only [List.map_cons, List.map_nil] using hok1)
        have hα12 : IsDefEqB InBound budA envA U v Δ α1 α2 (.sort u1) := by
          rw [hαeq, gSyn_gType] at hα1 hα2
          exact ((hTyα.2.2.2.1 Δ α1 α2 hα1 hα2).congr_lvl hu1).to_isDefEqB hwu1
            (by rw [← hu1 v]; exact hBs)
        have h1' := IsDefEqB.appDF hEqC hα12
        have h2' := IsDefEqB.appDF (by
          simpa [vEqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN, VExpr.liftN_zero]
            using h1') (hTmA.2.2.2.1 Δ a1 a2 ha1 ha2 α1 hα1)
        have h3' := IsDefEqB.appDF (by
          simpa [VExpr.inst, VExpr.liftN_zero, VExpr.inst_liftN] using h2')
          (hTmB.2.2.2.1 Δ b1 b2 hb1 hb2 α1 hα1)
        exact .trans hT1 (.trans (.base ⟨.zero, trivial, VLevel.equiv_refl _,
          by simpa [VExpr.apps, VExpr.inst] using h3'⟩) hT2.symm),
      fun Δ T1 T2 h1 h12 => by
        obtain ⟨u', αe, ae, be, hu', hwu', hαe, hae, hbe, hT⟩ := (hiff Δ T1).mp h1
        exact (hiff _ _).mpr ⟨u', αe, ae, be, hu', hwu', hαe, hae, hbe, .trans h12.symm hT⟩⟩
  exact gTaggedNeut_mem_gSortCar H budA envA U v hclA hvPos trivial H.inBound_zero
    (gIndTag_mem_U1 H _ _ _) (fun _ => gIndTag_mem_gTagPool0 H _ _ _)
    (encKSet_mem_powerset H _) hTySyn

theorem gEq_const_ok {M' : VName → List VLevel → H.Val}
    (hclA : envA.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEqA : envA.constants vNameEq = some ⟨1, vEqType⟩)
    {u : VLevel} (hwu : u.WF U) (hBs : InBound (u.eval v + 1))
    (hokEqA : budA.okConst vNameEq [u.eval v]) :
    let tyL := vEqType.instL [u]
    (∃ u0, u0.WF U ∧ InBound (u0.eval v) ∧
      H.mem (gEval H budA envA U v M' [] tyL) (gSortCar H budA envA U v u0)) ∧
    GTypeSem H budA envA U v M' [] tyL ∧
    H.mem (gEqVal H budA envA U v u)
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] tyL)) ∧
    (∀ Δ, gSpineSyn H budA envA U v M' [] tyL Δ []) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] tyL)
      (gEqVal H budA envA U v u) Δ (.const vNameEq [u])) := by
  intro tyL
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
  let l2 : VLevel := .imax u (.succ .zero)
  let l3 : VLevel := .imax u l2
  let l4 : VLevel := .imax (.succ u) l3
  have hB2 : InBound (l2.eval v) := inBound_imax H hBu hB1
  have hB3 : InBound (l3.eval v) := inBound_imax H hBu hB2
  have hB4 : InBound (l4.eval v) := inBound_imax H (u := .succ u) hBs hB3
  have hMemS0 := (isGTypeAt_gSort H budA envA U v hclA hvPos hwu hBs).2
  have hMemP0 := (isGTypeAt_gSort H budA envA U v hclA hvPos (l := .zero) trivial hB1).2
  have hF2 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      H.mem (gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero)
        (gSortCar H budA envA U v l2) := fun αv hαv =>
    (gPi_mem_gSortCar_imax H budA envA U v hclA hvPos (u := u) (w := .succ .zero)
      hwu trivial hBu hB1 hαv (fun _ _ => hMemP0)).2
  have hF1 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      H.mem (gPi H budA envA U v αv fun _ =>
        gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero)
        (gSortCar H budA envA U v l3) := fun αv hαv =>
    (gPi_mem_gSortCar_imax H budA envA U v hclA hvPos (u := u) (w := l2)
      hwu ⟨hwu, trivial⟩ hBu hB2 hαv (fun _ _ => hF2 αv hαv)).2
  have hTop : H.mem (gPi H budA envA U v (gSort H budA envA U v u) fun αv =>
      gPi H budA envA U v αv fun _ => gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero)
      (gSortCar H budA envA U v l4) :=
    (gPi_mem_gSortCar_imax H budA envA U v hclA hvPos (u := .succ u) (w := l3)
      hwu ⟨hwu, ⟨hwu, trivial⟩⟩ hBs hB3 hMemS0
      (fun αv hαv => hF1 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))).2
  have hEv : gEval H budA envA U v M' [] tyL =
      gPi H budA envA U v (gSort H budA envA U v u) fun αv =>
        gPi H budA envA U v αv fun _ =>
          gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero := by
    simp [tyL, vEqType, VExpr.instL, VLevel.inst, gEval]
  have hEqB : HasTypeB InBound VBudget.empty Spec.VEnv.empty U v [] tyL (.sort l4) :=
    .forallEDF (u := .succ u) (w := l3) hBs hB3 (.sortDF hwu hwu (VLevel.equiv_refl _) hBs)
      (.forallEDF (u := u) (w := l2) hBu hB2 (.bvar .zero)
        (.forallEDF (u := u) (w := .succ .zero) hBu hB1 (.bvar (.succ .zero))
          (.sortDF trivial trivial (VLevel.equiv_refl _) hB1)))
  have hclT : tyL.ClosedN 0 := by simp [tyL, vEqType, VExpr.instL, VExpr.ClosedN]
  have hAmb0 : AmbientExt VBudget.empty Spec.VEnv.empty budA envA :=
    ⟨⟨(fun _ _ hc => nomatch hc), (fun _ hd => False.elim hd)⟩, hclA,
     (fun _ _ _ hc => nomatch hc), (fun _ _ hd => False.elim hd)⟩
  have hM0 : GEnvModelOn H budA envA Spec.VEnv.empty U v M' :=
    ⟨(fun hc => nomatch hc), (fun hc => nomatch hc), (fun hd => False.elim hd)⟩
  obtain ⟨hSort, hGT, hSp⟩ := const_ty_ok_of_hasTypeB_on H hAmb0 hvPos hM0 hclT (uT := l4)
    ⟨hwu, ⟨hwu, ⟨hwu, trivial⟩⟩⟩ hB4 hEqB
  have hLam2 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      ∀ av, H.mem av (gEffCar H budA envA U v αv) →
      H.mem (gLam H budA envA U v αv fun bv => gEqType H budA envA U v u αv av bv)
        (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero)) :=
    fun αv hαv av hav => gLam_mem_gPi H budA envA U v hclA hvPos (u := u) (w := .succ .zero)
      hwu trivial hBu hB1 hαv (fun _ _ => hMemP0) fun bv hbv => by
        rw [gEffCar_gSort H budA envA U v (l := .zero) trivial H.inBound_zero]
        exact gEqType_mem_gSortCar H budA envA U v hclA hvPos hcEqA hwu hBs hokEqA hαv hav hbv
  have hLam1 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      H.mem (gLam H budA envA U v αv fun av =>
        gLam H budA envA U v αv fun bv => gEqType H budA envA U v u αv av bv)
        (gEffCar H budA envA U v (gPi H budA envA U v αv fun _ =>
          gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero)) := fun αv hαv =>
    gLam_mem_gPi H budA envA U v hclA hvPos (u := u) (w := l2) hwu ⟨hwu, trivial⟩ hBu hB2 hαv
      (fun _ _ => hF2 αv hαv) (fun av hav => hLam2 αv hαv av hav)
  have hMemV : H.mem (gEqVal H budA envA U v u)
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] tyL)) := by
    rw [hEv]; unfold gEqVal; rw [ite_eq_left hBu]
    exact gLam_mem_gPi H budA envA U v hclA hvPos (u := .succ u) (w := l3) hwu
      ⟨hwu, ⟨hwu, trivial⟩⟩ hBs hB3 hMemS0
      (fun αv hαv => hF1 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
      (fun αv hαv => hLam1 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
  have hMemLam0 : H.mem (gLam H budA envA U v (gSort H budA envA U v u) fun αv =>
      gLam H budA envA U v αv fun av =>
        gLam H budA envA U v αv fun bv => gEqType H budA envA U v u αv av bv)
      (gEffCar H budA envA U v (gPi H budA envA U v (gSort H budA envA U v u) fun αv =>
        gPi H budA envA U v αv fun _ =>
          gPi H budA envA U v αv fun _ => gSort H budA envA U v .zero)) := by
    have h := hMemV; rw [hEv] at h; unfold gEqVal at h; rwa [ite_eq_left hBu] at h
  refine ⟨hSort, hGT, hMemV, hSp, fun Δ => ?_⟩
  rw [hEv]; unfold gEqVal; rw [ite_eq_left hBu]
  have hTy0 : ∃ E, decKSet H (gSyn H (gEval H budA envA U v M' [] tyL)) Δ E ∧
      HasTypeB InBound budA envA U v Δ (.const vNameEq [u]) E := by
    have hS0 := (hSp Δ).1 (isGType_of_mem_gSortCar H budA envA U v hB4 (hEv ▸ hTop))
    change decKSet H (gSyn H (gEval H budA envA U v M' [] tyL)) Δ (vExprInstSub [] 0 tyL) at hS0
    rw [instSub_closed hclT] at hS0
    exact ⟨tyL, hS0, .constDF hcEqA rfl rfl (by simp [hwu]) (by simp [hwu])
      (VLevel.listEquiv_refl _) hokEqA⟩
  rw [hEv, gSyn_gPi] at hTy0
  refine gEffRel_gPi_intro H budA envA U v hclA hvPos (u := .succ u) (w := l3)
    hwu ⟨hwu, ⟨hwu, trivial⟩⟩ hBs hB3 hMemS0
    (fun αv hαv => hF1 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
    hMemLam0 hTy0 ?_
  intro p1 Δ1 αv αe hcc1 hαv hRelα
  have hαv' : H.mem αv (gSortCar H budA envA U v u) := by
    rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv
  rw [gEffRel_gSort H budA envA U v hwu hBu hαv'] at hRelα
  have hTy1 := gPi_app_hasType_of_syn H hclA hvPos (u := .succ u) (w := l3)
    hwu ⟨hwu, ⟨hwu, trivial⟩⟩ hBs hB3 hMemS0
    (fun x hx => hF1 x (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hx))
    hTy0 hcc1 hαv (by rw [gEffRel_gSort H budA envA U v hwu hBu hαv']; exact hRelα)
  rw [gSyn_gPi] at hTy1; rw [gApp_gLam H budA envA U v hαv]
  refine gEffRel_gPi_intro H budA envA U v hclA hvPos (u := u) (w := l2) hwu ⟨hwu, trivial⟩
    hBu hB2 hαv' (fun _ _ => hF2 αv hαv') (hLam1 αv hαv') hTy1 ?_
  intro p2 Δ2 av ae hcc2 hav hRela
  have hTy2 := gPi_app_hasType_of_syn H hclA hvPos (u := u) (w := l2) hwu ⟨hwu, trivial⟩
    hBu hB2 hαv' (fun _ _ => hF2 αv hαv') hTy1 hcc2 hav hRela
  rw [gSyn_gPi] at hTy2; rw [gApp_gLam H budA envA U v hav]
  refine gEffRel_gPi_intro H budA envA U v hclA hvPos (u := u) (w := .succ .zero) hwu trivial
    hBu hB1 hαv' (fun _ _ => hMemP0) (hLam2 αv hαv' av hav) hTy2 ?_
  intro p3 Δ3 bv be hcc3 hbv hRelb
  have hTy3 := gPi_app_hasType_of_syn H hclA hvPos (u := u) (w := .succ .zero) hwu trivial
    hBu hB1 hαv' (fun _ _ => hMemP0) hTy2 hcc3 hbv hRelb
  rw [gApp_gLam H budA envA U v hbv,
    gEffRel_gSort H budA envA U v (l := .zero) trivial H.inBound_zero
      (gEqType_mem_gSortCar H budA envA U v hclA hvPos hcEqA hwu hBs hokEqA hαv' hav hbv),
    gEqType, gSyn_gTaggedNeut, decKSet_encKSet]
  obtain ⟨E3, hE3Syn, hApp3⟩ := hTy3
  have hExprEq : VExpr.app (((((VExpr.const vNameEq [u]).liftN p1.length 0).app αe).liftN
      p2.length 0).app ae |>.liftN p3.length 0) be =
      VExpr.apps (.const vNameEq [u])
        [(αe.liftN p2.length 0).liftN p3.length 0, ae.liftN p3.length 0, be] := by
    simp [VExpr.apps, VExpr.liftN]
  rw [hExprEq] at hApp3 ⊢
  unfold gSort at hE3Syn; dsimp only at hE3Syn; rw [gSyn_gType, decKSet_encKSet] at hE3Syn
  have hTo0 := gSortSyn_to_tyEqGen InBound budA envA U v (l := .zero) trivial H.inBound_one hE3Syn
  exact ⟨u, _, _, be, VLevel.equiv_refl _, hwu,
    gSyn_weaken_ctxConv H hαv' hcc3 (gSyn_weaken_ctxConv H hαv' hcc2 hRelα),
    gEffRel_weaken_ctxConv H hBu hαv' hav hcc3 hRela, hRelb,
    .base ⟨.zero, trivial, VLevel.equiv_refl _,
      hTo0.transfer_isDefEqB (l := .succ .zero) hB1 hApp3⟩⟩

theorem gEqRefl_const_ok {bud1 : VBudget} {env1 : Spec.VEnv}
    {M' : VName → List VLevel → H.Val}
    (hclA : envA.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcEqA : envA.constants vNameEq = some ⟨1, vEqType⟩)
    (hcReflA : envA.constants vNameEqRefl = some ⟨1, vEqReflTy⟩)
    {u : VLevel} (hwu : u.WF U) (hBs : InBound (u.eval v + 1))
    (hokEqA : budA.okConst vNameEq [u.eval v])
    (hokReflA : budA.okConst vNameEqRefl [u.eval v])
    (hMEq : M' vNameEq [u] = gEqVal H budA envA U v u)
    (hcEq1 : env1.constants vNameEq = some ⟨1, vEqType⟩)
    (hAmb1 : AmbientExt bud1 env1 budA envA)
    (hM1 : GEnvModelOn H budA envA env1 U v M') :
    let tyL := vEqReflTy.instL [u]
    (∃ u0, u0.WF U ∧ InBound (u0.eval v) ∧
      H.mem (gEval H budA envA U v M' [] tyL) (gSortCar H budA envA U v u0)) ∧
    GTypeSem H budA envA U v M' [] tyL ∧
    H.mem (gEqReflVal H budA envA U v u)
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] tyL)) ∧
    (∀ Δ, gSpineSyn H budA envA U v M' [] tyL Δ []) ∧
    (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] tyL)
      (gEqReflVal H budA envA U v u) Δ (.const vNameEqRefl [u])) := by
  intro tyL
  have hBu : InBound (u.eval v) := H.inBound_down (Nat.le_succ _) hBs
  have hB0 : InBound ((VLevel.zero).eval v) := H.inBound_zero
  have hMemS0 := (isGTypeAt_gSort H budA envA U v hclA hvPos hwu hBs).2
  have hokEq1 : bud1.okConst vNameEq [u.eval v] := (hAmb1.const_iff _ _ _ hcEq1).mp hokEqA
  have hTyB : HasTypeB InBound bud1 env1 U v [] tyL (.sort .zero) := by
    have hEqC : HasTypeB InBound bud1 env1 U v [VExpr.bvar 0, .sort u]
        (.const vNameEq [u]) (vEqType.instL [u]) :=
      .constDF hcEq1 rfl rfl (by simp [hwu]) (by simp [hwu]) (VLevel.listEquiv_refl _)
        (by simpa only [List.map_cons, List.map_nil] using hokEq1)
    have hb0 : HasTypeB InBound bud1 env1 U v [VExpr.bvar 0, .sort u] (.bvar 0) (.bvar 1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar .zero : HasTypeB InBound bud1 env1 U v [VExpr.bvar 0, .sort u] (.bvar 0) _)
    have h1 := IsDefEqB.appDF hEqC (.bvar (.succ .zero))
    have h2 := IsDefEqB.appDF (by
      simpa [vEqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN, VExpr.liftN_zero]
        using h1) hb0
    have h3 := IsDefEqB.appDF (by
      simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN] using h2) hb0
    have hBim : InBound ((VLevel.imax u .zero).eval v) := inBound_imax H hBu hB0
    have hF := IsDefEqB.forallEDF (u := .succ u) (w := .imax u .zero) hBs hBim
      (.sortDF hwu hwu (VLevel.equiv_refl _) hBs)
      (.forallEDF (u := u) (w := .zero) hBu hB0 (.bvar .zero)
        (by simpa [HasTypeB, VExpr.apps, VExpr.inst] using h3))
    exact IsDefEqB.defeq (u := .succ (.imax (.succ u) (.imax u .zero))) H.inBound_one
      (.sortDF (l1 := .imax (.succ u) (.imax u .zero)) (l2 := .zero)
        ⟨hwu, ⟨hwu, trivial⟩⟩ trivial (fun _ => rfl) H.inBound_one)
      (by simpa [tyL, vEqReflTy, VExpr.apps, VExpr.instL, VLevel.inst] using hF)
  have hclT : tyL.ClosedN 0 := by simp [tyL, vEqReflTy, VExpr.apps, VExpr.instL, VExpr.ClosedN]
  obtain ⟨hSort, hGT, hSp⟩ := const_ty_ok_of_hasTypeB_on H hAmb1 hvPos hM1 hclT (uT := .zero)
    trivial hB0 hTyB
  have hEv : gEval H budA envA U v M' [] tyL =
      gPi H budA envA U v (gSort H budA envA U v u) fun αv =>
        gPi H budA envA U v αv fun av => gEqType H budA envA U v u αv av av := by
    simp only [tyL, vEqReflTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      List.map_cons, List.map_nil, VLevel.inst, List.getD_cons_zero, List.getD_cons_succ,
      gEval, hMEq]
    refine gPi_congr H budA envA U v fun αv hαv => gPi_congr H budA envA U v fun av hav => ?_
    have hαv' : H.mem αv (gEffCar H budA envA U v (gSort H budA envA U v u)) := hαv
    have hav' : H.mem av (gEffCar H budA envA U v αv) := hav
    unfold gEqVal; rw [ite_eq_left hBu, gApp_gLam H budA envA U v hαv',
      gApp_gLam H budA envA U v hav', gApp_gLam H budA envA U v hav']
  have hF1 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      H.mem (gPi H budA envA U v αv fun av => gEqType H budA envA U v u αv av av)
        (gSortCar H budA envA U v .zero) := fun αv hαv => by
    have h := (gPi_mem_gSortCar_imax H budA envA U v hclA hvPos (u := u) (w := .zero)
      hwu trivial hBu hB0 hαv (fun av hav => gEqType_mem_gSortCar H budA envA U v hclA hvPos hcEqA
        hwu hBs hokEqA hαv hav hav)).2
    rwa [gSortCar_congr_lvl_uncond H budA envA U v (l1 := .imax u .zero) (l2 := .zero)
      ⟨hwu, trivial⟩ trivial (fun _ => rfl)] at h
  have hTop : H.mem (gPi H budA envA U v (gSort H budA envA U v u) fun αv =>
      gPi H budA envA U v αv fun av => gEqType H budA envA U v u αv av av)
      (gSortCar H budA envA U v .zero) := by
    have h := (gPi_mem_gSortCar_imax H budA envA U v hclA hvPos (u := .succ u) (w := .zero)
      hwu trivial hBs hB0 hMemS0
      (fun αv hαv => hF1 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))).2
    rwa [gSortCar_congr_lvl_uncond H budA envA U v (l1 := .imax (.succ u) .zero) (l2 := .zero)
      ⟨hwu, trivial⟩ trivial (fun _ => rfl)] at h
  have hLam1 : ∀ αv, H.mem αv (gSortCar H budA envA U v u) →
      H.mem (gLam H budA envA U v αv fun _ => H.empty)
        (gEffCar H budA envA U v
          (gPi H budA envA U v αv fun av => gEqType H budA envA U v u αv av av)) := fun αv hαv =>
    gLam_mem_gPi H budA envA U v hclA hvPos (u := u) (w := .zero) hwu trivial hBu hB0 hαv
      (fun av hav => gEqType_mem_gSortCar H budA envA U v hclA hvPos hcEqA hwu hBs hokEqA
        hαv hav hav)
      (fun av hav => (mem_empty_gEffCar_prop H
        (gEqType_mem_gSortCar H budA envA U v hclA hvPos hcEqA hwu hBs hokEqA hαv hav hav)).2)
  have hMemV : H.mem (gEqReflVal H budA envA U v u)
      (gEffCar H budA envA U v (gEval H budA envA U v M' [] tyL)) := by
    rw [hEv]; unfold gEqReflVal
    exact gLam_mem_gPi H budA envA U v hclA hvPos (u := .succ u) (w := .zero) hwu trivial
      hBs hB0 hMemS0
      (fun αv hαv => hF1 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
      (fun αv hαv => hLam1 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
  refine ⟨hSort, hGT, hMemV, hSp, fun Δ => ?_⟩
  rw [hEv]; unfold gEqReflVal
  have hTy0 : ∃ E, decKSet H (gSyn H (gEval H budA envA U v M' [] tyL)) Δ E ∧
      HasTypeB InBound budA envA U v Δ (.const vNameEqRefl [u]) E := by
    have hS0 := (hSp Δ).1 (isGType_of_mem_gSortCar H budA envA U v (l := .zero) hB0 (hEv ▸ hTop))
    change decKSet H (gSyn H (gEval H budA envA U v M' [] tyL)) Δ (vExprInstSub [] 0 tyL) at hS0
    rw [instSub_closed hclT] at hS0
    exact ⟨tyL, hS0, .constDF hcReflA rfl rfl (by simp [hwu]) (by simp [hwu])
      (VLevel.listEquiv_refl _) hokReflA⟩
  rw [hEv, gSyn_gPi] at hTy0
  refine gEffRel_gPi_intro H budA envA U v hclA hvPos (u := .succ u) (w := .zero) hwu trivial
    hBs hB0 hMemS0
    (fun αv hαv => hF1 αv (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv))
    (hEv ▸ hMemV) hTy0 ?_
  intro p1 Δ1 αv αe hcc1 hαv hRelα
  have hαv' : H.mem αv (gSortCar H budA envA U v u) := by
    rwa [gEffCar_gSort H budA envA U v hwu hBu] at hαv
  have hTy1 := gPi_app_hasType_of_syn H hclA hvPos (u := .succ u) (w := .zero) hwu trivial
    hBs hB0 hMemS0
    (fun x hx => hF1 x (by rwa [gEffCar_gSort H budA envA U v hwu hBu] at hx))
    hTy0 hcc1 hαv hRelα
  rw [gSyn_gPi] at hTy1; rw [gApp_gLam H budA envA U v hαv]
  refine gEffRel_gPi_intro H budA envA U v hclA hvPos (u := u) (w := .zero) hwu trivial hBu hB0
    hαv' (fun av hav => gEqType_mem_gSortCar H budA envA U v hclA hvPos hcEqA hwu hBs hokEqA
      hαv' hav hav) (hLam1 αv hαv') hTy1 ?_
  intro p2 Δ2 av ae hcc2 hav hRela
  have hTy2 := gPi_app_hasType_of_syn H hclA hvPos (u := u) (w := .zero) hwu trivial hBu hB0 hαv'
    (fun x hx => gEqType_mem_gSortCar H budA envA U v hclA hvPos hcEqA hwu hBs hokEqA hαv' hx hx)
    hTy1 hcc2 hav hRela
  rw [gApp_gLam H budA envA U v hav]
  have hGis := isGType_of_mem_gSortCar H budA envA U v (l := .zero) hB0
    (gEqType_mem_gSortCar H budA envA U v hclA hvPos hcEqA hwu hBs hokEqA hαv' hav hav)
  rw [gEffRel_of_isGType H budA envA U v hGis]; unfold gEqType gTaggedNeut
  simp only [VLevel.eval, ↓reduceIte, gRelMap_gType, H.rawApp_rawLam (H.mem_singleton.mpr rfl),
    decKSet_encKSet]
  obtain ⟨E2, hE2Syn, hApp2⟩ := hTy2
  rw [gEqType, gSyn_gTaggedNeut, decKSet_encKSet] at hE2Syn; exact ⟨E2, hE2Syn, hApp2⟩

end EqCombinatorsSec

/-! ## 5. General `Eq.{u}` Plug-In Instance (`budEq`, `eqPluginSpec`, `gEnvIndState_envEq`) -/

@[expose] def budEq (InBound : Nat → Prop) : VBudget :=
  { okConst := fun c us =>
      if c = vNameEq ∨ c = vNameEqRefl then match us with | [u] => InBound (u + 1) | _ => False
      else False
  , okDefEq := fun _ _ => False }

theorem vName_ne_str1 {s1 s2 : String} (h : s1 ≠ s2) :
    VName.mkStr1 s1 ≠ VName.mkStr1 s2 := fun heq => by
  injection heq with _ h'; exact h (String.toUTF8_toList_inj h')

theorem vName_ne_str2_fst {a1 b1 a2 b2 : String} (h : a1 ≠ a2) :
    VName.mkStr2 a1 b1 ≠ VName.mkStr2 a2 b2 := fun heq => by
  injection heq with hp _; exact vName_ne_str1 h hp

theorem not_indTy_of_nonSort {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
    {bs : List VExpr} {body : VExpr}
    (hns : ∀ l', body ≠ .sort l') (hnf : ∀ A B, body ≠ .forallE A B) :
    VExpr.foralls bs body ≠ decl.indTypeExpr (decl.types[d]'hd) := by
  change VExpr.foralls bs body ≠ VExpr.foralls (decl.params ++ (decl.types[d]'hd).indices) (.sort _)
  generalize decl.params ++ (decl.types[d]'hd).indices = ts
  induction bs generalizing ts with
  | nil => cases ts with | nil => exact hns _ | cons _ _ => exact hnf _ _
  | cons _ rs ih =>
    cases ts with
    | nil => intro h; cases h
    | cons _ rs' => intro h; injection h with _ h; exact ih rs' h

theorem envEq_const_eq (c : VName) :
    envEq.constants c =
      if c = vNameEq.mkRec then some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩
      else if c = vNameEqRefl then some ⟨1, vEqReflTy⟩
      else if c = vNameEq then some ⟨1, vEqType⟩
      else none := rfl

theorem eqPluginSpec {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    InductPluginSpec H VBudget.empty (budEq InBound) Spec.VEnv.empty vEqDecl := by
  have hne1 : vNameEq ≠ vNameEqRefl := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "refl"
  have hne2 : vNameEq ≠ vNameEq.mkRec := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec"
  have hne3 : vNameEqRefl ≠ vNameEq.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hNoQ : vNameQuot ∉ vEqDecl.allDeclaredNames := by
    rw [show vEqDecl.allDeclaredNames = [vNameEq, vNameEqRefl, vNameEq.mkRec] from rfl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨vName_ne_str1 (by decide), VName.mkStr1_ne_mkStr2 "Quot" "Eq" "refl",
      VName.mkStr1_ne_mkStr2 "Quot" "Eq" "rec"⟩
  have hNotInd : ∀ {decl' : VInductDecl} {d : Nat} {hd : d < decl'.types.length},
      vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide)) ≠
        decl'.indTypeExpr (decl'.types[d]'hd) ∧
      vEqReflTy ≠ decl'.indTypeExpr (decl'.types[d]'hd) :=
    ⟨by change VExpr.foralls [_, _, _, _, _, _] (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) ≠ _
        exact not_indTy_of_nonSort (fun _ h => by cases h) (fun _ _ h => by cases h),
     by change VExpr.foralls [_, _]
          (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]) ≠ _
        exact not_indTy_of_nonSort (fun _ h => by cases h) (fun _ _ h => by cases h)⟩
  refine
    { wf := vEqDecl_wf
    , no_quot := hNoQ
    , old_const := (fun _ _ _ hc => nomatch hc)
    , old_defeq := (fun _ _ hd => False.elim hd)
    , lam_new := (fun _ _ _ _ hok => False.elim hok)
    , ty_equiv_new := ?_
    , sem_extend := ?_ }
  · intro c ci ls1 ls2 U v _ hc h1 h2 hw1 hw2 heq hok
    change envEq.constants c = some ci at hc; rw [envEq_const_eq] at hc
    split at hc
    · subst_vars; simp [budEq, hne2.symm, hne3.symm] at hok
    · split at hc
      · rename_i h; subst h; injection hc with hci; subst hci
        rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at h1
        rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at h2
        simp only [budEq, or_true, ↓reduceIte, List.map_cons, List.map_nil] at hok
        have hBu1 : InBound (u1.eval v) := H.inBound_down (Nat.le_succ _) hok
        have hEqC : IsDefEqB InBound (budEq InBound) envEq U v [VExpr.bvar 0, .sort u1]
            (.const vNameEq [u1]) (.const vNameEq [u2]) (vEqType.instL [u1]) :=
          .constDF nv_quot_precond.1 rfl rfl (by simp [hw1 u1 (by simp)])
            (by simp [hw2 u2 (by simp)]) heq (by simp [budEq, hok])
        have hb0 : HasTypeB InBound (budEq InBound) envEq U v [VExpr.bvar 0, .sort u1]
            (.bvar 0) (.bvar 1) := by
          simpa [HasTypeB, VExpr.liftN] using (IsDefEqB.bvar .zero :
            HasTypeB InBound (budEq InBound) envEq U v [VExpr.bvar 0, .sort u1] _ _)
        have h1' := IsDefEqB.appDF hEqC (.bvar (.succ .zero))
        have h2' := IsDefEqB.appDF (by
          simpa [vEqType, VExpr.instL, VLevel.inst, VExpr.inst, VExpr.liftN, VExpr.liftN_zero]
            using h1') hb0
        have h3' := IsDefEqB.appDF (by
          simpa [VExpr.inst, VExpr.liftN, VExpr.liftN_zero, VExpr.inst_liftN] using h2') hb0
        have hu12 : u1.Equiv u2 := by cases heq with | cons h _ => exact h
        simp only [vEqReflTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
          List.map_cons, List.map_nil, VLevel.inst, List.getD_cons_zero]
        exact ⟨.imax (.succ u1) (.imax u1 .zero),
          inBound_imax H (u := .succ u1) hok (inBound_imax H hBu1 H.inBound_zero),
          .forallEDF (u := .succ u1) (w := .imax u1 .zero) hok (inBound_imax H hBu1 H.inBound_zero)
            (.sortDF (hw1 u1 (by simp)) (hw2 u2 (by simp)) hu12 hok)
            (.forallEDF (u := u1) (w := .zero) hBu1 H.inBound_zero (.bvar .zero)
              (by simpa only [envEq, VExpr.inst] using h3'))⟩
      · split at hc
        · rename_i h; subst h; injection hc with hci; subst hci
          rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at h1
          rcases ls2 with _ | ⟨u2, _ | _⟩ <;> simp at h2
          simp only [budEq, true_or, ↓reduceIte, List.map_cons, List.map_nil] at hok
          have hu12 : u1.Equiv u2 := by cases heq with | cons h _ => exact h
          have hBu1 : InBound (u1.eval v) := H.inBound_down (Nat.le_succ _) hok
          have hB1 : InBound ((VLevel.succ .zero).eval v) := H.inBound_one
          have hB2 := inBound_imax H hBu1 hB1; have hB3 := inBound_imax H hBu1 hB2
          exact ⟨.imax (.succ u1) (.imax u1 (.imax u1 (.succ .zero))), inBound_imax H hok hB3,
            .forallEDF (u := .succ u1) hok hB3
              (.sortDF (hw1 u1 (by simp)) (hw2 u2 (by simp)) hu12 hok)
              (.forallEDF (u := u1) hBu1 hB2 (.bvar .zero)
                (.forallEDF (u := u1) (w := .succ .zero) hBu1 hB1 (.bvar (.succ .zero))
                  (.sortDF trivial trivial (VLevel.equiv_refl _) hB1)))⟩
        · cases hc
  · intro budA envA hAmb1A U v hvPos _ _ _
    let M' : VName → List VLevel → H.Val := fun c ls =>
      if c = vNameEq then match ls with | [u] => gEqVal H budA envA U v u | _ => H.empty
      else if c = vNameEqRefl then
        match ls with | [u] => gEqReflVal H budA envA U v u | _ => H.empty
      else H.empty
    have hConM' : ∀ {c : VName} {ls1 ls2 : List VLevel},
        (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
        M' c ls1 = M' c ls2 := by
      intro c ls1 ls2 hw1 hw2 heq
      by_cases h1 : c = vNameEq
      · subst h1; simp only [M', ↓reduceIte]
        cases heq with
        | nil => rfl
        | cons hu ht => cases ht with
          | nil => exact gEqVal_congr_lvl H budA envA U v (hw1 _ (by simp)) (hw2 _ (by simp)) hu
          | cons _ _ => rfl
      · by_cases h2 : c = vNameEqRefl
        · subst h2; simp only [M', hne1.symm, ↓reduceIte]
          cases heq with
          | nil => rfl
          | cons hu ht => cases ht with
            | nil =>
              dsimp only; unfold gEqReflVal
              rw [gSort_congr_lvl_uncond H budA envA U v (hw1 _ (by simp)) (hw2 _ (by simp)) hu]
            | cons _ _ => rfl
        · simp [M', h1, h2]
    have hcEqA : envA.constants vNameEq = some ⟨1, vEqType⟩ := hAmb1A.env_le.1 _ _ nv_quot_precond.1
    have hcRefl1 : envEq.constants vNameEqRefl = some ⟨1, vEqReflTy⟩ := by
      rw [envEq_const_eq, ite_eq_right hne3, ite_eq_left rfl]
    have hcReflA : envA.constants vNameEqRefl = some ⟨1, vEqReflTy⟩ := hAmb1A.env_le.1 _ _ hcRefl1
    let env1 := Spec.VEnv.empty.addConstRaw vNameEq ⟨1, vEqType⟩
    have hle1 : env1.LE envEq :=
      ⟨(fun c ci hc => by
        simp only [env1, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc
        split at hc
        · rename_i h; subst h; injection hc with hci; subst hci; exact nv_quot_precond.1
        · cases hc), (fun _ hd => False.elim hd)⟩
    have hAmbE1 : AmbientExt (budEq InBound) env1 budA envA :=
      hAmb1A.trans hle1 (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    have hM1 : GEnvModelOn H budA envA env1 U v M' :=
      ⟨(fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq),
       (fun {c ci ls} hc hlen hwf hokA => by
         simp only [env1, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hc; split at hc
         · rename_i h; subst h; injection hc with hci; subst hci
           rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
           have hok1 := (hAmb1A.const_iff _ _ _ nv_quot_precond.1).mp hokA
           simp only [budEq, true_or, ↓reduceIte, List.map_cons, List.map_nil] at hok1
           simpa only [M', ↓reduceIte] using
             gEq_const_ok H budA envA U v hAmb1A.envA_closed hvPos hcEqA
               (hwf u (by simp)) hok1 (by simpa only [List.map_cons, List.map_nil] using hokA)
         · cases hc),
       (fun hd => False.elim hd)⟩
    refine ⟨M', (fun _ _ hc => nomatch hc), hConM', ?_, ?_, ?_, ?_⟩
    · intro c ci ls _ hc hlen hwf hokA
      change envEq.constants c = some ci at hc; rw [envEq_const_eq] at hc
      split at hc
      · subst_vars
        have hok1 := (hAmb1A.const_iff _ _ _ (by
          change envEq.constants _ = _; rw [envEq_const_eq, ite_eq_left rfl])).mp hokA
        simp [budEq, hne2.symm, hne3.symm] at hok1
      · split at hc
        · rename_i h; subst h; injection hc with hci; subst hci
          rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
          have hok1 := (hAmb1A.const_iff _ _ _ hcRefl1).mp hokA
          simp only [budEq, or_true, ↓reduceIte, List.map_cons, List.map_nil] at hok1
          have hokEqA : budA.okConst vNameEq [u.eval v] :=
            (hAmb1A.const_iff _ _ _ nv_quot_precond.1).mpr
              (by simpa only [budEq, true_or, ↓reduceIte] using hok1)
          simpa only [M', hne1.symm, ↓reduceIte] using
            gEqRefl_const_ok H budA envA U v hAmb1A.envA_closed hvPos hcEqA hcReflA
              (hwf u (by simp)) hok1 hokEqA
              (by simpa only [List.map_cons, List.map_nil] using hokA) (by simp [M'])
              (by simp [env1, Spec.VEnv.addConstRaw]) hAmbE1 hM1
        · split at hc
          · rename_i h; subst h; injection hc with hci; subst hci
            rcases ls with _ | ⟨u, _ | _⟩ <;> simp at hlen
            have hok1 := (hAmb1A.const_iff _ _ _ nv_quot_precond.1).mp hokA
            simp only [budEq, true_or, ↓reduceIte, List.map_cons, List.map_nil] at hok1
            simpa only [M', ↓reduceIte] using
              gEq_const_ok H budA envA U v hAmb1A.envA_closed hvPos hcEqA
                (hwf u (by simp)) hok1 (by simpa only [List.map_cons, List.map_nil] using hokA)
          · cases hc
    · intro df ls hd _ _ hokA; exact False.elim ((hAmb1A.defeq_iff _ _ (Or.inr hd)).mp hokA)
    · intro decl' d hd ls argVals w _ hc _ _ hmem
      change envEq.constants _ = _ at hc; rw [envEq_const_eq] at hc
      split at hc
      · injection hc with hci; exact False.elim (hNotInd.1 (VConstant.mk.inj hci).2)
      · split at hc
        · injection hc with hci; exact False.elim (hNotInd.2 (VConstant.mk.inj hci).2)
        · split at hc
          · rename_i hNm; rw [hNm] at hmem ⊢; simp only [M', ↓reduceIte] at hmem ⊢
            rcases ls with _ | ⟨u, _ | _⟩
            · rw [gApps_empty] at hmem; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hmem)
            · obtain ⟨αv, av, bv, _, _, _, hEq⟩ := gEqVal_apps_mem_inv H budA envA U v hmem
              rw [hEq, gEqType, gTag_gTaggedNeut, gIndTag_fst]
              exact ⟨fun h => absurd (H.natVal_inj h) (by decide),
                     fun h => absurd (H.natVal_inj h) (by decide)⟩
            · rw [gApps_empty] at hmem; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hmem)
          · cases hc
    · intro decl' d hd us1 us2 args1 args2 w1 w2 _ hc hw1 hw2 _ _ _ _ hm1 hm2 _ _ hEv
      change envEq.constants _ = _ at hc; rw [envEq_const_eq] at hc
      split at hc
      · injection hc with hci; exact False.elim (hNotInd.1 (VConstant.mk.inj hci).2)
      · split at hc
        · injection hc with hci; exact False.elim (hNotInd.2 (VConstant.mk.inj hci).2)
        · split at hc
          · rename_i hNm; injection hc with hci
            have hTeleEq : decl'.params ++ (decl'.types[d]'hd).indices =
                [.sort (.param 0), .bvar 0, .bvar 1] := by
              have hT := (VConstant.mk.inj hci).2; dsimp only [VInductDecl.indTypeExpr] at hT
              rcases hL : decl'.params ++ (decl'.types[d]'hd).indices with
                _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩
              all_goals rw [hL] at hT; simp only [VExpr.foralls, vEqType] at hT
              · cases hT
              · injection hT with _ h; cases h
              · injection hT with _ h; injection h with _ h; cases h
              · injection hT with h0 h; injection h with h1 h; injection h with h2 _
                subst h0; subst h1; subst h2; rfl
              · injection hT with _ h; injection h with _ h; injection h with _ h; cases h
            rw [hNm] at hm1 hm2 hEv; simp only [M', ↓reduceIte] at hm1 hm2 hEv
            rcases us1 with _ | ⟨u1, _ | _⟩
            · rw [gApps_empty] at hm1; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm1)
            · rcases us2 with _ | ⟨u2, _ | _⟩
              · rw [gApps_empty] at hm2; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm2)
              · obtain ⟨α1, a1, b1, rfl, hBu1, hα1, hEq1⟩ :=
                  gEqVal_apps_mem_inv H budA envA U v hm1
                obtain ⟨α2, a2, b2, rfl, hBu2, hα2, hEq2⟩ :=
                  gEqVal_apps_mem_inv H budA envA U v hm2
                rw [hEq1, hEq2] at hEv
                have hTagEq := (gTag_gTaggedNeut H budA envA U v _ _ _).symm.trans
                  ((congrArg (gTag H) hEv).trans (gTag_gTaggedNeut H budA envA U v _ _ _))
                obtain ⟨_, hUsEq, hSlots⟩ := gIndTag_inj H hTagEq
                have hu1 : u1.WF U := hw1 u1 (by simp); have hu2 : u2.WF U := hw2 u2 (by simp)
                have hα1' : H.mem α1 (gSortCar H budA envA U v u1) := by
                  rwa [gEffCar_gSort H budA envA U v hu1 hBu1] at hα1
                have hα2' : H.mem α2 (gSortCar H budA envA U v u2) := by
                  rwa [gEffCar_gSort H budA envA U v hu2 hBu2] at hα2
                refine ⟨hUsEq, fun k hk1 hk2 => ?_⟩
                dsimp only
                have hGet : ∀ (k : Nat)
                    (hk : k < (decl'.params ++ (decl'.types[d]'hd).indices).length),
                    (decl'.params ++ (decl'.types[d]'hd).indices)[k]'hk =
                      ([.sort (.param 0), .bvar 0, .bvar 1] : List VExpr)[k]'(hTeleEq ▸ hk) :=
                  fun k hk => by simp [hTeleEq]
                rw [hGet k _]
                match k with
                | 0 =>
                  simp only [List.getElem_cons_zero, VExpr.instL, VLevel.inst,
                    List.getD_cons_zero, gEval]
                  funext Δ' e'; apply propext
                  rw [gEffRel_gSort H budA envA U v hu1 hBu1 hα1',
                    gEffRel_gSort H budA envA U v hu2 hBu2 hα2']
                  exact Iff.of_eq (congrFun (congrFun (hSlots 0 (by simp) (by simp)) Δ') e')
                | 1 =>
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
                    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
                    VExpr.instL, gEval, List.getD_cons_zero]
                  exact hSlots 1 (by simp) (by simp)
                | 2 =>
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
                    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
                    List.cons_append, VExpr.instL, gEval, List.getD_cons_succ, List.getD_cons_zero]
                  exact hSlots 2 (by simp) (by simp)
                | k + 3 => simp at hk1; omega
              · rw [gApps_empty] at hm2; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm2)
            · rw [gApps_empty] at hm1; exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm1)
          · cases hc

theorem gEnvIndState_envEq {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    GEnvIndState H (budEq InBound) envEq :=
  gEnvIndState_addCustomInduct (gEnvIndState_empty H VBudget.empty) (eqPluginSpec H)

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 addInductBudget_old_const_iff
#assert_std3 addInductBudget_old_defeq_iff
#assert_std3 defEqsSynInvB_addInduct
#assert_std3 defEqsLamInvCastB_addInduct
#assert_std3 InductPluginSpec
#assert_std3 gEnvIndState_addCustomInduct
#assert_std3 vEqReflTy
#assert_std3 gEqSyn
#assert_std3 gEqType
#assert_std3 gEqVal
#assert_std3 gEqReflVal
#assert_std3 gEqSyn_congr_lvl
#assert_std3 gEqVal_congr_lvl
#assert_std3 gEqVal_apps_mem_inv
#assert_std3 gEqType_mem_gSortCar
#assert_std3 gEq_const_ok
#assert_std3 gEqRefl_const_ok
#assert_std3 budEq
#assert_std3 vName_ne_str1
#assert_std3 vName_ne_str2_fst
#assert_std3 not_indTy_of_nonSort
#assert_std3 envEq_const_eq
#assert_std3 eqPluginSpec
#assert_std3 gEnvIndState_envEq
