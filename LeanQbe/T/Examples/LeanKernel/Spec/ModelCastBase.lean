/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelEnv
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Cast- & Projection-Closed Model Base Lemmas (`LeanKernel/Spec/ModelCastBase`)

Base definitions and per-declaration `DefEqSemHasType` lemmas supporting `Spec/ModelCast`
(`0` `sorry`, `0` custom axioms, `<= std3`, `0` ISA imports, `0` edits to `ModelInd*`):
- `DeclOneCtorField`, `WFStd3BOneCtor`, `WFStd3StdHooksOneCtor`, and
  `wfStd3StdHooksOneCtor_to_wfStd3BOneCtor`,
- `isDefEqB_semHasType` and `DefEqSemHasType` preservation across fresh constants, `defn`, `quot`,
  `unitEqDefEq?`, `structEtaDefEq?`, and `kDefEq?`,
- `isDiscrete_indFamilyX` and `vCtorFieldsWFB_mem_USetoid` helpers for `ModelCast`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Spec.ModelCastBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. `DeclOneCtorField`, `WFStd3BOneCtor`, `WFStd3StdHooksOneCtor`, & `IsDefEqB.semHasType` -/

/-- Single-declaration 1-type, 1-constructor non-recursive field predicate satisfied by every
non-recursive Lean 4 structure (`Prod`, `PProd`, `And`, `Sigma`, `Subtype`, `Fin`, `String`,
`Array`, `ByteArray`, `BitVec`, `PUnit`, `True`, `Nonempty`, ...) and every non-recursive field
of a 1-type, 1-constructor inductive whose elimination is non-`Prop`, small, or `Prop`-field. -/
@[expose] def DeclOneCtorField (d : VDecl) (I : VName)
    (np ni nf nrecs curIdx : Nat) : Prop :=
  match d with
  | .induct decl =>
    ∃ it c,
      decl.types = [it] ∧ it.ctors = [c] ∧
      I = it.name ∧ np = decl.numParams ∧ ni = it.indices.length ∧
      nf = c.fields.length ∧ nrecs = (decl.recFieldsOf c).length ∧
      ∃ hlt : curIdx < c.fields.length,
        decl.hasIndOcc (c.fields[curIdx]'hlt) = false ∧
        (decl.level.IsNotZero ∨ decl.largeElim = false ∨
          (c.fieldSorts.getD curIdx .zero).IsZero)
  | _ => False

theorem declOneCtorField_of_isNonRecStruct {env : VEnv} {decl : VInductDecl}
    (hwf : decl.WF env) (hns : decl.isNonRecStruct = true)
    {it : VInductType} {c : VInductCtor}
    (hts : decl.types = [it]) (hcs : it.ctors = [c])
    {curIdx : Nat} (hlt : curIdx < c.fields.length) :
    DeclOneCtorField (.induct decl) it.name decl.numParams 0 c.fields.length 0 curIdx := by
  have hnoRec : decl.isRec = false := by
    unfold VInductDecl.isNonRecStruct at hns
    rw [Bool.and_eq_true] at hns
    exact Bool.eq_false_iff.mpr (by simpa using hns.1)
  have hidxs : it.indices = [] := by
    unfold VInductDecl.isNonRecStruct at hns
    rw [hts, Bool.and_eq_true, Bool.and_eq_true] at hns
    exact List.isEmpty_iff.mp hns.2.1
  obtain ⟨hNoOcc, hRecNil⟩ := nonRec_fields_noOcc hnoRec
    (by rw [hts]; exact List.mem_cons_self) (by rw [hcs]; exact List.mem_cons_self)
  refine ⟨it, c, hts, hcs, rfl, rfl, by simp [hidxs], rfl, by simp [hRecNil], hlt,
    hNoOcc _ (List.getElem_mem hlt), ?_⟩
  cases hle : decl.largeElim with
  | false => exact Or.inr (Or.inl rfl)
  | true =>
    rcases hwf.largeElim_iff.mp hle with hnz | hmatch
    · exact Or.inl hnz
    · rw [hts] at hmatch; dsimp only at hmatch; rw [hcs] at hmatch; dsimp only at hmatch
      rcases hmatch curIdx hlt with hz | hmem
      · exact Or.inr (Or.inr hz)
      · have hci : c.indices = [] := by
          have hia := (hwf.ctors_wf it (by rw [hts]; exact List.mem_cons_self)
            c (by rw [hcs]; exact List.mem_cons_self)).2.2
          cases hcI : c.indices with
          | nil => rfl
          | cons _ _ => rw [hidxs, hcI] at hia; cases hia
        rw [hci] at hmem; cases hmem

/-- Universe-bounded `<= std3` environment formation tracking every `DeclOneCtorField`
structure/inductive field declared in the environment history. -/
inductive WFStd3BOneCtor (InBound : Nat → Prop) :
    VBudget → VEnv → (VName → Nat → Nat → Nat → Nat → Nat → Prop) → Prop where
  | empty {bud : VBudget} :
      WFStd3BOneCtor InBound bud VEnv.empty (fun _ _ _ _ _ _ => False)
  | decl {bud bud' : VBudget} {env env' : VEnv} {d : VDecl}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      WFStd3BOneCtor InBound bud env oc →
      AddDeclB InBound bud env d bud' env' →
      WFStd3BOneCtor InBound bud' env' (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx)

theorem WFStd3BOneCtor.toWFStd3B {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3BOneCtor InBound bud env oc) : WFStd3B InBound bud env := by
  induction h with
  | empty => exact .empty
  | decl _ hadd ih => exact .decl ih hadd

theorem WFStd3BOneCtor.closed {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3BOneCtor InBound bud env oc) : env.Closed :=
  h.toWFStd3B.closed

theorem WFStd3BOneCtor.curIdx_lt {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3BOneCtor InBound bud env oc) :
    ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf := by
  induction h with
  | empty => intro _ _ _ _ _ _ h; exact False.elim h
  | decl _ _ ih =>
    intro I np ni nf nrecs curIdx hmem
    rcases hmem with h1 | h2
    · exact ih h1
    · cases ‹VDecl› with
      | induct decl =>
        obtain ⟨_, _, _, _, _, _, _, rfl, _, hlt, _, _⟩ := h2
        exact hlt
      | ax _ _ _ | defn _ _ _ _ | thm _ _ _ _ | opaq _ _ _ _ | quot => exact False.elim h2

theorem wfStd3B_exists_oneCtor {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    (h : WFStd3B InBound bud env) :
    ∃ oc, WFStd3BOneCtor InBound bud env oc := by
  induction h with
  | empty => exact ⟨_, .empty⟩
  | decl _ hadd ih =>
    obtain ⟨oc, hoc⟩ := ih
    exact ⟨_, .decl hoc hadd⟩

/-- Unbounded `WFStd3StdHooks` formation tracking every `DeclOneCtorField` declared in `env`. -/
inductive WFStd3StdHooksOneCtor :
    VEnv → (VName → Nat → Nat → Nat → Nat → Nat → Prop) → Prop where
  | empty : WFStd3StdHooksOneCtor VEnv.empty (fun _ _ _ _ _ _ => False)
  | decl {env env' : VEnv} {d : VDecl}
      {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
      WFStd3StdHooksOneCtor env oc →
      d.IsStd3Safe →
      RespectsStdHooks d →
      VEnv.AddDecl env d env' →
      WFStd3StdHooksOneCtor env' (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx)

theorem WFStd3StdHooksOneCtor.toWFStd3StdHooks {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3StdHooksOneCtor env oc) : WFStd3StdHooks env := by
  induction h with
  | empty => exact .empty
  | decl _ hs hr ha ih => exact .decl ih hs hr ha

theorem WFStd3StdHooksOneCtor.closed {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3StdHooksOneCtor env oc) : env.Closed :=
  h.toWFStd3StdHooks.closed

theorem WFStd3StdHooksOneCtor.curIdx_lt {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (h : WFStd3StdHooksOneCtor env oc) :
    ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf := by
  induction h with
  | empty => intro _ _ _ _ _ _ h; exact False.elim h
  | decl _ _ _ _ ih =>
    intro I np ni nf nrecs curIdx hmem
    rcases hmem with h1 | h2
    · exact ih h1
    · cases ‹VDecl› with
      | induct decl =>
        obtain ⟨_, _, _, _, _, _, _, rfl, _, hlt, _, _⟩ := h2
        exact hlt
      | ax _ _ _ | defn _ _ _ _ | thm _ _ _ _ | opaq _ _ _ _ | quot => exact False.elim h2

theorem wfStd3StdHooks_exists_oneCtor {env : VEnv} (h : WFStd3StdHooks env) :
    ∃ oc, WFStd3StdHooksOneCtor env oc := by
  induction h with
  | empty => exact ⟨_, .empty⟩
  | decl _ hs hr ha ih =>
    obtain ⟨oc, hoc⟩ := ih
    exact ⟨_, .decl hoc hs hr ha⟩

/-- Lift `WFStd3StdHooksOneCtor` directly to `WFStd3BOneCtor (fun _ => True) VBudget.top`. -/
theorem wfStd3StdHooksOneCtor_to_wfStd3BOneCtor {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) :
    EnvUsesOnlyDeclared env ∧ WFStd3BOneCtor (fun _ => True) VBudget.top env oc := by
  induction hwf with
  | empty => exact ⟨envUsesOnlyDeclared_empty, .empty⟩
  | @decl env env' d oc _ hsafe hhooks hadd ih =>
    obtain ⟨huses, hB⟩ := ih
    cases hadd with
    | ax hfresh hty htwf =>
      rename_i name uvars ty u
      have hu := (isDefEq_usesOnlyDeclared huses
        (fun _ h => False.elim (List.not_mem_nil h)) hty).1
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
        exact .decl hB (.axQuotSound hfresh hEqC hQC hMkC (fun _ _ _ _ => trivial)
          (fun _ _ _ => trivial) (fun _ _ => trivial))
      · have hNeC : env.constants vNameNonempty ≠ none := by
          intro h0; simp [vClassicalChoiceType, VExpr.hasConst, h0] at hu
        exact .decl hB (.axClassicalChoice hfresh hNeC (fun _ _ _ _ => trivial)
          (fun _ _ _ => trivial) (fun _ _ => trivial))
    | defn hfresh hty hval htwf hvwf =>
      rename_i name uvars ty val u
      have huT := (isDefEq_usesOnlyDeclared huses
        (fun _ h => False.elim (List.not_mem_nil h)) hty).1
      have huV := (isDefEq_usesOnlyDeclared huses
        (fun _ h => False.elim (List.not_mem_nil h)) hval).1
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses1 := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle huT)
      have huses' := envUsesOnlyDeclared_addDefEq
        (df := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) huses1
        (by simp [VExpr.hasConst, VEnv.addConstRaw]) (hasConst_le_env hle huV)
        (hasConst_le_env hle huT)
      exact ⟨huses', .decl hB (.defn hfresh hhooks htwf hvwf huT huV
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
        (fun _ _ _ => isDefEq_to_isDefEqB_top hval))⟩
    | thm hfresh hty hval htwf hvwf =>
      rename_i name uvars ty val
      have huT := (isDefEq_usesOnlyDeclared huses
        (fun _ h => False.elim (List.not_mem_nil h)) hty).1
      have huV := (isDefEq_usesOnlyDeclared huses
        (fun _ h => False.elim (List.not_mem_nil h)) hval).1
      have hle := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have huses' := envUsesOnlyDeclared_addConstRaw huses hfresh (hasConst_le_env hle huT)
      exact ⟨huses', .decl hB (.thm hfresh hhooks htwf hvwf huT huV
        (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ _ => isDefEq_to_isDefEqB_top hval))⟩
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

private theorem map_eval_of_listEquiv_mc {v : Nat → Nat} {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
  induction h with
  | nil => rfl
  | cons heq _ ih => simp [List.map_cons, heq v, ih]

theorem getD_map_eval_mc (v : Nat → Nat) (ls : List VLevel) (i : Nat) :
    (ls.map (VLevel.eval v)).getD i 0 = (ls.getD i .zero).eval v := by
  simp only [List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

/-- Head-spine `SemHasType` on both endpoints of any 13-rule `IsDefEqB` derivation! -/
theorem isDefEqB_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hcl : env.Closed) (hM : EnvModel H bud env M) (hsemDF : DefEqSemHasType H bud env M)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A)
    {ρ1 ρ2 : List H.Val} (hρ : CtxRel H M v Γ ρ1 ρ2) :
    SemHasType H env M v ρ1 (ctxTypes H M v Γ ρ1) e1 (evalExpr H M v ρ1 A) ∧
    SemHasType H env M v ρ2 (ctxTypes H M v Γ ρ2) e2 (evalExpr H M v ρ2 A) := by
  induction h generalizing ρ1 ρ2 with
  | bvar hl =>
    obtain ⟨_, hct1⟩ := ctxTypes_vLookup hl hρ.refl_left
    obtain ⟨_, hct2⟩ := ctxTypes_vLookup hl hρ.refl_right
    exact ⟨(fun _ => hct1 ▸ .refl), (fun _ => hct2 ▸ .refl)⟩
  | symm _ ih => exact (ih hρ.symm).symm
  | trans h1 _ ih1 ih2 =>
    have hA1 := (h1.sound hcl hM hρ).1
    exact ⟨(ih1 hρ).1, hA1 ▸ (ih2 hρ.refl_right).2⟩
  | @sortDF _ l1 _ _ _ _ hBs =>
    rw [evalExpr_sort_inBound H M v ρ1 (.succ l1) hBs,
      evalExpr_sort_inBound H M v ρ2 (.succ l1) hBs]
    exact ⟨⟨_, hBs, .refl⟩, ⟨_, hBs, .refl⟩⟩
  | @constDF _ c ci ls1 ls2 hc _ _ _ _ heq _ =>
    have hwf := hcl.1 c ci hc
    have hmap : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := map_eval_of_listEquiv_mc heq
    have hty1 : ∀ ρ, evalExpr H M v ρ (ci.type.instL ls1) =
        evalExpr H M (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ci.type := fun ρ => by
      rw [evalExpr_closed0 H M v (VExpr.closedN_instL hwf.2) ρ, evalExpr_instL]
      exact evalExpr_levelWF H M hwf.1 (fun i _ => (getD_map_eval_mc v ls1 i).symm) []
    have hty2 : evalExpr H M v [] (ci.type.instL ls2) =
        evalExpr H M (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ci.type := by
      rw [evalExpr_instL]
      exact evalExpr_levelWF H M hwf.1 (fun i _ => by rw [← getD_map_eval_mc, ← hmap]) []
    refine ⟨?_, ?_⟩
    · simp only [SemHasType, hc, hty1]; exact .refl
    · simp only [SemHasType, hc, hty1, hty2]; exact .refl
  | @appDF _ f1 f2 a1 a2 A B hf ha ihf iha =>
    obtain ⟨hPiEq, hPiS, hfEq⟩ := hf.sound hcl hM hρ
    obtain ⟨_, hAS, haEq⟩ := ha.sound hcl hM hρ
    have hR1 := H.isSetoid_sPi_iff.mp hPiS
    have hPiS2 : H.IsSetoid (evalExpr H M v ρ2 (.forallE A B)) := hPiEq ▸ hPiS
    have hR2 := H.isSetoid_sPi_iff.mp hPiS2
    have ha11 := (ha.sound hcl hM hρ.refl_right).2.2
    obtain ⟨hsf1, hsf2⟩ := ihf hρ
    have hf2m : H.mem (evalExpr H M v ρ2 f2) (H.car (evalExpr H M v ρ2 (.forallE A B))) :=
      hPiEq ▸ hPiS.sEq_mem_right hfEq
    simp only [evalExpr_inst0]
    exact ⟨⟨evalExpr H M v ρ1 A, fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl,
        hPiS.sEq_mem_left hfEq, hAS.sEq_mem_left haEq, hsf1⟩,
      ⟨evalExpr H M v ρ2 A, fun x => evalExpr H M v (x :: ρ2) B, hR2,
        (hR2.2.2 _ _ ha11) ▸ .refl, hf2m,
        hR2.1.sEq_mem_right ha11, hsf2⟩⟩
  | @lamDF _ A1 A2 b1 b2 B u hBu hA hb _ ihb =>
    have hAEqS := (hA.sound hcl hM hρ).2.2
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    have hA1S : H.IsSetoid (evalExpr H M v ρ1 A1) := H.isSetoid_of_mem_USetoid hAEqS.1
    have hA1refl : evalExpr H M v ρ1 A1 = evalExpr H M v ρ2 A1 := by
      have h2 := (hA.sound hcl hM hρ.refl_right).2.2
      rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at h2
      exact hAEqS.2.trans h2.2.symm
    have hA2eq : evalExpr H M v ρ2 A1 = evalExpr H M v ρ2 A2 := hA1refl.symm.trans hAEqS.2
    obtain ⟨hPiEq, hPiS1, hLamEq⟩ := (IsDefEqB.lamDF hBu hA hb).sound hcl hM hρ
    have hR1 := H.isSetoid_sPi_iff.mp hPiS1
    have hPiS2 : H.IsSetoid (evalExpr H M v ρ2 (.forallE A1 B)) := hPiEq ▸ hPiS1
    have hR2 : H.IsRespFam (evalExpr H M v ρ2 A2) (fun x => evalExpr H M v (x :: ρ2) B) := by
      simpa [evalExpr, hA2eq] using H.isSetoid_sPi_iff.mp hPiS2
    have hS2 : evalExpr H M v ρ2 (.forallE A1 B) =
        H.sPi (evalExpr H M v ρ2 A2) (fun x => evalExpr H M v (x :: ρ2) B) := by
      simp only [evalExpr, hA2eq]
    refine ⟨⟨fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl, hPiS1.sEq_mem_left hLamEq,
        fun x hx => (ihb (.cons hρ.refl_left rfl hA1S (hA1S.sEq_refl hx))).1⟩,
      ⟨fun x => evalExpr H M v (x :: ρ2) B, hR2, hS2 ▸ .refl,
        by rw [← hS2, ← hPiEq]; exact hPiS1.sEq_mem_right hLamEq, fun x hx => ?_⟩⟩
    have hA1S2 : H.IsSetoid (evalExpr H M v ρ2 A1) := hA1refl ▸ hA1S
    simpa [ctxTypes, hA2eq] using
      (ihb (.cons hρ.refl_right rfl hA1S2 (hA1S2.sEq_refl (hA2eq ▸ hx)))).2
  | @forallEDF _ _ _ _ _ u w hBu hBw _ _ _ _ =>
    have hBimax : InBound ((VLevel.imax u w).eval v) := by
      simp only [VLevel.eval]; split
      · exact H.inBound_zero
      · change InBound (max (u.eval v) (w.eval v))
        by_cases hle : u.eval v ≤ w.eval v
        · rw [Nat.max_eq_right hle]; exact hBw
        · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact hBu
    rw [evalExpr_sort_inBound H M v ρ1 (.imax u w) hBimax,
      evalExpr_sort_inBound H M v ρ2 (.imax u w) hBimax]
    exact ⟨⟨_, hBimax, .refl⟩, ⟨_, hBimax, .refl⟩⟩
  | @defeq _ _ _ _ _ u hBu hAB _ _ ihe =>
    have h1 := (hAB.sound hcl hM hρ.refl_left).2.2
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at h1
    have h2 := (hAB.sound hcl hM hρ.refl_right).2.2
    rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at h2
    obtain ⟨hs1, hs2⟩ := ihe hρ
    exact ⟨h1.2 ▸ hs1, h2.2 ▸ hs2⟩
  | @beta _ A b a B u hBu hA hb ha _ ihb iha =>
    have hAEqS := (hA.sound hcl hM hρ).2.2
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    have hAS : H.IsSetoid (evalExpr H M v ρ1 A) := H.isSetoid_of_mem_USetoid hAEqS.1
    have haEq := (ha.sound hcl hM hρ).2.2
    have hR1 : H.IsRespFam (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B) :=
      ⟨hAS, fun x hx => (hb.sound hcl hM (.cons hρ.refl_left rfl hAS (hAS.sEq_refl hx))).2.1,
       fun x y hxy => (hb.sound hcl hM (.cons hρ.refl_left rfl hAS hxy)).1⟩
    have hLam1Mem : H.mem (evalExpr H M v ρ1 (.lam A b))
        (H.car (H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B))) :=
      H.sLam_mem_sPi hR1 fun x y hxy => (hb.sound hcl hM (.cons hρ.refl_left rfl hAS hxy)).2.2
    have hShLam : SemHasType H env M v ρ1 (ctxTypes H M v _ ρ1) (.lam A b)
        (H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B)) :=
      ⟨fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl, hLam1Mem,
        fun x hx => (ihb (.cons hρ.refl_left rfl hAS (hAS.sEq_refl hx))).1⟩
    have hAS2 : H.IsSetoid (evalExpr H M v ρ2 A) := hAEqS.2 ▸ hAS
    have ha22 := (ha.sound hcl hM hρ.refl_right).2.2
    simp only [evalExpr_inst0]
    exact ⟨⟨evalExpr H M v ρ1 A, fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl, hLam1Mem,
        hAS.sEq_mem_left haEq, hShLam⟩,
      semHasType_inst (ρa := []) (ρTa := []) rfl
        (ihb (.cons hρ.refl_right rfl hAS2 ha22)).2 (iha hρ).2⟩
  | @eta Γ0 f A B _ _ hf _ ihf _ =>
    obtain ⟨_, hPiS, hfEq⟩ := hf.sound hcl hM hρ
    have hR1 := H.isSetoid_sPi_iff.mp hPiS
    have hEtaEq : evalExpr H M v ρ1 (.lam A (.app (f.liftN 1 0) (.bvar 0))) =
        evalExpr H M v ρ1 f := by
      simp only [evalExpr, evalExpr_liftN1, List.getD_cons_zero]
      exact H.rawLam_rawApp ((H.mem_car_sPi hR1).mp (hPiS.sEq_mem_left hfEq)).1
    obtain ⟨hsf1, hsf2⟩ := ihf hρ
    refine ⟨⟨fun x => evalExpr H M v (x :: ρ1) B, hR1, .refl,
      hEtaEq ▸ hPiS.sEq_mem_left hfEq, fun x hx => ?_⟩, hsf2⟩
    have hfl := semHasType_liftN (ρa := []) (ρm := [x]) (ρb := ρ1)
      (ρTa := []) (ρTm := [evalExpr H M v ρ1 A]) (ρTb := ctxTypes H M v Γ0 ρ1) rfl rfl hsf1
    exact ⟨evalExpr H M v ρ1 A, fun y => evalExpr H M v (y :: ρ1) B, hR1,
      by simp only [evalExpr, List.getD_cons_zero]; exact .refl,
      by rw [evalExpr_liftN1]; exact hPiS.sEq_mem_left hfEq,
      by simp only [evalExpr, List.getD_cons_zero]; exact hx, hfl⟩
  | proofIrrel _ _ _ _ ih1 ih2 =>
    exact ⟨(ih1 hρ).1, (ih2 hρ.refl_right).2⟩
  | @extra _ df ls hdf hlen _ hok =>
    have hwf := hcl.2 df hdf
    have hmlen : (ls.map (VLevel.eval v)).length = df.uvars := by simp [hlen]
    obtain ⟨hsL, hsR⟩ := hsemDF df (ls.map (VLevel.eval v)) hdf hmlen hok
    have hconv : ∀ (e : VExpr) (he : e.WF df.uvars 0) (ρ : List H.Val),
        evalExpr H M v ρ (e.instL ls) =
        evalExpr H M (fun i => (ls.map (VLevel.eval v)).getD i 0) [] e := fun e he ρ => by
      rw [evalExpr_closed0 H M v (VExpr.closedN_instL he.2) ρ, evalExpr_instL]
      exact evalExpr_levelWF H M he.1 (fun i _ => (getD_map_eval_mc v ls i).symm) []
    rw [hconv df.type hwf.2.2 ρ1, hconv df.type hwf.2.2 ρ2]
    exact ⟨semHasType_closed0_instL hcl hwf.1 hsL, semHasType_closed0_instL hcl hwf.2.1 hsR⟩

/-! ## 2. `DefEqSemHasType` Preservation (`addConstRaw`, `addDefn`, `addQuot`) -/

theorem defEqSemHasType_addConstRaw_fresh {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    {nm : VName} {ci : VConstant} {f : List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hfresh : env.constants nm = none)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hsem : DefEqSemHasType H bud env M) :
    DefEqSemHasType H bud' (env.addConstRaw nm ci) (M.update nm f) := by
  let env' := env.addConstRaw nm ci
  let M' := M.update nm f
  have hleC : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c := by
    intro c hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [env', VEnv.addConstRaw, hne, h0]
  have hAgree : ∀ c vs, (env.constants c).isSome = true → M'.val c vs = M.val c vs := by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [M', ConstInterp.update, hne]
  have hAgreeNone : ∀ c vs, (env.constants c).isNone = false → M'.val c vs = M.val c vs := by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ => exact hAgree c vs (by simp [h0])
  intro df us hdf hlen hok
  obtain ⟨hsL, hsR⟩ := hsem df us hdf hlen (hbudD df us hok)
  have hu := huses.2 df hdf
  have hTyEq : evalExpr H M' (fun i => us.getD i 0) [] df.type =
      evalExpr H M (fun i => us.getD i 0) [] df.type :=
    evalExpr_hasConst_false H _ hu.2.2 hAgreeNone []
  dsimp only; rw [hTyEq]
  exact ⟨semHasType_congr_env hleC hAgree huses hu.1 hsL,
         semHasType_congr_env hleC hAgree huses hu.2.1 hsR⟩

theorem defEqSemHasType_addDefn {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    {nm : VName} {uvars : Nat} {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsem : DefEqSemHasType H bud env M) (hfresh : env.constants nm = none)
    (htwf : ty.WF uvars 0)
    (htyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty) :
    DefEqSemHasType H bud'
      ((env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
        ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩)
      (M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val) := by
  let env' := (env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
    ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩
  let M' := M.update nm fun us => evalExpr H M (fun i => us.getD i 0) [] val
  have hleC : ∀ c, (env.constants c).isSome = true → env'.constants c = env.constants c := by
    intro c hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have hne : c ≠ nm := fun h => by rw [h, hfresh] at h0; cases h0
      simp [env', VEnv.addDefEq, VEnv.addConstRaw, hne, h0]
  have hAgree : ∀ c vs, (env.constants c).isSome = true → M'.val c vs = M.val c vs := by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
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
    obtain ⟨hsL, hsR⟩ := hsem df us hdfOld hlen (hbudD df us hne hok)
    have hu := huses.2 df hdfOld
    have hTyEq : evalExpr H M' (fun i => us.getD i 0) [] df.type =
        evalExpr H M (fun i => us.getD i 0) [] df.type :=
      evalExpr_hasConst_false H _ hu.2.2 hAgreeNone []
    dsimp only; rw [hTyEq]
    exact ⟨semHasType_congr_env hleC hAgree huses hu.1 hsL,
           semHasType_congr_env hleC hAgree huses hu.2.1 hsR⟩
  · refine ⟨?_, ?_⟩
    · simp only [SemHasType, VEnv.addDefEq, VEnv.addConstRaw, ↓reduceIte, VExpr.instL_id htwf.1]
      exact .refl
    · have hshVal := (isDefEqB_semHasType hcl hM hsem (hvalTy us hlen hok) .nil).1
      have hTyEq : evalExpr H M' (fun i => us.getD i 0) [] ty =
          evalExpr H M (fun i => us.getD i 0) [] ty :=
        evalExpr_hasConst_false H _ htyUses hAgreeNone []
      dsimp only; rw [hTyEq]
      exact semHasType_congr_env hleC hAgree huses hvalUses hshVal

theorem defEqSemHasType_addQuot {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsem : DefEqSemHasType H bud env M)
    (hp : QuotPrecond env) (hCanEq : HasCanonicalEq H M)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hbudQ : ∀ u, bud'.okDefEq vQuotIndDefEq [u] → InBound u)
    (hbudL : ∀ u w, bud'.okDefEq vQuotLiftDefEq [u, w] → InBound u ∧ InBound w) :
    DefEqSemHasType H bud' env.addQuot (interpQuot H M) := by
  let M' := interpQuot H M
  have hCanQ : HasCanonicalQuot H M' := interpQuot_hasCanonicalQuot M
  have hle := VEnv.le_addQuot hp
  have hleC : ∀ c, (env.constants c).isSome = true →
      env.addQuot.constants c = env.constants c := by
    intro c hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some ci => exact hle.1 c ci h0
  have hAgree : ∀ c vs, (env.constants c).isSome = true → M'.val c vs = M.val c vs := by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ =>
      have h1 : c ≠ vNameQuot := fun h => by rw [h, hp.2.2.1] at h0; cases h0
      have h2 : c ≠ vNameQuotMk := fun h => by rw [h, hp.2.2.2.1] at h0; cases h0
      have h3 : c ≠ vNameQuotLift := fun h => by rw [h, hp.2.2.2.2.1] at h0; cases h0
      have h4 : c ≠ vNameQuotInd := fun h => by rw [h, hp.2.2.2.2.2] at h0; cases h0
      simp [M', interpQuot, ConstInterp.update, h1, h2, h3, h4]
  have hAgreeNone : ∀ c vs, (env.constants c).isNone = false → M'.val c vs = M.val c vs := by
    intro c vs hc
    cases h0 : env.constants c with
    | none => simp [h0] at hc
    | some _ => exact hAgree c vs (by simp [h0])
  -- Extract `EnvModel` for synthetic budget covering `vNameQuotLift`, `vNameQuotInd`, and both
  -- `Quot` computation rules whenever their universe parameters are `InBound`:
  let budQ : VBudget :=
    { okConst := fun c us =>
        (c = vNameQuotLift ∧ match us with | [u, w] => InBound u ∧ InBound w | _ => False) ∨
        (c = vNameQuotInd ∧ match us with | [u] => InBound u | _ => False)
    , okDefEq := fun df us =>
        (df = vQuotLiftDefEq ∧ match us with | [u, w] => InBound u ∧ InBound w | _ => False) ∨
        (df = vQuotIndDefEq ∧ match us with | [u] => InBound u | _ => False) }
  have hMq : EnvModel H budQ env.addQuot M' :=
    envModel_addQuot huses hM hp hCanEq
      (fun c us _ _ hL hI hok => by
        rcases hok with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact False.elim (hL rfl)
        · exact False.elim (hI rfl))
      (fun df us hL hI hok => by
        rcases hok with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact False.elim (hL rfl)
        · exact False.elim (hI rfl))
      (fun u hok => by
        rcases hok with h1 | h2 | h3 | h4
        · rcases h1 with ⟨hc, _⟩ | ⟨hc, _⟩
          · exact False.elim ((VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift") hc)
          · exact False.elim ((VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind") hc)
        · rcases h2 with ⟨hc, _⟩ | ⟨hc, _⟩
          · exact False.elim ((VName.mkStr2_ne_of_snd_ne (by decide)) hc)
          · exact False.elim ((VName.mkStr2_ne_of_snd_ne (by decide)) hc)
        · rcases h3 with ⟨_, hu⟩ | ⟨_, hu⟩
          · exact False.elim hu
          · exact hu
        · rcases h4 with ⟨_, hu⟩ | ⟨_, hu⟩
          · exact False.elim hu
          · exact hu)
      (fun u w hok => by
        rcases hok with h1 | h2
        · rcases h1 with ⟨_, huw⟩ | ⟨_, huw⟩
          · exact huw
          · exact False.elim huw
        · rcases h2 with ⟨_, huw⟩ | ⟨_, huw⟩
          · exact huw
          · exact False.elim huw)
  have hLookupLift : env.addQuot.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩ := by
    simp only [VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw]
    have hne : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
    simp [hne]
  have hLookupInd : env.addQuot.constants vNameQuotInd = some ⟨1, vQuotIndType⟩ := by
    simp [VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw]
  intro df us hdf hlen hok
  rcases hdf with hdfOld | hmem
  · have hne1 : df ≠ vQuotLiftDefEq := by
      intro h; subst h; have h0 := (huses.2 _ hdfOld).1
      simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at h0
    have hne2 : df ≠ vQuotIndDefEq := by
      intro h; subst h; have h0 := (huses.2 _ hdfOld).1
      simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at h0
    obtain ⟨hsL, hsR⟩ := hsem df us hdfOld hlen (hbudD df us hne1 hne2 hok)
    have hu := huses.2 df hdfOld
    have hTyEq : evalExpr H M' (fun i => us.getD i 0) [] df.type =
        evalExpr H M (fun i => us.getD i 0) [] df.type :=
      evalExpr_hasConst_false H _ hu.2.2 hAgreeNone []
    dsimp only; rw [hTyEq]
    exact ⟨semHasType_congr_env hleC hAgree huses hu.1 hsL,
           semHasType_congr_env hleC hAgree huses hu.2.1 hsR⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · -- `vQuotLiftDefEq`
      rcases us with _ | ⟨u, _ | ⟨w, _ | _⟩⟩ <;> simp [vQuotLiftDefEq] at hlen
      obtain ⟨hu, hw⟩ := hbudL u w hok
      have hDfOk := hMq.defeqs_ok vQuotLiftDefEq [u, w]
        (Or.inr (List.mem_cons_self)) rfl (Or.inl ⟨rfl, hu, hw⟩)
      have hLiftOk := hMq.consts_ok vNameQuotLift ⟨2, vQuotLiftType⟩ [u, w]
        hLookupLift rfl (Or.inl ⟨rfl, hu, hw⟩)
      let v := fun i => ([u, w] : List Nat).getD i 0
      let tele : List VExpr :=
        [.sort (.param 0), vQuotRelTy, .sort (.param 1),
         .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity, .bvar 4]
      let mkA := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]
      let lhsBody := VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
        [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, mkA]
      let liftTele : List VExpr :=
        [.sort (.param 0), vQuotRelTy, .sort (.param 1),
         .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
         VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]]
      have hLiftTy : vQuotLiftType = VExpr.foralls liftTele (.bvar 3) := rfl
      refine ⟨semHasType_lams_of_isSetoid_foralls hDfOk.1 (hDfOk.1.sEq_mem_left hDfOk.2)
          fun xs hxs => ?_,
        semHasType_lams_of_isSetoid_foralls hDfOk.1 (hDfOk.1.sEq_mem_right hDfOk.2)
          fun xs hxs => ?_⟩
      · cases hxs with | @cons _ _ _ S _ hS hxs =>
        cases hxs with | @cons _ _ _ r _ hr hxs =>
        cases hxs with | @cons _ _ _ B _ hB hxs =>
        cases hxs with | @cons _ _ _ f _ hf hxs =>
        cases hxs with | @cons _ _ _ h _ hh hxs =>
        cases hxs with | @cons _ _ _ a _ ha hnil =>
        cases hnil
        have hS' : H.mem S (H.car (H.USetoid u hu)) := by
          simpa [evalExpr, VLevel.eval, v, evalSort_inBound H hu] using hS
        have hr' : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ =>
            H.USetoid 0 H.inBound_zero)) := by
          simpa [vQuotRelTy, evalExpr, VLevel.eval, v, evalSort_inBound H H.inBound_zero] using hr
        have hLiftConst : SemHasType H env.addQuot M' v
            [a, h, f, B, r, S] (teleTypes H M' v [] tele [S, r, B, f, h, a] ++ [])
            (.const vNameQuotLift [.param 0, .param 1])
            (evalExpr H M' v [] (VExpr.foralls liftTele (.bvar 3))) := by
          simp only [SemHasType, hLookupLift, ← hLiftTy]
          have hId : vQuotLiftType.instL [.param 0, .param 1] = vQuotLiftType := rfl
          rw [hId]; exact .refl
        have hTmLift : TeleMem H M' v [] liftTele
            (([VExpr.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, mkA]).map
              (evalExpr H M' v [a, h, f, B, r, S])) := by
          refine .cons hS (.cons hr (.cons hB (.cons hf (.cons hh (.cons ?_ .nil)))))
          simp only [evalExpr, VExpr.apps, List.foldl_cons, List.foldl_nil, VLevel.eval, v,
            List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, mkA]
          rw [hCanQ.1 u hu S r hS' hr', hCanQ.2 u hu S r a hS' hr' ha]
          exact H.quotClass_mem_car_sQuot ha
        have hEvHead : evalExpr H M' v [a, h, f, B, r, S]
            (.const vNameQuotLift [.param 0, .param 1]) = M'.val vNameQuotLift [u, w] := rfl
        have hApp := semHasType_apps_of_foralls (hLiftTy ▸ hLiftOk.1)
          (by rw [hEvHead, ← hLiftTy]; exact hLiftOk.2) hLiftConst hTmLift
        simpa [lhsBody, mkA, tele, M', v, evalExpr] using hApp
      · cases hxs with | @cons _ _ _ S _ hS hxs =>
        cases hxs with | @cons _ _ _ r _ hr hxs =>
        cases hxs with | @cons _ _ _ B _ hB hxs =>
        cases hxs with | @cons _ _ _ f _ hf hxs =>
        cases hxs with | @cons _ _ _ h _ hh hxs =>
        cases hxs with | @cons _ _ _ a _ ha hnil =>
        cases hnil
        have hS' : H.mem S (H.car (H.USetoid u hu)) := by
          simpa [evalExpr, VLevel.eval, v, evalSort_inBound H hu] using hS
        have hB' : H.mem B (H.car (H.USetoid w hw)) := by
          simpa [evalExpr, VLevel.eval, v, evalSort_inBound H hw] using hB
        have hRf : H.IsRespFam S (fun _ => B) :=
          ⟨H.isSetoid_of_mem_USetoid hS', fun _ _ => H.isSetoid_of_mem_USetoid hB',
           fun _ _ _ => rfl⟩
        exact ⟨S, fun _ => B, hRf, .refl, hf, ha,
          fun _ => by simp [teleTypes, evalExpr]; exact .refl⟩
    · -- `vQuotIndDefEq`
      rcases us with _ | ⟨u, _ | _⟩ <;> simp [vQuotIndDefEq] at hlen
      have hu : InBound u := hbudQ u hok
      have hDfOk := hMq.defeqs_ok vQuotIndDefEq [u]
        (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)) rfl (Or.inr ⟨rfl, hu⟩)
      have hIndOk := hMq.consts_ok vNameQuotInd ⟨1, vQuotIndType⟩ [u]
        hLookupInd rfl (Or.inr ⟨rfl, hu⟩)
      let v := fun i => ([u] : List Nat).getD i 0
      let quotApp2 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]
      let betaTy := VExpr.forallE quotApp2 (.sort .zero)
      let mkApp4 := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0]
      let allQuot := VExpr.forallE (.bvar 2) (.app (.bvar 1) mkApp4)
      let tele : List VExpr := [.sort (.param 0), vQuotRelTy, betaTy, allQuot, .bvar 3]
      let mkA := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0]
      let lhsBody := VExpr.apps (.const vNameQuotInd [.param 0])
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1, mkA]
      let quotApp4 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]
      let indTele : List VExpr := [.sort (.param 0), vQuotRelTy, betaTy, allQuot, quotApp4]
      have hIndTy : vQuotIndType = VExpr.foralls indTele (.app (.bvar 2) (.bvar 0)) := rfl
      refine ⟨semHasType_lams_of_isSetoid_foralls hDfOk.1 (hDfOk.1.sEq_mem_left hDfOk.2)
          fun xs hxs => ?_,
        semHasType_lams_of_isSetoid_foralls hDfOk.1 (hDfOk.1.sEq_mem_right hDfOk.2)
          fun xs hxs => ?_⟩
      · cases hxs with | @cons _ _ _ S _ hS hxs =>
        cases hxs with | @cons _ _ _ r _ hr hxs =>
        cases hxs with | @cons _ _ _ β _ hβ hxs =>
        cases hxs with | @cons _ _ _ h _ hh hxs =>
        cases hxs with | @cons _ _ _ a _ ha hnil =>
        cases hnil
        have hS' : H.mem S (H.car (H.USetoid u hu)) := by
          simpa [evalExpr, VLevel.eval, v, evalSort_inBound H hu] using hS
        have hr' : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ =>
            H.USetoid 0 H.inBound_zero)) := by
          simpa [vQuotRelTy, evalExpr, VLevel.eval, v, evalSort_inBound H H.inBound_zero] using hr
        have hIndConst : SemHasType H env.addQuot M' v
            [a, h, β, r, S] (teleTypes H M' v [] tele [S, r, β, h, a] ++ [])
            (.const vNameQuotInd [.param 0])
            (evalExpr H M' v [] (VExpr.foralls indTele (.app (.bvar 2) (.bvar 0)))) := by
          simp only [SemHasType, hLookupInd, ← hIndTy]
          have hId : vQuotIndType.instL [.param 0] = vQuotIndType := rfl
          rw [hId]; exact .refl
        have hTmInd : TeleMem H M' v [] indTele
            (([VExpr.bvar 4, .bvar 3, .bvar 2, .bvar 1, mkA]).map
              (evalExpr H M' v [a, h, β, r, S])) := by
          refine .cons hS (.cons hr (.cons hβ (.cons hh (.cons ?_ .nil))))
          simp only [evalExpr, VExpr.apps, List.foldl_cons, List.foldl_nil, VLevel.eval, v,
            List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, mkA, quotApp4]
          rw [hCanQ.1 u hu S r hS' hr', hCanQ.2 u hu S r a hS' hr' ha]
          exact H.quotClass_mem_car_sQuot ha
        have hEvHead : evalExpr H M' v [a, h, β, r, S] (.const vNameQuotInd [.param 0]) =
            M'.val vNameQuotInd [u] := rfl
        have hApp := semHasType_apps_of_foralls (hIndTy ▸ hIndOk.1)
          (by rw [hEvHead, ← hIndTy]; exact hIndOk.2) hIndConst hTmInd
        simpa [lhsBody, mkA, tele, betaTy, quotApp2, allQuot, mkApp4, M', v, evalExpr] using hApp
      · cases hxs with | @cons _ _ _ S _ hS hxs =>
        cases hxs with | @cons _ _ _ r _ hr hxs =>
        cases hxs with | @cons _ _ _ β _ hβ hxs =>
        cases hxs with | @cons _ _ _ h _ hh hxs =>
        cases hxs with | @cons _ _ _ a _ ha hnil =>
        cases hnil
        have hS' : H.mem S (H.car (H.USetoid u hu)) := by
          simpa [evalExpr, VLevel.eval, v, evalSort_inBound H hu] using hS
        have hr' : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ =>
            H.USetoid 0 H.inBound_zero)) := by
          simpa [vQuotRelTy, evalExpr, VLevel.eval, v, evalSort_inBound H H.inBound_zero] using hr
        have hBetaResp : H.IsRespFam (H.sQuot S r) (fun _ => H.USetoid 0 H.inBound_zero) :=
          ⟨H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS') r,
           fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
        have hβ' : H.mem β (H.car (H.sPi (H.sQuot S r) fun _ => H.USetoid 0 H.inBound_zero)) := by
          have h1 : H.mem β (H.car (H.sPi (H.rawApp (H.rawApp (M'.val vNameQuot [u]) S) r)
              fun _ => H.USetoid 0 H.inBound_zero)) := by
            simpa [betaTy, quotApp2, VExpr.apps, evalExpr, VLevel.eval, v, M',
              evalSort_inBound H H.inBound_zero] using hβ
          rwa [hCanQ.1 u hu S r hS' hr'] at h1
        have hβraw := (H.mem_car_sPi hBetaResp).mp hβ'
        have hAllResp : H.IsRespFam S (fun x => H.rawApp β
            (H.rawApp (H.rawApp (H.rawApp (M'.val vNameQuotMk [u]) S) r) x)) := by
          refine ⟨H.isSetoid_of_mem_USetoid hS', fun x hx => ?_, fun x1 x2 hx12 => ?_⟩
          · dsimp only; rw [hCanQ.2 u hu S r x hS' hr' hx]
            exact H.isSetoid_of_mem_USetoid
              ((H.mem_rawPi.mp hβraw.1).2 (H.quotClass S r x) (H.quotClass_mem_car_sQuot hx))
          · dsimp only
            have h1 := (H.isSetoid_of_mem_USetoid hS').sEq_mem_left hx12
            have h2 := (H.isSetoid_of_mem_USetoid hS').sEq_mem_right hx12
            rw [hCanQ.2 u hu S r x1 hS' hr' h1, hCanQ.2 u hu S r x2 hS' hr' h2]
            have hqEq : H.sEq (H.sQuot S r) (H.quotClass S r x1) (H.quotClass S r x2) := by
              rw [SemHierarchy.sQuot, H.sEq_sDisc]
              exact ⟨H.mem_image.mpr ⟨x1, h1, rfl⟩,
                H.quotClass_eq_of_eqvGen (.base (Or.inl hx12))⟩
            exact (H.sEq_USetoid.mp (hβraw.2 _ _ hqEq)).2
        exact ⟨S, fun x => H.rawApp β
            (H.rawApp (H.rawApp (H.rawApp (M'.val vNameQuotMk [u]) S) r) x),
          hAllResp, by simp [evalExpr, VExpr.apps, M']; exact .refl,
          by simpa [VExpr.apps, evalExpr, VLevel.eval, M'] using hh, ha,
          fun _ => by simp [teleTypes, evalExpr, VExpr.apps, VLevel.eval, M']; exact .refl⟩

/-! ## 3. `DefEqSemHasType` Preservation for `VInductDecl.addInduct` -/

theorem teleTypes_getElem_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} :
    ∀ {ρ0 : List H.Val} {tele : List VExpr} {xs : List H.Val}
      (htm : TeleMem H M v ρ0 tele xs) (k : Nat) (hk : k < tele.length),
      (teleTypes H M v ρ0 tele xs)[tele.length - 1 - k]'(by rw [teleTypes_length htm]; omega) =
        evalExpr H M v ((xs.take k).reverse ++ ρ0) tele[k]
  | _, [], _, .nil, _, hk => by cases hk
  | ρ0, A :: rest, x :: ys, .cons hx htl, k, hk => by
    cases k with
    | zero =>
      simp only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel, teleTypes, List.take_zero,
        List.reverse_nil, List.nil_append, List.getElem_cons_zero]
      rw [List.getElem_append_right (by rw [teleTypes_length htl]; exact Nat.le_refl _)]
      simp [teleTypes_length htl]
    | succ m =>
      have hm : m < rest.length := Nat.lt_of_succ_lt_succ hk
      have hlt : rest.length - 1 - m < (teleTypes H M v (x :: ρ0) rest ys).length := by
        rw [teleTypes_length htl]; omega
      have hidx : (A :: rest).length - 1 - (m + 1) = rest.length - 1 - m := by
        simp only [List.length_cons]; omega
      simp only [teleTypes, hidx]
      rw [List.getElem_append_left hlt, teleTypes_getElem_eq htl m hm]
      simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]

theorem recTypeExpr_noRec {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) :
    (decl.recTypeExpr d decl.types[d]).hasConst
      (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false := by
  unfold VInductDecl.recTypeExpr
  apply hasConst_foralls
  · intro a ha
    rcases List.mem_append.mp ha with ha1 | ha2
    · rcases List.mem_append.mp ha1 with ha1a | ha1b
      · rcases List.mem_append.mp ha1a with h1 | h3
        · rcases List.mem_append.mp h1 with hPmem | hMmem
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hPmem
            rw [hasConst_shiftRec]
            exact hasConst_noRec_of_indOnly hwf (decl_params_levelWF_and_indOnly huses hwf e he).2
          · obtain ⟨d', hd', rfl⟩ := List.mem_iff_getElem.mp hMmem
            simp only [VInductDecl.motiveTele, List.length_mapIdx] at hd'
            simp only [VInductDecl.motiveTele, List.getElem_mapIdx, hasConst_liftN]
            exact motiveBase_noRec huses hwf hd'
        · obtain ⟨mi, hmi, rfl⟩ := List.mem_iff_getElem.mp h3
          simp only [VInductDecl.minorTele, List.length_mapIdx] at hmi
          obtain ⟨d', hd', ci', hci', hallEq⟩ := allCtors_getElem_spec decl hmi
          simp only [VInductDecl.minorTele, List.getElem_mapIdx, hallEq, hasConst_liftN]
          exact minorBase_noRec huses hwf hd' hci'
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha1b
        simp only [List.length_mapIdx] at hj
        simp only [List.getElem_mapIdx, hasConst_liftN, hasConst_shiftRec]
        exact hasConst_noRec_of_indOnly hwf
          (decl_indices_levelWF_and_indOnly huses hwf hd _ (List.getElem_mem hj)).2
    · simp only [List.mem_singleton] at ha2; subst ha2
      have hIndNo :
          (decl.types.map fun it => it.name.mkRec).contains decl.types[d].name = false := by
        cases h0 : (decl.types.map fun it => it.name.mkRec).contains decl.types[d].name with
        | false => rfl
        | true => exact False.elim (ind_not_rec_name hwf hd (List.contains_iff_mem.mp h0))
      apply hasConst_apps
        (show (VExpr.const decl.types[d].name decl.indLvlsInRec).hasConst
          (fun n => (decl.types.map fun it => it.name.mkRec).contains n) = false from hIndNo)
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hasConst_bvars _ _ _ x h1
      · exact hasConst_bvars _ _ _ x h2
  · apply hasConst_apps rfl
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hasConst_bvars _ _ _ a h1
    · simp only [List.mem_singleton] at h2; subst h2; rfl

theorem ctorTypeExpr_indOnly {env : VEnv} {decl : VInductDecl}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    {d : Nat} (hd : d < decl.types.length) {ci : Nat} (hci : ci < decl.types[d].ctors.length) :
    (decl.ctorTypeExpr decl.types[d] decl.types[d].ctors[ci]).hasConst
      (fun n => ((decl.addIndTypes env).constants n).isNone) = false := by
  unfold VInductDecl.ctorTypeExpr
  apply hasConst_foralls
  · intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact (decl_params_levelWF_and_indOnly huses hwf a h1).2
    · exact ((decl_ctorFields_levelWF_and_indOnly huses hwf hd hci).1 a h2).2
  · apply hasConst_apps (by simp [VExpr.hasConst, addIndTypes_lookup_getElem hwf hd])
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hasConst_bvars _ _ _ a h1
    · exact ((decl_ctorFields_levelWF_and_indOnly huses hwf hd hci).2 a h2).2

theorem vCtorFieldsWFB_fieldSort_inBound {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {envInd : VEnv} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      VCtorFieldsWFB InBound bud decl envInd v fi Γ fs ss →
      ∀ (i : Nat) (_hi : i < fs.length),
        ∃ hiS : i < ss.length, InBound ((ss[i]'hiS).eval v)
  | _, _, _, _, .nil, _, hi => by cases hi
  | _, _, _, _, .cons _ _ hBs _ _ _, 0, _ => ⟨Nat.zero_lt_succ _, hBs⟩
  | _, _, _, _, .cons _ _ _ _ _ hrest, k + 1, hk =>
    let ⟨hkS, hB⟩ := vCtorFieldsWFB_fieldSort_inBound hrest k (Nat.lt_of_succ_lt_succ hk)
    ⟨Nat.succ_lt_succ hkS, hB⟩

theorem evalExpr_bvars_slice {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) {pre mid post : List H.Val} :
    (VExpr.bvars mid.length pre.length).map
      (evalExpr H M v (pre ++ mid.reverse ++ post)) = mid := by
  rw [evalExpr_bvars H M v _ mid.length pre.length (by simp),
    List.append_assoc, List.drop_left' rfl, List.take_left' (by simp), List.reverse_reverse]

theorem evalExpr_const_params {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {us : List Nat} {n : Nat} (hlen : us.length = n)
    (ρ : List H.Val) (nm : VName) :
    evalExpr H M (fun i => us.getD i 0) ρ (.const nm (VLevel.params n)) = M.val nm us := by
  simp only [evalExpr]
  congr 1
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i hi1 hi2
  simp only [List.getElem_map, VLevel.params, List.getElem_range, VLevel.eval,
    List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]

theorem unitEqDefEq_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hunit : decl.unitEqDefEq? = some df)
    (hlen : us.length = df.uvars) (hok : okInd us) :
    let v := fun i => us.getD i 0
    let M_rec := addInductInterp H M decl
    let env' := decl.addInduct env
    SemHasType H env' M_rec v [] [] df.lhs (evalExpr H M_rec v [] df.type) ∧
    SemHasType H env' M_rec v [] [] df.rhs (evalExpr H M_rec v [] df.type) := by
  intro v M_rec env'
  have hOk := unitEqDefEq_ok hcl huses hM hwfb hunit hlen hok
  unfold VInductDecl.unitEqDefEq? at hunit
  cases hu : decl.isUnitStruct with
  | false => simp [hu] at hunit
  | true =>
    simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit
    cases hts : decl.types with
    | nil => rw [hts] at hunit; cases hunit
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at hunit; cases hunit
      | nil =>
        rw [hts] at hunit; dsimp only at hunit
        injection hunit with hdfEq; subst hdfEq
        let P := decl.numParams
        let indApp0 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 0)
        let indApp1 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 1)
        let indApp2 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 2)
        let tele := decl.params ++ [indApp0, indApp1]
        have hLiftApps : ∀ n d,
            (VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P d)).liftN n 0 =
            VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P (d + n)) := by
          intro n d
          have h1 : ∀ (f : VExpr) (as : List VExpr),
              (VExpr.apps f as).liftN n 0 = VExpr.apps (f.liftN n 0) (as.map (·.liftN n 0)) := by
            intro f as; induction as generalizing f with
            | nil => rfl
            | cons a rs ih => exact ih (.app f a)
          have h2 : ∀ m, (VExpr.bvars m d).map (·.liftN n 0) = VExpr.bvars m (d + n) := by
            intro m; induction m with
            | zero => rfl
            | succ k ih =>
              simp only [VExpr.bvars, List.map_cons, VExpr.liftN, Nat.zero_le, ↓reduceIte, ih]
              congr 2; omega
          rw [h1, h2]; rfl
        have hEq0 : ∀ a b (ps : List H.Val),
            evalExpr H M_rec v (b :: a :: ps.reverse) indApp2 =
            evalExpr H M_rec v ps.reverse indApp0 := fun a b ps => by
          have hl := evalExpr_liftN H M_rec v indApp0 [] [b, a] ps.reverse
          simpa [indApp0, indApp2, hLiftApps] using hl
        have hEq1 : ∀ a b (ps : List H.Val),
            evalExpr H M_rec v (b :: a :: ps.reverse) indApp2 =
            evalExpr H M_rec v (a :: ps.reverse) indApp1 := fun a b ps => by
          have hl := evalExpr_liftN H M_rec v indApp1 [] [b] (a :: ps.reverse)
          simpa [indApp1, indApp2, hLiftApps] using hl
        refine ⟨semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_left hOk.2)
            fun xs hxs => ?_,
          semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_right hOk.2)
            fun xs hxs => ?_⟩
        · obtain ⟨ps, ab, rfl, hps, hab⟩ := teleMem_split_append hxs
          cases hab with | @cons _ _ _ a _ ha hab =>
          cases hab with | @cons _ _ _ b _ hb hnil =>
          cases hnil
          intro hi'
          have hta := teleTypes_append hps (t2 := [indApp0, indApp1]) (x2 := [a, b])
          simp only [teleTypes, List.append_nil, List.cons_append, List.nil_append] at hta
          have hEq : (teleTypes H M_rec v [] (decl.params ++ [indApp0, indApp1]) (ps ++ [a, b]) ++
              [])[1]'hi' = evalExpr H M_rec v ps.reverse indApp0 := by
            simp only [List.append_nil, hta, List.getElem_cons_succ, List.getElem_cons_zero]
          dsimp only [indApp0, indApp1] at hEq
          rw [hEq]
          simp only [List.append_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append]
          change TypeCompat H (evalExpr H M_rec v (b :: a :: ps.reverse) indApp2)
            (evalExpr H M_rec v ps.reverse indApp0)
          rw [hEq0 a b ps]; exact .refl
        · obtain ⟨ps, ab, rfl, hps, hab⟩ := teleMem_split_append hxs
          cases hab with | @cons _ _ _ a _ ha hab =>
          cases hab with | @cons _ _ _ b _ hb hnil =>
          cases hnil
          intro hi'
          have hta := teleTypes_append hps (t2 := [indApp0, indApp1]) (x2 := [a, b])
          simp only [teleTypes, List.append_nil, List.cons_append, List.nil_append] at hta
          have hEq : (teleTypes H M_rec v [] (decl.params ++ [indApp0, indApp1]) (ps ++ [a, b]) ++
              [])[0]'hi' = evalExpr H M_rec v (a :: ps.reverse) indApp1 := by
            simp only [List.append_nil, hta, List.getElem_cons_zero]
          dsimp only [indApp0, indApp1] at hEq
          rw [hEq]
          simp only [List.append_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append]
          change TypeCompat H (evalExpr H M_rec v (b :: a :: ps.reverse) indApp2)
            (evalExpr H M_rec v (a :: ps.reverse) indApp1)
          rw [hEq1 a b ps]; exact .refl

theorem structEtaDefEq_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (heta : decl.structEtaDefEq? = some df)
    (hlen : us.length = df.uvars) (hok : okInd us) :
    let v := fun i => us.getD i 0
    let M_rec := addInductInterp H M decl
    let env' := decl.addInduct env
    SemHasType H env' M_rec v [] [] df.lhs (evalExpr H M_rec v [] df.type) ∧
    SemHasType H env' M_rec v [] [] df.rhs (evalExpr H M_rec v [] df.type) := by
  intro v M_rec env'
  have hOk := structEtaDefEq_ok hcl huses hM hsub hwfb heta hlen hok
  unfold VInductDecl.structEtaDefEq? at heta
  cases hcond : (decl.isNonRecStruct && decl.largeElim) with
  | false => simp [hcond] at heta
  | true =>
    simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
    rw [Bool.and_eq_true] at hcond
    obtain ⟨hNonRecS, hle⟩ := hcond
    cases hts : decl.types with
    | nil => rw [hts] at heta; cases heta
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at heta; cases heta
      | nil =>
        rw [hts] at heta; dsimp only at heta
        cases hcs : it.ctors with
        | nil => rw [hcs] at heta; cases heta
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at heta; cases heta
          | nil =>
            rw [hcs] at heta; dsimp only at heta
            injection heta with hdfEq; subst hdfEq
            have hnoRec : decl.isRec = false := by
              unfold VInductDecl.isNonRecStruct at hNonRecS
              rw [Bool.and_eq_true] at hNonRecS
              exact Bool.eq_false_iff.mpr (by simpa using hNonRecS.1)
            have hidxs : it.indices = [] := by
              unfold VInductDecl.isNonRecStruct at hNonRecS
              rw [hts, Bool.and_eq_true, Bool.and_eq_true] at hNonRecS
              exact List.isEmpty_iff.mp hNonRecS.2.1
            have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
            have hit0 : decl.types[0]'hd0 = it := by simp [hts]
            have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by
              rw [hit0, hcs]; exact Nat.zero_lt_one
            have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
            obtain ⟨hNoOcc, _⟩ := nonRec_fields_noOcc hnoRec
              (by rw [hts]; exact List.mem_cons_self) (by rw [hcs]; exact List.mem_cons_self)
            have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
            have hP_meta := decl_params_levelWF_and_indOnly huses hwfb.wf
            have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
            rw [hc0] at hF_meta
            let P := decl.numParams
            let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
            let M_ctors := addCtorsInterp H M M_ind decl
            let indApp0 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 0)
            let indApp1 := VExpr.apps (.const it.name decl.indLvls) (VExpr.bvars P 1)
            let tele := decl.params ++ [indApp0]
            have hCtorLook : env'.constants c.name = some ⟨decl.uvars, decl.ctorTypeExpr it c⟩ := by
              have h0 := (addInduct_const_lookup hwfb.wf).2.1 0 hd0 0 hci0
              rw [hc0, hit0] at h0; exact h0
            have hCtorIndOnly := ctorTypeExpr_indOnly huses hwfb.wf hd0 hci0
            rw [hc0, hit0] at hCtorIndOnly
            have hCtorTyEq : evalExpr H M_rec v [] (decl.ctorTypeExpr it c) =
                evalExpr H M_ind v [] (decl.ctorTypeExpr it c) :=
              (evalExpr_addInductInterp_noRec v []
                (hasConst_noRec_of_indOnly hwfb.wf hCtorIndOnly)).trans
                (evalExpr_addCtorsInterp_indOnly hwfb.wf v [] hCtorIndOnly)
            have hCtorValEq : M_rec.val c.name us = M_ctors.val c.name us :=
              addInductInterp_not_rec (hc0 ▸ ctor_not_rec_name hwfb.wf hd0 hci0)
            have hCtorOk := ctor_typing_ok hcl huses hM hsub hwfb hlen hok hd0 hci0
            dsimp only at hCtorOk; rw [hc0, hit0] at hCtorOk
            have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' =>
                it'.ctors.map VInductCtor.name := by
              have hnd := hwfb.wf.names_nodup
              simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
              intro hm
              exact hnd.1.2.2 it.name
                (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩) it.name hm rfl
            have hIndNotRec : it.name ∉ decl.types.map fun it' => it'.name.mkRec := by
              have h0 := ind_not_rec_name hwfb.wf hd0; rwa [hit0] at h0
            have hLiftInd : indApp0.liftN 1 0 = indApp1 := by
              have h1 : ∀ (f : VExpr) (as : List VExpr),
                  (VExpr.apps f as).liftN 1 0 =
                    VExpr.apps (f.liftN 1 0) (as.map (·.liftN 1 0)) := by
                intro f as; induction as generalizing f with
                | nil => rfl
                | cons a rs ih => exact ih (.app f a)
              have h2 : ∀ m, (VExpr.bvars m 0).map (·.liftN 1 0) = VExpr.bvars m 1 := by
                intro m; induction m with
                | zero => rfl
                | succ k ih =>
                  simp only [VExpr.bvars, List.map_cons, VExpr.liftN, Nat.zero_le, ↓reduceIte, ih]
                  congr 2; omega
              dsimp only [indApp0, indApp1]; rw [h1, h2]; rfl
            refine ⟨semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_left hOk.2)
                fun xs hxs => ?_,
              semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_right hOk.2)
                fun xs hxs => ?_⟩
            · obtain ⟨ps, ss, rfl, hps, hss⟩ := teleMem_split_append hxs
              cases hss with | @cons _ _ _ s _ hs hnil =>
              cases hnil
              intro hi'
              have hta := teleTypes_append hps (t2 := [indApp0]) (x2 := [s])
              simp only [teleTypes, List.append_nil, List.cons_append, List.nil_append] at hta
              have hEq : (teleTypes H M_rec v [] (decl.params ++ [indApp0]) (ps ++ [s]) ++
                  [])[0]'hi' = evalExpr H M_rec v ps.reverse indApp0 := by
                simp only [List.append_nil, hta, List.getElem_cons_zero]
              dsimp only [indApp0] at hEq
              rw [hEq]
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.append_nil]
              change TypeCompat H (evalExpr H M_rec v (s :: ps.reverse) indApp1)
                (evalExpr H M_rec v ps.reverse indApp0)
              have hl := evalExpr_liftN H M_rec v indApp0 [] [s] ps.reverse
              simp only [List.nil_append, List.singleton_append, List.length_nil,
                List.length_singleton, hLiftInd] at hl
              rw [hl]; exact .refl
            · obtain ⟨ps, ss, rfl, hps, hss⟩ := teleMem_split_append hxs
              cases hss with | @cons _ _ _ s _ hs hnil =>
              cases hnil
              have hPteleM : ∀ A ∈ decl.params, ∀ ρ',
                  evalExpr H M_rec v ρ' A = evalExpr H M v ρ' A := fun A hA ρ' =>
                (evalExpr_addInductInterp_noRec v ρ'
                  (hasConst_noRec_of_indOnly hwfb.wf (hP_meta A hA).2)).trans
                  ((evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ' (hP_meta A hA).2).trans
                    (evalExpr_addIndTypesInterp_noOcc v ρ' (hParamsNo A hA)))
              have hFteleM : ∀ A ∈ c.fields, ∀ ρ',
                  evalExpr H M_rec v ρ' A = evalExpr H M v ρ' A := fun A hA ρ' =>
                (evalExpr_addInductInterp_noRec v ρ'
                  (hasConst_noRec_of_indOnly hwfb.wf (hF_meta.1 A hA).2)).trans
                  ((evalExpr_addCtorsInterp_indOnly hwfb.wf v ρ' (hF_meta.1 A hA).2).trans
                    (evalExpr_addIndTypesInterp_noOcc v ρ' (hNoOcc A hA)))
              have hpsM : TeleMem H M v [] decl.params ps := teleMem_congr_M hPteleM hps
              have hCtorS : H.IsSetoid (evalExpr H M_rec v [] (decl.ctorTypeExpr it c)) := by
                rw [hCtorTyEq]; exact hCtorOk.1
              have hCtorM :
                  H.mem (evalExpr H M_rec v (s :: ps.reverse) (.const c.name decl.indLvls))
                  (H.car (evalExpr H M_rec v [] (decl.ctorTypeExpr it c))) := by
                rw [evalExpr_const_indLvls H M_rec decl hlen, hCtorValEq, hCtorTyEq]
                exact hCtorOk.2
              have hpsRel : TeleRel H M v [] [] decl.params ps ps := by
                have hSP :
                    H.IsSetoid (evalExpr H M v [] (VExpr.foralls decl.params (.sort .zero))) := by
                  have hPwf := (hwfb.ok_valid us hlen hok).2.1
                  have hgen : ∀ (Γ0 ts : List VExpr) (ρ0 : List H.Val),
                      CtxRel H M v Γ0 ρ0 ρ0 →
                      VTelescopeWFB InBound bud env decl.uvars v Γ0 ts →
                      H.IsSetoid (evalExpr H M v ρ0 (VExpr.foralls ts (.sort .zero))) := by
                    intro Γ0 ts ρ0 hΓ ht
                    induction ht generalizing ρ0 with
                    | nil =>
                      rw [VExpr.foralls, List.foldr_nil, evalExpr_sort_inBound H M v ρ0 .zero
                        H.inBound_zero]
                      exact H.isSetoid_USetoid 0 H.inBound_zero
                    | cons hBu hA _ ih =>
                      simp only [VExpr.foralls, List.foldr_cons, evalExpr]
                      have hsd := (hA.sound hcl hM hΓ).2.2
                      rw [evalExpr_sort_inBound H M v ρ0 _ hBu, H.sEq_USetoid] at hsd
                      have hAS := H.isSetoid_of_mem_USetoid hsd.1
                      apply H.isSetoid_sPi_of_resp
                      refine ⟨hAS, fun x hx => ih (x :: ρ0) (.cons hΓ rfl hAS (hAS.sEq_refl hx)),
                        fun x y hxy => ?_⟩
                      have hStep : ∀ (ts' : List VExpr) (Γ1 : List VExpr) (ρ1 ρ2 : List H.Val),
                          CtxRel H M v Γ1 ρ1 ρ2 →
                          VTelescopeWFB InBound bud env decl.uvars v Γ1 ts' →
                          evalExpr H M v ρ1 (VExpr.foralls ts' (.sort .zero)) =
                          evalExpr H M v ρ2 (VExpr.foralls ts' (.sort .zero)) := by
                        intro ts' Γ1 ρ1 ρ2 hG ht'
                        induction ht' generalizing ρ1 ρ2 with
                        | nil =>
                          simp only [VExpr.foralls, List.foldr_nil,
                            evalExpr_sort_inBound H M v _ .zero H.inBound_zero]
                        | cons hBu' hA' _ ih' =>
                          simp only [VExpr.foralls, List.foldr_cons, evalExpr]
                          have hs' := (hA'.sound hcl hM hG).2.2
                          rw [evalExpr_sort_inBound H M v ρ1 _ hBu', H.sEq_USetoid] at hs'
                          have hS' := H.isSetoid_of_mem_USetoid hs'.1
                          exact H.sPi_congr hs'.2 fun z hz =>
                            ih' (z :: ρ1) (z :: ρ2) (.cons hG hs'.2 hS' (hS'.sEq_refl hz))
                      exact hStep _ _ (x :: ρ0) (y :: ρ0) (.cons hΓ rfl hAS hxy) ‹_›
                  exact hgen [] decl.params [] .nil hPwf
                exact teleMem_to_teleRel hSP hpsM
              have hIndVal : evalExpr H M_rec v (ps.reverse ++ []) indApp0 =
                  indFamilyX H M decl 0 us ps.reverse [] := by
                rw [List.append_nil]
                dsimp only [indApp0]
                rw [evalExpr_apps_foldApps, evalExpr_const_indLvls H M_rec decl hlen,
                  addInductInterp_not_rec hIndNotRec, addCtorsInterp_not_ctor hNotCtor0]
                have hHead : M_ind.val it.name us =
                    curriedLam H M v [] (decl.params ++ []) fun fullRev =>
                      indFamilyX H M decl 0 us (fullRev.drop 0) (fullRev.take 0) := by
                  have hf0 := findIndIdx_getElem hwfb.wf hd0; rw [hit0] at hf0
                  dsimp only [M_ind, addIndTypesInterp]; rw [hf0]; dsimp only
                  rw [List.getElem?_eq_getElem hd0, hit0]; dsimp only; rw [hidxs]; rfl
                have hbP : (VExpr.bvars P 0).map (evalExpr H M_rec v ps.reverse) = ps := by
                  have h := evalExpr_bvars_slice H M_rec v (pre := []) (mid := ps) (post := [])
                  simpa [hpsRel.length_left, P, VInductDecl.numParams] using h
                rw [hHead, hbP, List.append_nil, foldApps_curriedLam H M v hpsRel,
                  List.append_nil, List.drop_zero, List.take_zero]
              have hsMem : H.mem s (H.car (indFamilyX H M decl 0 us ps.reverse [])) := by
                rwa [hIndVal] at hs
              obtain ⟨nrRev, hnr, hnrL, _, hTps, hSpec⟩ :=
                struct_elem_unpack hcl huses hM hsub hwfb hlen hok hts hidxs hcs hnoRec hle
                  hpsRel hsMem
              have hpEv : ∀ extra : List H.Val,
                  ((VExpr.bvars P 1).map fun p => p.liftN extra.length 0).map
                    (evalExpr H M_rec v (extra ++ (s :: ps.reverse))) = ps := by
                intro extra
                have hmap : ∀ m, (VExpr.bvars m 1).map (fun p => p.liftN extra.length 0) =
                    VExpr.bvars m (1 + extra.length) := by
                  intro m; induction m with
                  | zero => rfl
                  | succ k ih =>
                    simp only [VExpr.bvars, List.map_cons, VExpr.liftN, Nat.zero_le, ↓reduceIte, ih]
                    congr 2; omega
                rw [hmap P, evalExpr_bvars H M_rec v _ P (1 + extra.length)
                  (by simp [hpsRel.length_left, P, VInductDecl.numParams]; omega)]
                have hst : extra ++ (s :: ps.reverse) = (extra ++ [s]) ++ ps.reverse := by simp
                rw [hst, List.drop_left' (by simp; omega),
                  List.take_of_length_le (by simp [hpsRel.length_left, P, VInductDecl.numParams]),
                  List.reverse_reverse]
              have hStr : if decl.level.eval v = 0 then True
                  else s = H.pair (H.pair (H.pair (H.natVal 0) (H.natVal 0))
                    (encodeList H nrRev)) H.empty := by
                by_cases hlev0 : decl.level.eval v = 0
                · rw [ite_eq_left hlev0]; trivial
                · rw [ite_eq_right hlev0]; rw [ite_eq_right hlev0] at hSpec; exact hSpec.2.1
              have hProjs := evalExpr_mkStructProjs hcl huses hM hsub hwfb hlen hok hts hidxs hcs
                hnoRec hle hpsRel c.fields.length (Nat.le_refl _) (s :: ps.reverse)
                (VExpr.bvars P 1) (.bvar 0) s nrRev hpEv rfl hsMem hnr hStr
              rw [List.take_of_length_le (by rw [List.length_reverse, hnrL]; exact Nat.le_refl _)]
                at hProjs
              have hP1 : (VExpr.bvars P 1).map (evalExpr H M_rec v (s :: ps.reverse)) = ps := by
                have h := evalExpr_bvars_slice H M_rec v (pre := [s]) (mid := ps) (post := [])
                simpa [hpsRel.length_left, P, VInductDecl.numParams] using h
              have hTmCtor : TeleMem H M_rec v [] (decl.params ++ c.fields)
                  ((VExpr.bvars P 1 ++ mkStructProjs it.name c.fields c.fieldSorts
                    (VExpr.bvars P 1) decl.indLvls (.bvar 0) c.fields.length).map
                    (evalExpr H M_rec v (s :: ps.reverse))) := by
                rw [List.map_append, hP1, hProjs]
                exact teleMem_append hps (by
                  rw [List.append_nil]
                  exact teleMem_congr_M (fun A hA ρ' => (hFteleM A hA ρ').symm)
                    (teleMem_of_teleRel hTps))
              have hCtorConst : SemHasType H env' M_rec v (s :: ps.reverse)
                  (teleTypes H M_rec v [] tele (ps ++ [s]) ++ [])
                  (.const c.name decl.indLvls)
                  (evalExpr H M_rec v [] (decl.ctorTypeExpr it c)) := by
                simp only [SemHasType, hCtorLook]
                have hLwf : (decl.ctorTypeExpr it c).LevelWF decl.uvars :=
                  (hwfb.wf.synth_closed.2.1 it (by rw [hts]; exact List.mem_cons_self)
                    c (by rw [hcs]; exact List.mem_cons_self)).1
                rw [VInductDecl.indLvls, VExpr.instL_id hLwf]; exact .refl
              have hApp := semHasType_apps_of_foralls hCtorS hCtorM hCtorConst hTmCtor
              have hRetEq : evalExpr H M_rec v
                  (((VExpr.bvars P 1 ++ mkStructProjs it.name c.fields c.fieldSorts
                    (VExpr.bvars P 1) decl.indLvls (.bvar 0) c.fields.length).map
                    (evalExpr H M_rec v (s :: ps.reverse))).reverse ++ [])
                  (VExpr.apps (.const it.name decl.indLvls)
                    (VExpr.bvars P c.fields.length ++ c.indices)) =
                  evalExpr H M_rec v (s :: ps.reverse) indApp1 := by
                have hCIdxsEmpty : c.indices = [] := by
                  have h0 := (hwfb.ok_valid us hlen hok).2.2.2 it
                    (by rw [hts]; exact List.mem_cons_self)
                    c (by rw [hcs]; exact List.mem_cons_self)
                  cases hcI : c.indices with
                  | nil => rfl
                  | cons _ _ => have hia := h0.2; rw [hidxs, hcI] at hia; cases hia
                rw [List.append_nil, List.map_append, hP1, hProjs, List.reverse_append,
                  List.reverse_reverse, hCIdxsEmpty, List.append_nil]
                have hPnr : (VExpr.bvars P c.fields.length).map
                    (evalExpr H M_rec v (nrRev ++ ps.reverse)) = ps := by
                  have h := evalExpr_bvars_slice H M_rec v (pre := nrRev) (mid := ps) (post := [])
                  simpa [hnrL, hpsRel.length_left, P, VInductDecl.numParams] using h
                simp only [indApp1, evalExpr_apps_foldApps, hPnr, hP1, evalExpr]
              rw [hRetEq] at hApp
              have hRevEq : (ps ++ [s]).reverse ++ [] = s :: ps.reverse := by simp
              simpa [hRevEq, tele, P, indApp0, indApp1] using hApp

theorem paramsRec_teleRel_to_M {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {decl : VInductDecl} {us_rec : List Nat}
    (huses : EnvUsesOnlyDeclared env) (hwf : decl.WF env)
    (hlen : us_rec.length = decl.recUvars) {ps : List H.Val}
    (hps : TeleRel H (addInductInterp H M decl) (fun i => us_rec.getD i 0) [] []
      (decl.params.map decl.shiftRec) ps ps) :
    TeleRel H M (fun i => (usIndOfRec decl us_rec).getD i 0) [] [] decl.params ps ps := by
  let v_rec := fun i => us_rec.getD i 0
  let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  have hP_meta := decl_params_levelWF_and_indOnly huses hwf
  have hParamsNo := decl_params_hasIndOcc_false huses hwf
  have h1 : TeleRel H M_ind v_rec [] [] (decl.params.map decl.shiftRec) ps ps :=
    teleRel_congr_M (fun e he ρ => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      have hno : (decl.shiftRec a).hasConst (fun n => ((decl.addIndTypes env).constants n).isNone) =
          false := by rw [hasConst_shiftRec]; exact (hP_meta a ha).2
      exact (evalExpr_addInductInterp_noRec v_rec ρ (hasConst_noRec_of_indOnly hwf hno)).trans
        (evalExpr_addCtorsInterp_indOnly hwf v_rec ρ hno)) hps
  have h2 := (teleRel_shiftRec (M := M_ind) hlen (fun a ha => (hP_meta a ha).1)).mp h1
  exact teleRel_congr_M (fun a ha ρ => evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo a ha)) h2

private theorem kDefEq_eval_minor0_and_maj {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {us_rec : List Nat} {it : VInductType} {c : VInductCtor}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hlen : us_rec.length = decl.recUvars) (hok : okInd (usIndOfRec decl us_rec))
    (hts : decl.types = [it]) (hcs : it.ctors = [c])
    (hlev0 : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = 0)
    (hcFields : c.fields = []) :
    let v_rec := fun i => us_rec.getD i 0
    let v_ind := fun i => (usIndOfRec decl us_rec).getD i 0
    let M_rec := addInductInterp H M decl
    let ctorIdxs2 := c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)
    let ctorIdxs3 := ctorIdxs2.map (fun idx => idx.liftN 1 0)
    let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
      (VExpr.bvars decl.numParams 2 ++ ctorIdxs2)
    (∀ (ps : List H.Val) (m mn maj : H.Val),
      ctorIdxs3.map (evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse)) =
      c.indices.map (evalExpr H M v_ind ps.reverse)) ∧
    (∀ (ps : List H.Val) (m mn : H.Val),
      ctorIdxs2.map (evalExpr H M_rec v_rec (mn :: m :: ps.reverse)) =
      c.indices.map (evalExpr H M v_ind ps.reverse)) ∧
    (∀ (ps : List H.Val), TeleRel H M v_ind [] [] decl.params ps ps →
      TeleRel H M v_ind ps.reverse ps.reverse it.indices
        (c.indices.map (evalExpr H M v_ind ps.reverse))
        (c.indices.map (evalExpr H M v_ind ps.reverse))) ∧
    (∀ (ps : List H.Val) (m : H.Val), TeleRel H M v_ind [] [] decl.params ps ps →
      evalExpr H M_rec v_rec (m :: ps.reverse) (decl.minorBase 0 c) =
      foldApps H m (c.indices.map (evalExpr H M v_ind ps.reverse) ++ [H.empty])) ∧
    (∀ (ps : List H.Val) (m mn maj : H.Val), TeleRel H M v_ind [] [] decl.params ps ps →
      H.mem maj (H.car (evalExpr H M_rec v_rec (mn :: m :: ps.reverse) majorTy)) →
      maj = H.empty) := by
  intro v_rec v_ind M_rec ctorIdxs2 ctorIdxs3 majorTy
  have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
  have hit0 : decl.types[0]'hd0 = it := by simp [hts]
  have hci0 : 0 < (decl.types[0]'hd0).ctors.length := by rw [hit0, hcs]; exact Nat.zero_lt_one
  have hc0 : (decl.types[0]'hd0).ctors[0]'hci0 = c := by simp [hts, hcs]
  let us_ind := usIndOfRec decl us_rec
  have hlenInd : us_ind.length = decl.uvars := usIndOfRec_length decl hlen
  let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
  let M_ctors := addCtorsInterp H M M_ind decl
  have hParamsNo := decl_params_hasIndOcc_false huses hwfb.wf
  have hF_meta := decl_ctorFields_levelWF_and_indOnly huses hwfb.wf hd0 hci0
  rw [hc0] at hF_meta
  have hIt0No : ∀ A ∈ it.indices, decl.hasIndOcc A = false :=
    decl_indices_hasIndOcc_false huses hwfb.wf it (by rw [hts]; exact List.mem_cons_self)
  have hCIdxsNo := (hwfb.wf.ctors_wf it (by rw [hts]; exact List.mem_cons_self)
    c (by rw [hcs]; exact List.mem_cons_self)).2.1
  have hNotCtor0 : it.name ∉ decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name := by
    have hnd := hwfb.wf.names_nodup
    simp only [VInductDecl.allDeclaredNames, List.nodup_append] at hnd
    intro hm
    exact hnd.1.2.2 it.name
      (List.mem_map.mpr ⟨it, by rw [hts]; exact List.mem_cons_self, rfl⟩) it.name hm rfl
  have hIndNotRec : it.name ∉ decl.types.map fun it' => it'.name.mkRec := by
    have h0 := ind_not_rec_name hwfb.wf hd0; rwa [hit0] at h0
  have hRecsEmpty : decl.recFieldsOf c = [] := by
    simp [VInductDecl.recFieldsOf, hcFields, VInductDecl.recFieldsOf.go]
  have hEvalC2 : ∀ (ps : List H.Val) (m mn : H.Val),
      ctorIdxs2.map (evalExpr H M_rec v_rec (mn :: m :: ps.reverse)) =
      c.indices.map (evalExpr H M v_ind ps.reverse) := fun ps m mn => by
    simp only [ctorIdxs2, List.map_map]; apply List.map_congr_left; intro e he
    simp only [Function.comp_apply]
    have hl2 := evalExpr_liftN H M_rec v_rec (decl.shiftRec e) [] [mn, m] ps.reverse
    simp only [List.nil_append, List.cons_append, List.length_nil, List.length_cons] at hl2
    rw [hl2, evalExpr_addInductInterp_noRec v_rec _
      (by rw [hasConst_shiftRec]; exact hasConst_noRec_of_indOnly hwfb.wf (hF_meta.2 e he).2),
      evalExpr_shiftRec_eq hlen (hF_meta.2 e he).1,
      evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta.2 e he).2,
      evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
  have hEvalC3 : ∀ (ps : List H.Val) (m mn maj : H.Val),
      ctorIdxs3.map (evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse)) =
      c.indices.map (evalExpr H M v_ind ps.reverse) := fun ps m mn maj => by
    simp only [ctorIdxs3, List.map_map]; rw [← hEvalC2 ps m mn]
    apply List.map_congr_left; intro e _
    have hl1 := evalExpr_liftN H M_rec v_rec e [] [maj] (mn :: m :: ps.reverse)
    simpa only [Function.comp_apply, List.nil_append, List.singleton_append, List.length_nil,
      List.length_singleton] using hl1
  have hIdxRel : ∀ (ps : List H.Val), TeleRel H M v_ind [] [] decl.params ps ps →
      TeleRel H M v_ind ps.reverse ps.reverse it.indices
        (c.indices.map (evalExpr H M v_ind ps.reverse))
        (c.indices.map (evalExpr H M v_ind ps.reverse)) := fun ps hpsM => by
    have hcl1 : (decl.addIndTypes env).Closed :=
      VInductDecl.closed_addIndTypes hcl hwfb.wf.synth_closed
    have hMind : EnvModel H (addIndTypesBudget bud decl okInd) (decl.addIndTypes env) M_ind :=
      envModel_addIndTypes_final hcl huses hM hwfb
    have hctxP : CtxRel H M_ind v_ind decl.params.reverse ps.reverse ps.reverse := by
      have h0 := (teleRel_congr_M (M1 := M) (M2 := M_ind) (fun e he ρ =>
        (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsM).toCtxRel .nil
      simpa [List.append_nil] using h0
    have hctorsWfb := (hwfb.ok_valid us_ind hlenInd hok).2.2.2 it
      (by rw [hts]; exact List.mem_cons_self) c (by rw [hcs]; exact List.mem_cons_self)
    have hIdxRel0 := vIndexArgsWFB_teleRel hcl1 hMind (F := 0) hctxP
      (by simp [hpsM.length_left, VInductDecl.numParams])
      (by simp [hpsM.length_left, VInductDecl.numParams]) rfl rfl
      (by simpa [VInductDecl.numParams] using hpsM.length_left)
      (by simpa [VInductDecl.numParams] using hpsM.length_left)
      (hcFields ▸ hctorsWfb.2)
      (fun k hk => by
        have h0 := vTelescopeWF_closedN hcl (hwfb.wf.indices_wf it
          (by rw [hts]; exact List.mem_cons_self)) k hk
        simpa [VInductDecl.numParams] using h0)
    have h1 := teleRel_congr_M (fun e he ρ =>
      evalExpr_addIndTypesInterp_noOcc v_ind ρ (hIt0No e he)) hIdxRel0
    have hm : c.indices.map (evalExpr H M_ind v_ind ps.reverse) =
        c.indices.map (evalExpr H M v_ind ps.reverse) :=
      List.map_congr_left fun e he => evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)
    simpa [List.map_nil, List.reverse_nil, List.nil_append, hm] using h1
  refine ⟨hEvalC3, hEvalC2, hIdxRel, ?_, ?_⟩
  · intro ps m hpsM
    have hminNo : (decl.minorBase 0 c).hasConst (fun n => (decl.types.map fun it' =>
        it'.name.mkRec).contains n) = false := by
      have h := minorBase_noRec huses hwfb.wf hd0 hci0; rwa [hc0] at h
    rw [evalExpr_addInductInterp_noRec v_rec _ hminNo]
    simp only [VInductDecl.minorBase, hcFields, hRecsEmpty, hts, List.mapIdx_nil, List.append_nil,
      List.length_nil, List.length_cons, Nat.add_zero, Nat.sub_zero, Nat.zero_add,
      VExpr.foralls, List.foldr_nil, evalExpr_apps_foldApps, List.map_append, List.map_singleton]
    have hm0 : evalExpr H M_ctors v_rec (m :: ps.reverse) (.bvar 0) = m := rfl
    rw [hm0]; congr 1; congr 1
    · rw [List.map_map]; apply List.map_congr_left; intro e he
      simp only [Function.comp_apply, VExpr.liftN_zero]
      have hl := evalExpr_liftN H M_ctors v_rec (decl.shiftRec e) [] [m] ps.reverse
      simp only [List.nil_append, List.singleton_append, List.length_nil, List.length_cons] at hl
      rw [hl, evalExpr_shiftRec_eq hlen (hF_meta.2 e he).1,
        evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind _ (hF_meta.2 e he).2,
        evalExpr_addIndTypesInterp_noOcc v_ind _ (hCIdxsNo e he)]
    · congr 1
      rw [evalExpr_const_indLvlsInRec hlen, ← hc0, addCtorsInterp_ctor_val hwfb.wf hd0 hci0 us_ind]
      simp only [hc0, hcFields, List.append_nil, VExpr.bvars, List.map_nil]
      have hbP : (VExpr.bvars decl.numParams 1).map
          (evalExpr H M_ctors v_rec (m :: ps.reverse)) = ps := by
        have h := evalExpr_bvars_slice H M_ctors v_rec (pre := [m]) (mid := ps) (post := [])
        simpa [hpsM.length_left, VInductDecl.numParams] using h
      rw [hbP]
      have hpInd : TeleRel H M_ind v_ind [] [] decl.params ps ps :=
        teleRel_congr_M (fun e he ρ =>
          (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hParamsNo e he)).symm) hpsM
      rw [foldApps_curriedLam H M_ind v_ind hpInd, ite_eq_left hlev0]
  · intro ps m mn maj hpsM hmaj
    have hmt : evalExpr H M_rec v_rec (mn :: m :: ps.reverse) majorTy =
        indFamilyX H M decl 0 us_ind ps.reverse
          (c.indices.map (evalExpr H M v_ind ps.reverse)).reverse := by
      dsimp only [majorTy]
      rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen,
        addInductInterp_not_rec hIndNotRec, addCtorsInterp_not_ctor hNotCtor0,
        List.map_append, hEvalC2 ps m mn]
      have hbP : (VExpr.bvars decl.numParams 2).map
          (evalExpr H M_rec v_rec (mn :: m :: ps.reverse)) = ps := by
        have h := evalExpr_bvars_slice H M_rec v_rec (pre := [mn, m]) (mid := ps) (post := [])
        simpa [hpsM.length_left, VInductDecl.numParams] using h
      rw [hbP]
      have hHead : M_ind.val it.name us_ind =
          curriedLam H M v_ind [] (decl.params ++ it.indices) fun fullRev =>
            indFamilyX H M decl 0 us_ind (fullRev.drop it.indices.length)
              (fullRev.take it.indices.length) := by
        have hf0 := findIndIdx_getElem hwfb.wf hd0; rw [hit0] at hf0
        dsimp only [M_ind, addIndTypesInterp]; rw [hf0]; dsimp only
        rw [List.getElem?_eq_getElem hd0, hit0]
      rw [hHead]
      have hPI := hpsM.append (by rw [List.append_nil]; exact hIdxRel ps hpsM)
      rw [foldApps_curriedLam H M v_ind hPI, List.append_nil, List.reverse_append,
        List.drop_left' (by simp [(hIdxRel ps hpsM).length_left]),
        List.take_left' (by simp [(hIdxRel ps hpsM).length_left])]
    rw [hmt] at hmaj
    dsimp only [indFamilyX] at hmaj
    rw [ite_eq_left hlev0] at hmaj
    unfold propOfPred at hmaj; split at hmaj
    · rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at hmaj
      exact hmaj
    · rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hmaj
      exact False.elim (H.not_mem_empty _ hmaj)

theorem kDefEq_semHasType {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H} {decl : VInductDecl}
    {okInd : List Nat → Prop} {df : VDefEq} {us_rec : List Nat}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hsub : DefEqSubtermOk H bud env M)
    (hwfb : InductWFB InBound bud env decl okInd)
    (hk : decl.kDefEq? = some df)
    (hlen : us_rec.length = df.uvars)
    (hok : okInd (usIndOfRec decl us_rec))
    (hBelim : InBound (elimUnivOfRec decl us_rec)) :
    let v_rec := fun i => us_rec.getD i 0
    let M_rec := addInductInterp H M decl
    let env' := decl.addInduct env
    SemHasType H env' M_rec v_rec [] [] df.lhs (evalExpr H M_rec v_rec [] df.type) ∧
    SemHasType H env' M_rec v_rec [] [] df.rhs (evalExpr H M_rec v_rec [] df.type) := by
  intro v_rec M_rec env'
  have hOk := kDefEq_ok hcl huses hM hsub hwfb hk hlen hok hBelim
  unfold VInductDecl.kDefEq? at hk
  cases hisK : decl.isK with
  | false => simp [hisK] at hk
  | true =>
    simp only [hisK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
    cases hts : decl.types with
    | nil => rw [hts] at hk; cases hk
    | cons it rest =>
      cases rest with
      | cons _ _ => rw [hts] at hk; cases hk
      | nil =>
        rw [hts] at hk; dsimp only at hk
        cases hcs : it.ctors with
        | nil => rw [hcs] at hk; cases hk
        | cons c restC =>
          cases restC with
          | cons _ _ => rw [hcs] at hk; cases hk
          | nil =>
            rw [hcs] at hk; dsimp only at hk
            injection hk with hdfEq; subst hdfEq
            have hd0 : 0 < decl.types.length := by rw [hts]; exact Nat.zero_lt_one
            have hit0 : decl.types[0]'hd0 = it := by simp [hts]
            have hIsK : decl.IsKTarget := hwfb.wf.isK_iff.mp hisK
            have hlev0 : decl.level.eval (fun i => (usIndOfRec decl us_rec).getD i 0) = 0 :=
              hIsK.1 _
            have hcFields : c.fields = [] := by
              have h2 := hIsK.2; rw [hts] at h2; dsimp only at h2; rw [hcs] at h2; exact h2
            let us_ind := usIndOfRec decl us_rec
            let v_ind := fun i => us_ind.getD i 0
            let P := decl.numParams
            let M_ind := addIndTypesInterp H M decl (indFamilyX H M decl)
            let M_ctors := addCtorsInterp H M M_ind decl
            let paramsRec := decl.params.map decl.shiftRec
            let motive0 := decl.motiveBase it
            let minor0 := decl.minorBase 0 c
            let ctorIdxs2 := c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)
            let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
              (VExpr.bvars P 2 ++ ctorIdxs2)
            let tele := paramsRec ++ [motive0, minor0, majorTy]
            let ctorIdxs3 := ctorIdxs2.map (fun idx => idx.liftN 1 0)
            obtain ⟨hEvalCIdxs3, hEvalCIdxs2, hIdxRelFn, hEvalMinor0, hMajEq⟩ :=
              kDefEq_eval_minor0_and_maj hcl huses hM hwfb hlen hok hts hcs hlev0 hcFields
            have hRecNoRec := recTypeExpr_noRec huses hwfb.wf hd0
            rw [hit0] at hRecNoRec
            have hRecOk := rec_typing_ok hcl huses hM hsub hwfb hlen hok hBelim hd0
            dsimp only at hRecOk; rw [hit0] at hRecOk
            have hRecTyEq : evalExpr H M_rec v_rec [] (decl.recTypeExpr 0 it) =
                evalExpr H M_ctors v_rec [] (decl.recTypeExpr 0 it) :=
              evalExpr_addInductInterp_noRec v_rec [] hRecNoRec
            have hRecLook : env'.constants it.name.mkRec =
                some ⟨decl.recUvars, decl.recTypeExpr 0 it⟩ := by
              have h0 := (addInduct_const_lookup hwfb.wf).2.2 0 hd0; rwa [hit0] at h0
            have hI_meta := decl_indices_levelWF_and_indOnly huses hwfb.wf hd0
            rw [hit0] at hI_meta
            have hIt0No : ∀ A ∈ it.indices, decl.hasIndOcc A = false :=
              decl_indices_hasIndOcc_false huses hwfb.wf it (by rw [hts]; exact List.mem_cons_self)
            refine ⟨semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_left hOk.2)
                fun xs hxs => ?_,
              semHasType_lams_of_isSetoid_foralls hOk.1 (hOk.1.sEq_mem_right hOk.2)
                fun xs hxs => ?_⟩
            · have hxsRel : TeleRel H M_rec v_rec [] [] tele xs xs :=
                teleMem_to_teleRel hOk.1 hxs
              obtain ⟨ps, restX, rfl, hps, hrest⟩ := teleMem_split_append hxs
              cases hrest with | @cons _ _ _ m _ hm hrest =>
              cases hrest with | @cons _ _ _ mn _ hmn hrest =>
              cases hrest with | @cons _ _ _ maj _ hmaj hnil =>
              cases hnil
              obtain ⟨ps', _, _, _, hsp, _, hpsRel0, _⟩ := hxsRel.split_append
              have hpsEq : ps' = ps :=
                (List.append_inj_left hsp (by rw [hpsRel0.length_left, teleMem_length hps])).symm
              have hpsM : TeleRel H M v_ind [] [] decl.params ps ps :=
                paramsRec_teleRel_to_M huses hwfb.wf hlen (hpsEq ▸ hpsRel0.refl_left)
              have hRecS : H.IsSetoid (evalExpr H M_rec v_rec [] (decl.recTypeExpr 0 it)) := by
                rw [hRecTyEq]; exact hRecOk.1
              have hRecM : H.mem (evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse)
                    (.const it.name.mkRec (VLevel.params decl.recUvars)))
                  (H.car (evalExpr H M_rec v_rec [] (decl.recTypeExpr 0 it))) := by
                rw [evalExpr_const_params H M_rec hlen, hRecTyEq]; exact hRecOk.2
              have hRecConst : SemHasType H env' M_rec v_rec (maj :: mn :: m :: ps.reverse)
                  (teleTypes H M_rec v_rec [] tele (ps ++ [m, mn, maj]) ++ [])
                  (.const it.name.mkRec (VLevel.params decl.recUvars))
                  (evalExpr H M_rec v_rec [] (decl.recTypeExpr 0 it)) := by
                simp only [SemHasType, hRecLook]
                have hLwf : (decl.recTypeExpr 0 it).LevelWF decl.recUvars := by
                  have h0 := (hwfb.wf.synth_closed.2.2.1 0 hd0).1; rwa [hit0] at h0
                rw [VExpr.instL_id hLwf]; exact .refl
              have hMotTele : decl.motiveTele = [motive0] := by
                simp [VInductDecl.motiveTele, hts, VExpr.liftN_zero, motive0]
              have hMinTele : decl.minorTele = [minor0] := by
                simp [VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
                  hts, hcs, VExpr.liftN_zero, minor0]
              have hP3 : (VExpr.bvars P 3).map
                  (evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse)) = ps := by
                have h := evalExpr_bvars_slice H M_rec v_rec
                  (pre := [maj, mn, m]) (mid := ps) (post := [])
                simpa [hpsM.length_left, P, VInductDecl.numParams] using h
              have hIdxRelM := hIdxRelFn ps hpsM
              have hShIdxsMem : TeleMem H M_rec v_rec (mn :: m :: ps.reverse)
                  (it.indices.mapIdx fun j idx =>
                    (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j)
                  (c.indices.map (evalExpr H M v_ind ps.reverse)) := by
                have h1 : TeleRel H M_ctors v_rec ps.reverse ps.reverse
                    (it.indices.map decl.shiftRec)
                    (c.indices.map (evalExpr H M v_ind ps.reverse))
                    (c.indices.map (evalExpr H M v_ind ps.reverse)) :=
                  (teleRel_shiftRec (M := M_ctors) hlen (fun e he => (hI_meta e he).1)).mpr
                    (teleRel_congr_M (fun e he ρ =>
                      ((evalExpr_addCtorsInterp_indOnly hwfb.wf v_ind ρ (hI_meta e he).2).trans
                        (evalExpr_addIndTypesInterp_noOcc v_ind ρ (hIt0No e he))).symm) hIdxRelM)
                have h2 := (teleRel_mapIdx_liftN_iff (H := H) (M := M_ctors) (v := v_rec)
                  (tele := it.indices.map decl.shiftRec)
                  (ρ1a := []) (ρ1mid := [mn, m]) (ρ1b := ps.reverse)
                  (ρ2a := []) (ρ2mid := [mn, m]) (ρ2b := ps.reverse) rfl rfl).mpr
                  (by simpa only [List.nil_append] using h1)
                have hmapEq : (it.indices.map decl.shiftRec).mapIdx
                    (fun j A =>
                      A.liftN ([mn, m] : List H.Val).length (([] : List H.Val).length + j)) =
                    it.indices.mapIdx fun j idx =>
                      (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j := by
                  apply List.ext_getElem (by simp)
                  intro k _ _
                  simp [hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
                rw [hmapEq] at h2
                refine teleMem_congr_M (fun A hA ρ' => ?_) (teleMem_of_teleRel h2)
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hA
                simp only [List.length_mapIdx] at hj
                simp only [List.getElem_mapIdx]
                exact (evalExpr_addInductInterp_noRec v_rec ρ'
                  (by rw [hasConst_liftN, hasConst_shiftRec]
                      exact hasConst_noRec_of_indOnly hwfb.wf
                        (hI_meta _ (List.getElem_mem hj)).2)).symm
              have hMajMemRec : H.mem maj (H.car (evalExpr H M_rec v_rec
                  ((c.indices.map (evalExpr H M v_ind ps.reverse)).reverse ++
                    (mn :: m :: ps.reverse))
                  (VExpr.apps (.const it.name decl.indLvlsInRec)
                    (VExpr.bvars P (it.indices.length + decl.types.length + decl.allCtors.length) ++
                      VExpr.bvars it.indices.length 0)))) := by
                have hIdxsLen : (c.indices.map (evalExpr H M v_ind ps.reverse)).length =
                    it.indices.length := hIdxRelM.length_left
                have hEv1 : evalExpr H M_rec v_rec (mn :: m :: ps.reverse) majorTy =
                    foldApps H (M_rec.val it.name us_ind)
                      (ps ++ c.indices.map (evalExpr H M v_ind ps.reverse)) := by
                  dsimp only [majorTy]
                  rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen, List.map_append,
                    hEvalCIdxs2 ps m mn]
                  have hbP : (VExpr.bvars P 2).map
                      (evalExpr H M_rec v_rec (mn :: m :: ps.reverse)) = ps := by
                    have h := evalExpr_bvars_slice H M_rec v_rec
                      (pre := [mn, m]) (mid := ps) (post := [])
                    simpa [hpsM.length_left, P, VInductDecl.numParams] using h
                  rw [hbP]
                have hEv2 : evalExpr H M_rec v_rec
                    ((c.indices.map (evalExpr H M v_ind ps.reverse)).reverse ++
                      (mn :: m :: ps.reverse))
                    (VExpr.apps (.const it.name decl.indLvlsInRec)
                      (VExpr.bvars P
                          (it.indices.length + decl.types.length + decl.allCtors.length) ++
                        VExpr.bvars it.indices.length 0)) =
                    foldApps H (M_rec.val it.name us_ind)
                      (ps ++ c.indices.map (evalExpr H M v_ind ps.reverse)) := by
                  rw [evalExpr_apps_foldApps, evalExpr_const_indLvlsInRec hlen, List.map_append]
                  have hbP : (VExpr.bvars P
                        (it.indices.length + decl.types.length + decl.allCtors.length)).map
                      (evalExpr H M_rec v_rec
                        ((c.indices.map (evalExpr H M v_ind ps.reverse)).reverse ++
                          (mn :: m :: ps.reverse))) = ps := by
                    have h := evalExpr_bvars_slice H M_rec v_rec
                      (pre := (c.indices.map (evalExpr H M v_ind ps.reverse)).reverse ++ [mn, m])
                      (mid := ps) (post := [])
                    have hl : ((c.indices.map (evalExpr H M v_ind ps.reverse)).reverse ++
                        [mn, m]).length =
                        it.indices.length + decl.types.length + decl.allCtors.length := by
                      simp [hIdxsLen, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go]
                    simpa [List.append_assoc, hpsM.length_left, P, VInductDecl.numParams, hl]
                      using h
                  have hbI : (VExpr.bvars it.indices.length 0).map
                      (evalExpr H M_rec v_rec
                        ((c.indices.map (evalExpr H M v_ind ps.reverse)).reverse ++
                          (mn :: m :: ps.reverse))) =
                      c.indices.map (evalExpr H M v_ind ps.reverse) := by
                    have h := evalExpr_bvars_slice H M_rec v_rec (pre := [])
                      (mid := c.indices.map (evalExpr H M v_ind ps.reverse))
                      (post := mn :: m :: ps.reverse)
                    simpa [hIdxsLen] using h
                  rw [hbP, hbI]
                rw [hEv2, ← hEv1]; simpa [List.append_nil] using hmaj
              have hTmRec : TeleMem H M_rec v_rec []
                  (paramsRec ++ decl.motiveTele ++ decl.minorTele ++
                    (it.indices.mapIdx fun j idx =>
                      (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j) ++
                    [VExpr.apps (.const it.name decl.indLvlsInRec)
                      (VExpr.bvars P
                          (it.indices.length + decl.types.length + decl.allCtors.length) ++
                        VExpr.bvars it.indices.length 0)])
                  ((VExpr.bvars P 3 ++ [VExpr.bvar 2, .bvar 1] ++ ctorIdxs3 ++ [VExpr.bvar 0]).map
                    (evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse))) := by
                simp only [List.map_append, List.map_cons, List.map_nil, hP3, evalExpr,
                  List.getD_cons_zero, List.getD_cons_succ, hMotTele, hMinTele]
                rw [hEvalCIdxs3 ps m mn maj]
                have h12 : TeleMem H M_rec v_rec [] (paramsRec ++ [motive0]) (ps ++ [m]) :=
                  teleMem_append hps (.cons hm .nil)
                have h123 : TeleMem H M_rec v_rec [] ((paramsRec ++ [motive0]) ++ [minor0])
                    ((ps ++ [m]) ++ [mn]) :=
                  teleMem_append h12 (by simpa [List.reverse_append] using TeleMem.cons hmn .nil)
                have h1234 : TeleMem H M_rec v_rec []
                    (((paramsRec ++ [motive0]) ++ [minor0]) ++
                      (it.indices.mapIdx fun j idx =>
                        (decl.shiftRec idx).liftN (decl.types.length + decl.allCtors.length) j))
                    (((ps ++ [m]) ++ [mn]) ++ c.indices.map (evalExpr H M v_ind ps.reverse)) :=
                  teleMem_append h123 (by simpa [List.reverse_append] using hShIdxsMem)
                simpa [List.append_assoc, v_ind, us_ind] using teleMem_append h1234
                  (by simpa [List.reverse_append, List.append_assoc] using
                    TeleMem.cons hMajMemRec .nil)
              have hApp := semHasType_apps_of_foralls hRecS hRecM hRecConst hTmRec
              have hRetEq : evalExpr H M_rec v_rec
                  (((VExpr.bvars P 3 ++ [VExpr.bvar 2, .bvar 1] ++ ctorIdxs3 ++ [VExpr.bvar 0]).map
                    (evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse))).reverse ++ [])
                  (VExpr.apps (.bvar (1 + it.indices.length + decl.allCtors.length +
                      (decl.types.length - 1 - 0)))
                    (VExpr.bvars it.indices.length 1 ++ [.bvar 0])) =
                  evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse)
                    (VExpr.apps (.bvar 2) (ctorIdxs3 ++ [.bvar 0])) := by
                have hIdxsLen : (c.indices.map (evalExpr H M v_ind ps.reverse)).length =
                    it.indices.length := hIdxRelM.length_left
                rw [List.append_nil]
                simp only [List.map_append, List.map_cons, List.map_nil, hP3,
                  List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                  List.cons_append, List.append_assoc, evalExpr_apps_foldApps]
                rw [hEvalCIdxs3 ps m mn maj]
                have hMget : evalExpr H M_rec v_rec
                    (maj :: ((c.indices.map (evalExpr H M v_ind ps.reverse)).reverse ++
                      mn :: m :: ps.reverse))
                    (.bvar (1 + it.indices.length + decl.allCtors.length +
                      (decl.types.length - 1 - 0))) = m := by
                  simp only [evalExpr, hts, hcs, VInductDecl.allCtors, VInductDecl.allCtors.go,
                    List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.append_nil,
                    Nat.sub_self, Nat.add_zero]
                  have h1 : 1 + it.indices.length + 1 =
                      ((c.indices.map (evalExpr H M v_ind ps.reverse)).reverse.length + 1) + 1 := by
                    simp [hIdxsLen]; omega
                  rw [h1, List.getD, List.getElem?_cons_succ,
                    List.getElem?_append_right (by omega)]
                  simp
                have hbI : (VExpr.bvars it.indices.length 1).map
                    (evalExpr H M_rec v_rec
                      (maj :: ((c.indices.map (evalExpr H M v_ind ps.reverse)).reverse ++
                        mn :: m :: ps.reverse))) =
                    c.indices.map (evalExpr H M v_ind ps.reverse) := by
                  have h := evalExpr_bvars_slice H M_rec v_rec (pre := [maj])
                    (mid := c.indices.map (evalExpr H M v_ind ps.reverse))
                    (post := mn :: m :: ps.reverse)
                  simpa [hIdxsLen] using h
                have h0a :
                    evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse) (.bvar 0) = maj := rfl
                have h0b :
                    evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse) (.bvar 1) = mn := rfl
                have h0c :
                    evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse) (.bvar 2) = m := rfl
                rw [h0a, h0b, h0c, hMget, hbI]
                rfl
              rw [hRetEq] at hApp
              have hRevEq : (ps ++ [m, mn, maj]).reverse ++ [] = maj :: mn :: m :: ps.reverse := by
                simp
              simpa [hRevEq, tele, P, paramsRec, motive0, minor0, majorTy, ctorIdxs2, ctorIdxs3]
                using hApp
            · have hxsRel : TeleRel H M_rec v_rec [] [] tele xs xs :=
                teleMem_to_teleRel hOk.1 hxs
              obtain ⟨ps, restX, rfl, hps, hrest⟩ := teleMem_split_append hxs
              cases hrest with | @cons _ _ _ m _ hm hrest =>
              cases hrest with | @cons _ _ _ mn _ hmn hrest =>
              cases hrest with | @cons _ _ _ maj _ hmaj hnil =>
              cases hnil
              obtain ⟨ps', _, _, _, hsp, _, hpsRel0, _⟩ := hxsRel.split_append
              have hpsEq : ps' = ps :=
                (List.append_inj_left hsp (by rw [hpsRel0.length_left, teleMem_length hps])).symm
              have hpsM : TeleRel H M v_ind [] [] decl.params ps ps :=
                paramsRec_teleRel_to_M huses hwfb.wf hlen (hpsEq ▸ hpsRel0.refl_left)
              have hMajE : maj = H.empty :=
                hMajEq ps m mn maj hpsM (by simpa [List.append_nil, M_rec, v_rec] using hmaj)
              intro hi'
              have hta := teleTypes_append hps (t2 := [motive0, minor0, majorTy])
                (x2 := [m, mn, maj])
              simp only [teleTypes, List.append_nil, List.cons_append, List.nil_append] at hta
              have hEq : (teleTypes H M_rec v_rec [] (paramsRec ++ [motive0, minor0, majorTy])
                  (ps ++ [m, mn, maj]) ++ [])[1]'hi' =
                  evalExpr H M_rec v_rec (m :: ps.reverse) minor0 := by
                dsimp only [paramsRec]
                simp only [List.append_nil, hta, List.getElem_cons_succ, List.getElem_cons_zero]
              dsimp only [paramsRec, motive0, minor0, majorTy] at hEq
              rw [hEq]
              have hRevEq : (ps ++ [m, mn, maj]).reverse ++ [] = maj :: mn :: m :: ps.reverse := by
                simp
              rw [hRevEq]
              change TypeCompat H
                (evalExpr H M_rec v_rec (maj :: mn :: m :: ps.reverse)
                  (VExpr.apps (.bvar 2) (ctorIdxs3 ++ [.bvar 0])))
                (evalExpr H M_rec v_rec (m :: ps.reverse) minor0)
              rw [evalExpr_apps_foldApps, List.map_append, List.map_singleton, hEvalCIdxs3,
                hEvalMinor0 ps m hpsM]
              simp only [evalExpr, List.getD_cons_zero, List.getD_cons_succ, hMajE]
              exact .refl

/-- Helper: `indFamilyX` is always discrete (`H.IsDiscrete`),
at both `level = 0` and `level ≥ 1`. -/
theorem isDiscrete_indFamilyX {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) (decl : VInductDecl) (d : Nat) (us : List Nat)
    (psRev idxsRev : List H.Val) :
    H.IsDiscrete (indFamilyX H M decl d us psRev idxsRev) := by
  dsimp only [indFamilyX]
  split
  · unfold propOfPred; split
    · exact H.isDiscrete_propTrue
    · exact H.isDiscrete_propFalse
  · exact H.isDiscrete_sDisc _

theorem vCtorFieldsWFB_mem_USetoid {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {decl : VInductDecl} {envInd : VEnv} {M : ConstInterp H} {v : Nat → Nat}
    (hcl : envInd.Closed) (hM : EnvModel H bud envInd M) :
    ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      VCtorFieldsWFB InBound bud decl envInd v fi Γ fs ss →
      ∀ (i : Nat) (hi : i < fs.length) {ρ1 ρ2 ys1 ys2 : List H.Val},
        CtxRel H M v Γ ρ1 ρ2 →
        TeleRel H M v ρ1 ρ2 (fs.take i) ys1 ys2 →
        ∃ (hiS : i < ss.length) (hBu : InBound ((ss[i]'hiS).eval v)),
          H.mem (evalExpr H M v (ys1.reverse ++ ρ1) (fs[i]'hi))
            (H.car (H.USetoid ((ss[i]'hiS).eval v) hBu)) ∧
          evalExpr H M v (ys1.reverse ++ ρ1) (fs[i]'hi) =
            evalExpr H M v (ys2.reverse ++ ρ2) (fs[i]'hi)
  | _, _, _, _, .nil, _, hi, _, _, _, _, _, _ => by cases hi
  | _, _, _, _, .cons _ _ hBs hF _ _, 0, _, _, _, _, _, hΓ, hys => by
    cases hys
    have hsd := (hF.sound hcl hM hΓ).2.2
    rw [evalExpr_sort_inBound H M v _ _ hBs, H.sEq_USetoid] at hsd
    exact ⟨Nat.zero_lt_succ _, hBs, hsd⟩
  | _, _, _, _, .cons _ _ _ _ _ hrest, k + 1, hk, _, _, _, _, hΓ, hys => by
    cases hys with
    | cons hA hS hx htl =>
      obtain ⟨hkS, hBu, h1, h2⟩ := vCtorFieldsWFB_mem_USetoid hcl hM hrest k
        (Nat.lt_of_succ_lt_succ hk) (.cons hΓ hA hS hx) htl
      exact ⟨Nat.succ_lt_succ hkS, hBu, by simpa [List.reverse_cons, List.append_assoc] using h1,
        by simpa [List.reverse_cons, List.append_assoc] using h2⟩

#assert_std3 DeclOneCtorField
#assert_std3 declOneCtorField_of_isNonRecStruct
#assert_std3 WFStd3BOneCtor
#assert_std3 WFStd3BOneCtor.toWFStd3B
#assert_std3 WFStd3BOneCtor.closed
#assert_std3 WFStd3BOneCtor.curIdx_lt
#assert_std3 wfStd3B_exists_oneCtor
#assert_std3 WFStd3StdHooksOneCtor
#assert_std3 WFStd3StdHooksOneCtor.toWFStd3StdHooks
#assert_std3 WFStd3StdHooksOneCtor.closed
#assert_std3 WFStd3StdHooksOneCtor.curIdx_lt
#assert_std3 wfStd3StdHooks_exists_oneCtor
#assert_std3 wfStd3StdHooksOneCtor_to_wfStd3BOneCtor
#assert_std3 getD_map_eval_mc
#assert_std3 isDefEqB_semHasType
#assert_std3 defEqSemHasType_addConstRaw_fresh
#assert_std3 defEqSemHasType_addDefn
#assert_std3 defEqSemHasType_addQuot
#assert_std3 teleTypes_getElem_eq
#assert_std3 recTypeExpr_noRec
#assert_std3 ctorTypeExpr_indOnly
#assert_std3 vCtorFieldsWFB_fieldSort_inBound
#assert_std3 evalExpr_bvars_slice
#assert_std3 evalExpr_const_params
#assert_std3 unitEqDefEq_semHasType
#assert_std3 structEtaDefEq_semHasType
#assert_std3 paramsRec_teleRel_to_M
#assert_std3 kDefEq_semHasType
#assert_std3 isDiscrete_indFamilyX
#assert_std3 vCtorFieldsWFB_mem_USetoid

end

end LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
