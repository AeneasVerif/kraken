/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Declarative CIC Spec Certificate & Non-Vacuity Witnesses (`LeanKernel/Spec/Cert`)

Non-vacuity witnesses proving our 2-layer declarative CIC specification (`VEnv.WF`,
`VEnv.WFStd3`, `VInductDecl.WF`, `QuotPrecond`, `TrExprS`, `TrProj`, `TrEnvStd3`) genuinely
admits the core Lean 4 prelude and executes its reduction rules (`0` `sorry`, `<= std3`,
`0` `import Lean`):
1. Empty environment (`nv_empty_wf`, `nv_empty_wfStd3`),
2. `Eq` (1 universe param, 2 value params, 1 index, 1 ctor `Eq.refl`, `isK = true`, large elim)
   + K-reduction witness (`nv_eq_wf`, `nv_eq_k_red`),
3. `Quot` (`addQuot` on `envEq`) + `Quot.lift` computation witness (`nv_quot_wf`,
   `nv_quot_lift_red`),
4. `Nat` (`Nat.zero`, `Nat.succ`, recursive) + $\iota$-reduction witness (`nv_nat_wf`,
   `nv_nat_iota_red`),
5. `Bool` (`Bool.false`, `Bool.true`, `nv_bool_wf`),
6. `Prod` (non-rec structure with projections & struct-$\eta$: `nv_prod_wf`, `nv_prod_proj_red`,
   `nv_prod_struct_eta`),
7. `PUnit` (0-field unit-like structure: `nv_punit_wf`, `nv_punit_unit_eq`),
8. `False` (0-ctor empty `Prop` with large elim: `nv_false_wf`) &
   `True` (1-ctor `Prop` with `isK = true`: `nv_true_wf`),
9. `def id` + δ-unfolding (`nv_id_wf`, `nv_id_unfold`) & `thm id_rfl` (`nv_id_rfl_wf`,
   `nv_prelude_wfStd3`),
10. Layer 1B `TrExprS` / `TrProj` / `TrEnvStd3` concrete witnesses (`nv_trExpr_id`,
    `nv_trExpr_let_mdata_lit`, `nv_trExpr_prod_proj`, `nv_trExpr_mvar_rejected`),
11. `#assert_std3` axiom hygiene guards on all exported definitions and theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Cert

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Reusable Freshness, Lookup, & Environment Extension Helpers -/

/-- Extract the root string component of a hierarchical `VName`. -/
@[expose] def vNameRoot : VName → Option (List UInt8)
  | .anonymous => none
  | .str .anonymous s => some s
  | .str pre _ => vNameRoot pre
  | .num pre _ => vNameRoot pre

private theorem vName_ne_of_root {n1 n2 : VName} {s1 s2 : String}
    (h1 : vNameRoot n1 = some s1.toUTF8.toList)
    (h2 : vNameRoot n2 = some s2.toUTF8.toList)
    (hne : s1 ≠ s2) : n1 ≠ n2 := by
  intro heq
  subst heq
  rw [h1] at h2
  injection h2 with hs
  exact hne (String.toUTF8_toList_inj hs)

private theorem addConstRaw_none {env : VEnv} {nm k : VName} {ci : VConstant}
    (hne : k ≠ nm) (h : env.constants k = none) :
    (env.addConstRaw nm ci).constants k = none := by
  simp [VEnv.addConstRaw, hne, h]

private theorem addInduct_const_none {env : VEnv} {decl : VInductDecl} {k : VName}
    (h0 : env.constants k = none)
    (h1 : ∀ it ∈ decl.types, k ≠ it.name)
    (h2 : ∀ it ∈ decl.types, ∀ c ∈ it.ctors, k ≠ c.name)
    (h3 : ∀ it ∈ decl.types, k ≠ it.name.mkRec) :
    (decl.addInduct env).constants k = none := by
  have ha : (decl.addIndTypes env).constants k = none := by
    unfold VInductDecl.addIndTypes
    generalize decl.types = ts at h1 ⊢
    induction ts generalizing env with
    | nil => exact h0
    | cons it rest ih =>
      simp only [List.foldl_cons]
      exact ih (addConstRaw_none (h1 it List.mem_cons_self) h0)
        (fun x hx => h1 x (List.mem_cons_of_mem it hx))
  have hb : (decl.addCtors (decl.addIndTypes env)).constants k = none := by
    unfold VInductDecl.addCtors
    generalize decl.types = ts at h2 ⊢
    generalize decl.addIndTypes env = e at ha ⊢
    induction ts generalizing e with
    | nil => exact ha
    | cons it rest ih =>
      simp only [List.foldl_cons]
      have hct := h2 it List.mem_cons_self
      have ha' : (it.ctors.foldl
          (fun acc' c => acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
          e).constants k = none := by
        generalize it.ctors = cs at hct ⊢
        induction cs generalizing e with
        | nil => exact ha
        | cons c cs' ihc =>
          simp only [List.foldl_cons]
          exact ihc (e.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
            (addConstRaw_none (hct c List.mem_cons_self) ha)
            (fun x hx => hct x (List.mem_cons_of_mem c hx))
      exact ih (fun x hx => h2 x (List.mem_cons_of_mem it hx))
        (it.ctors.foldl
          (fun acc' c => acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) e) ha'
  have hc : (decl.addRecs (decl.addCtors (decl.addIndTypes env))).constants k = none := by
    unfold VInductDecl.addRecs
    suffices ∀ (d : Nat) (acc : VEnv) (ts : List VInductType),
        acc.constants k = none → (∀ it ∈ ts, k ≠ it.name.mkRec) →
        (VInductDecl.addRecs.go decl d acc ts).constants k = none from
      this 0 _ decl.types hb h3
    intro d acc ts
    induction ts generalizing d acc with
    | nil => intro ha' _; exact ha'
    | cons it rest ih =>
      intro ha' hf
      exact ih (d + 1) _ (addConstRaw_none (hf it List.mem_cons_self) ha')
        (fun x hx => hf x (List.mem_cons_of_mem it hx))
  exact hc

private theorem addInduct_const_none_of_root {env : VEnv} {decl : VInductDecl} {k : VName}
    {sk sd : String}
    (h0 : env.constants k = none)
    (hk : vNameRoot k = some sk.toUTF8.toList)
    (hd : ∀ it ∈ decl.types,
      vNameRoot it.name = some sd.toUTF8.toList ∧
      (∀ c ∈ it.ctors, vNameRoot c.name = some sd.toUTF8.toList))
    (hne : sk ≠ sd) :
    (decl.addInduct env).constants k = none := by
  apply addInduct_const_none h0
  · intro it hit; exact vName_ne_of_root hk (hd it hit).1 hne
  · intro it hit c hc; exact vName_ne_of_root hk ((hd it hit).2 c hc) hne
  · intro it hit
    have hrec : vNameRoot it.name.mkRec = vNameRoot it.name := by
      cases hnm : it.name with
      | anonymous =>
        have h := (hd it hit).1
        rw [hnm] at h; cases h
      | str _ _ => rfl
      | num _ _ => rfl
    exact vName_ne_of_root hk (hrec.trans (hd it hit).1) hne

private theorem addQuot_const_none_of_root {env : VEnv} {k : VName} {sk : String}
    (h0 : env.constants k = none)
    (hk : vNameRoot k = some sk.toUTF8.toList)
    (hne : sk ≠ "Quot") :
    env.addQuot.constants k = none := by
  have h1 : k ≠ vNameQuot := vName_ne_of_root hk rfl hne
  have h2 : k ≠ vNameQuotMk := vName_ne_of_root hk rfl hne
  have h3 : k ≠ vNameQuotLift := vName_ne_of_root hk rfl hne
  have h4 : k ≠ vNameQuotInd := vName_ne_of_root hk rfl hne
  simp [VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4, h0]

/-! ## 2. Witness 1: Empty Environment -/

theorem nv_empty_wf : VEnv.WF VEnv.empty := .empty

theorem nv_empty_wfStd3 : VEnv.WFStd3 VEnv.empty := .empty

/-! ## 3. Witness 2: `Eq` (K-Target, Large Elim) & `Quot` -/

/-- `Eq.{u} {α : Sort u} (a : α) : α → Prop` with 1 constructor `Eq.refl` (`0` fields,
`isK = true`, `largeElim = true`). -/
@[expose] def vEqDecl : VInductDecl :=
  { uvars := 1
  , params := [.sort (.param 0), .bvar 0]
  , level := .zero
  , largeElim := true
  , isK := true
  , types :=
      [ { name := vNameEq
        , indices := [.bvar 1]
        , ctors :=
            [ { name := vNameEqRefl
              , fields := []
              , fieldSorts := []
              , indices := [.bvar 0] } ] } ] }

/-- Environment with `Eq` added to `VEnv.empty`. -/
@[expose] def envEq : VEnv := vEqDecl.addInduct VEnv.empty

theorem vEqDecl_wf : vEqDecl.WF VEnv.empty := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := fun _ _ => rfl
    , params_wf := ?_
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ?_
    , isK_iff := ?_
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "Eq" "Eq" "refl",
      VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · exact .cons (VEnv.HasType.sort (Nat.zero_lt_one))
      (.cons (VEnv.HasType.bvar .zero) .nil)
  · intro it hit
    simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    exact .cons (VEnv.HasType.bvar (.succ .zero)) .nil
  · intro it hit c hc
    simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    refine ⟨.nil, ?_, ?_⟩
    · intro idx hidx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
      subst hidx; rfl
    · exact .cons (VEnv.HasType.bvar .zero) .nil
  · constructor
    · intro _; right; intro i hi; cases hi
    · intro _; rfl
  · constructor
    · intro _; exact ⟨VLevel.isZero_zero, rfl⟩
    · intro _; rfl

theorem nv_eq_wfStd3 : VEnv.WFStd3 envEq :=
  .decl (d := .induct vEqDecl) nv_empty_wfStd3 trivial (.induct vEqDecl_wf)

theorem nv_eq_wf : VEnv.WF envEq :=
  nv_eq_wfStd3.toWF

/-- Concrete K-reduction witness: `vEqDecl.kDefEq?` is installed in `envEq.defeqs` and derives
`IsDefEq` directly via `VEnv.IsDefEq.extra`. -/
theorem nv_eq_k_red :
    ∃ df : VDefEq, vEqDecl.kDefEq? = some df ∧
      envEq.IsDefEq df.uvars [] df.lhs df.rhs df.type := by
  cases hk : vEqDecl.kDefEq? with
  | none => cases hk
  | some df =>
    have hmem : df ∈ vEqDecl.allDefEqs := by
      simp [VInductDecl.allDefEqs, hk]
    have hwf := (vEqDecl_wf.synth_closed.2.2.2 df hmem)
    have h1 := VEnv.IsDefEq.extra (env := envEq) (U := df.uvars) (Γ := [])
      (ls := VLevel.params df.uvars) (Or.inr hmem) (VLevel.params_length _) (VLevel.params_wf _)
    rw [VExpr.instL_id hwf.1.1, VExpr.instL_id hwf.2.1.1, VExpr.instL_id hwf.2.2.1] at h1
    exact ⟨df, rfl, h1⟩

/-- Environment extending `envEq` with `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`. -/
@[expose] def envQuot : VEnv := envEq.addQuot

theorem nv_quot_precond : QuotPrecond envEq := by
  have h1 : vNameEq ≠ vNameEq.mkRec := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec"
  have h2 : vNameEq ≠ vNameEqRefl := VName.mkStr1_ne_mkStr2 "Eq" "Eq" "refl"
  have h3 : vNameEqRefl ≠ vNameEq.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hroot : ∀ it ∈ vEqDecl.types,
      vNameRoot it.name = some "Eq".toUTF8.toList ∧
      (∀ c ∈ it.ctors, vNameRoot c.name = some "Eq".toUTF8.toList) := by
    intro it hit
    simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    refine ⟨rfl, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [envEq, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vEqDecl,
      VEnv.addConstRaw, h1, h2, VInductDecl.indTypeExpr, VExpr.foralls, vEqType]
  · simp [envEq, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vEqDecl,
      VEnv.addConstRaw, h3, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars, vEqReflType]
  · exact addInduct_const_none_of_root rfl rfl hroot (by decide)
  · exact addInduct_const_none_of_root rfl rfl hroot (by decide)
  · exact addInduct_const_none_of_root rfl rfl hroot (by decide)
  · exact addInduct_const_none_of_root rfl rfl hroot (by decide)

theorem nv_quot_wfStd3 : VEnv.WFStd3 envQuot :=
  .decl (d := .quot) nv_eq_wfStd3 trivial (.quot nv_quot_precond)

theorem nv_quot_wf : VEnv.WF envQuot :=
  nv_quot_wfStd3.toWF

/-- Concrete `Quot.lift` computation-rule witness in `envQuot`. -/
theorem nv_quot_lift_red :
    envQuot.IsDefEq 2 [] vQuotLiftDefEq.lhs vQuotLiftDefEq.rhs vQuotLiftDefEq.type := by
  have h1 := VEnv.IsDefEq.extra (env := envQuot) (U := 2) (Γ := [])
    (ls := VLevel.params 2) (Or.inr List.mem_cons_self) (VLevel.params_length 2)
    (VLevel.params_wf 2)
  rw [VExpr.instL_id vQuotLiftDefEq_wf.1.1, VExpr.instL_id vQuotLiftDefEq_wf.2.1.1,
    VExpr.instL_id vQuotLiftDefEq_wf.2.2.1] at h1
  exact h1

/-! ## 4. Witness 3: `Nat`, `Bool`, `Prod`, `PUnit`, `False`, `True` -/

/-- `Nat : Type 0` (`Nat.zero`, `Nat.succ : Nat → Nat`, recursive, large elim). -/
@[expose] def vNatDecl : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .succ .zero
  , largeElim := true
  , isK := false
  , types :=
      [ { name := vNameNat
        , indices := []
        , ctors :=
            [ { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
            , { name := vNameNatSucc
              , fields := [.const vNameNat []]
              , fieldSorts := [.succ .zero]
              , indices := [] } ] } ] }

/-- `Bool : Type 0` (`Bool.false`, `Bool.true`, non-recursive, large elim). -/
@[expose] def vBoolDecl : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .succ .zero
  , largeElim := true
  , isK := false
  , types :=
      [ { name := vNameBool
        , indices := []
        , ctors :=
            [ { name := vNameBoolFalse, fields := [], fieldSorts := [], indices := [] }
            , { name := vNameBoolTrue, fields := [], fieldSorts := [], indices := [] } ] } ] }

@[expose] def vNameProd : VName := VName.mkStr1 "Prod"
@[expose] def vNameProdMk : VName := VName.mkStr2 "Prod" "mk"
@[expose] def vNamePUnit : VName := VName.mkStr1 "PUnit"
@[expose] def vNamePUnitUnit : VName := VName.mkStr2 "PUnit" "unit"
@[expose] def vNameFalse : VName := VName.mkStr1 "False"
@[expose] def vNameTrue : VName := VName.mkStr1 "True"
@[expose] def vNameTrueIntro : VName := VName.mkStr2 "True" "intro"
@[expose] def vNameId : VName := VName.mkStr1 "id"
@[expose] def vNameIdRfl : VName := VName.mkStr1 "id_rfl"

/-- `Prod.{u, v} (α : Type u) (β : Type v) : Type (max u v)` (non-rec structure, large elim). -/
@[expose] def vProdDecl : VInductDecl :=
  { uvars := 2
  , params := [.sort (.succ (.param 0)), .sort (.succ (.param 1))]
  , level := .succ (.max (.param 0) (.param 1))
  , largeElim := true
  , isK := false
  , types :=
      [ { name := vNameProd
        , indices := []
        , ctors :=
            [ { name := vNameProdMk
              , fields := [.bvar 1, .bvar 1]
              , fieldSorts := [.succ (.param 0), .succ (.param 1)]
              , indices := [] } ] } ] }

/-- `PUnit.{u} : Type u` (`PUnit.unit`, 0-field unit-like non-rec structure). -/
@[expose] def vPUnitDecl : VInductDecl :=
  { uvars := 1
  , params := []
  , level := .succ (.param 0)
  , largeElim := true
  , isK := false
  , types :=
      [ { name := vNamePUnit
        , indices := []
        , ctors :=
            [ { name := vNamePUnitUnit, fields := [], fieldSorts := [], indices := [] } ] } ] }

/-- `False : Prop` (0 constructors, large elim, `isK = false`). -/
@[expose] def vFalseDecl : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .zero
  , largeElim := true
  , isK := false
  , types := [{ name := vNameFalse, indices := [], ctors := [] }] }

/-- `True : Prop` (1 constructor `True.intro` with 0 fields, large elim, `isK = true`). -/
@[expose] def vTrueDecl : VInductDecl :=
  { uvars := 0
  , params := []
  , level := .zero
  , largeElim := true
  , isK := true
  , types :=
      [ { name := vNameTrue
        , indices := []
        , ctors :=
            [ { name := vNameTrueIntro, fields := [], fieldSorts := [], indices := [] } ] } ] }

@[expose] def envNat : VEnv := vNatDecl.addInduct envQuot
@[expose] def envBool : VEnv := vBoolDecl.addInduct envNat
@[expose] def envProd : VEnv := vProdDecl.addInduct envBool
@[expose] def envPUnit : VEnv := vPUnitDecl.addInduct envProd
@[expose] def envFalse : VEnv := vFalseDecl.addInduct envPUnit
@[expose] def envTrue : VEnv := vTrueDecl.addInduct envFalse

private theorem vEqDecl_roots : ∀ it ∈ vEqDecl.types,
    vNameRoot it.name = some "Eq".toUTF8.toList ∧
    (∀ c ∈ it.ctors, vNameRoot c.name = some "Eq".toUTF8.toList) := by
  intro it hit
  simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
  subst hit
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; rfl

private theorem vNatDecl_roots : ∀ it ∈ vNatDecl.types,
    vNameRoot it.name = some "Nat".toUTF8.toList ∧
    (∀ c ∈ it.ctors, vNameRoot c.name = some "Nat".toUTF8.toList) := by
  intro it hit
  simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
  subst hit
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem vBoolDecl_roots : ∀ it ∈ vBoolDecl.types,
    vNameRoot it.name = some "Bool".toUTF8.toList ∧
    (∀ c ∈ it.ctors, vNameRoot c.name = some "Bool".toUTF8.toList) := by
  intro it hit
  simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
  subst hit
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

private theorem vProdDecl_roots : ∀ it ∈ vProdDecl.types,
    vNameRoot it.name = some "Prod".toUTF8.toList ∧
    (∀ c ∈ it.ctors, vNameRoot c.name = some "Prod".toUTF8.toList) := by
  intro it hit
  simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
  subst hit
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; rfl

private theorem vPUnitDecl_roots : ∀ it ∈ vPUnitDecl.types,
    vNameRoot it.name = some "PUnit".toUTF8.toList ∧
    (∀ c ∈ it.ctors, vNameRoot c.name = some "PUnit".toUTF8.toList) := by
  intro it hit
  simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
  subst hit
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; rfl

private theorem vFalseDecl_roots : ∀ it ∈ vFalseDecl.types,
    vNameRoot it.name = some "False".toUTF8.toList ∧
    (∀ c ∈ it.ctors, vNameRoot c.name = some "False".toUTF8.toList) := by
  intro it hit
  simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
  subst hit
  exact ⟨rfl, fun _ hc => nomatch hc⟩

private theorem vTrueDecl_roots : ∀ it ∈ vTrueDecl.types,
    vNameRoot it.name = some "True".toUTF8.toList ∧
    (∀ c ∈ it.ctors, vNameRoot c.name = some "True".toUTF8.toList) := by
  intro it hit
  simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
  subst hit
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; rfl

theorem vNatDecl_wf : vNatDecl.WF envQuot := by
  let natZeroCtor : VInductCtor :=
    { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
  let natSuccCtor : VInductCtor :=
    { name := vNameNatSucc, fields := [.const vNameNat []],
      fieldSorts := [.succ .zero], indices := [] }
  have hRecTrue : vNatDecl.isRec = true := by
    simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vNatDecl]
  have hRf0 : vNatDecl.recFieldsOf natZeroCtor = [] := rfl
  have hRf1 : vNatDecl.recFieldsOf natSuccCtor = [(0, [], 0, [])] := by
    simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
      VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
      VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
      VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl, natSuccCtor]
  have hNatSynth : vNatDecl.synthClosedBool = true := by
    have hNonRec : vNatDecl.isNonRecStruct = false := by
      simp [VInductDecl.isNonRecStruct, hRecTrue]
    have hUnit : vNatDecl.isUnitStruct = false := by
      simp [VInductDecl.isUnitStruct, hRecTrue]
    have hMinor : vNatDecl.minorTele =
        [vNatDecl.minorBase 0 natZeroCtor, (vNatDecl.minorBase 0 natSuccCtor).liftN 1 0] := rfl
    have hMinorBase0 : vNatDecl.minorBase 0 natZeroCtor =
        .app (.bvar 0) (.const vNameNatZero []) := rfl
    have hMinorBase1 : vNatDecl.minorBase 0 natSuccCtor =
        .forallE (.const vNameNat [])
          (.forallE (.app (.bvar 1) (.bvar 0))
            (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
      unfold VInductDecl.minorBase
      rw [hRf1]
      rfl
    have hIota : vNatDecl.iotaDefEqs =
        [vNatDecl.mkIotaDefEq 0 0
          { name := vNameNat, indices := [], ctors := [natZeroCtor, natSuccCtor] } natZeroCtor,
         vNatDecl.mkIotaDefEq 0 1
          { name := vNameNat, indices := [], ctors := [natZeroCtor, natSuccCtor] } natSuccCtor] :=
      rfl
    unfold VInductDecl.synthClosedBool
    rw [VInductDecl.allDefEqs, hIota]
    simp only [VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
      VInductDecl.unitEqDefEq?, hNonRec, hUnit, VInductDecl.recTypeExpr, VInductDecl.mkIotaDefEq,
      hMinor, hMinorBase0, hMinorBase1, hRf0, hRf1]
    decide
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool hNatSynth }
  · simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero",
      VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ",
      VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro nm hnm
    have hrt : vNameRoot nm = some "Nat".toUTF8.toList := by
      simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl <;> rfl
    exact addQuot_const_none_of_root
      (addInduct_const_none_of_root rfl hrt vEqDecl_roots (by decide)) hrt (by decide)
  · intro it hit
    simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc
    simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
    · refine ⟨?_, (fun _ h => nomatch h), .nil⟩
      have hNatTy : (vNatDecl.addIndTypes envQuot).HasType 0 []
          (.const vNameNat []) (.sort (.succ .zero)) := by
        apply VEnv.HasType.const (ci := ⟨0, .sort (.succ .zero)⟩)
        · simp [VInductDecl.addIndTypes, vNatDecl, VEnv.addConstRaw, VInductDecl.indTypeExpr,
            VExpr.foralls]
        · rfl
        · intro _ h; cases h
      have hpos : vNatDecl.IsPosField 0 (.const vNameNat []) := by
        right
        simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
          VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
          VInductDecl.indLvls, VLevel.params, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
          VInductDecl.numParams, VExpr.bvars, vNatDecl]
      exact .cons trivial (Or.inl (VLevel.le_refl _)) hNatTy hpos .nil

theorem nv_nat_wfStd3 : VEnv.WFStd3 envNat :=
  .decl (d := .induct vNatDecl) nv_quot_wfStd3 trivial (.induct vNatDecl_wf)

theorem nv_nat_wf : VEnv.WF envNat :=
  nv_nat_wfStd3.toWF

/-- Concrete $\iota$-reduction witness for `Nat.rec` on `Nat.succ` (second $\iota$-rule). -/
theorem nv_nat_iota_red :
    ∃ df ∈ vNatDecl.iotaDefEqs,
      envNat.IsDefEq df.uvars [] df.lhs df.rhs df.type := by
  have hmem : vNatDecl.mkIotaDefEq 0 1
      { name := vNameNat, indices := [], ctors :=
          [ { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }
          , { name := vNameNatSucc, fields := [.const vNameNat []],
              fieldSorts := [.succ .zero], indices := [] } ] }
      { name := vNameNatSucc, fields := [.const vNameNat []],
        fieldSorts := [.succ .zero], indices := [] } ∈ vNatDecl.iotaDefEqs := by
    simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, VInductDecl.allCtors,
      VInductDecl.allCtors.go, vNatDecl]
  have hall : _ ∈ vNatDecl.allDefEqs := List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hmem)))
  have hwf := vNatDecl_wf.synth_closed.2.2.2 _ hall
  have h1 := VEnv.IsDefEq.extra (env := envNat) (U := _) (Γ := [])
    (ls := VLevel.params _) (Or.inr hall) (VLevel.params_length _) (VLevel.params_wf _)
  rw [VExpr.instL_id hwf.1.1, VExpr.instL_id hwf.2.1.1, VExpr.instL_id hwf.2.2.1] at h1
  exact ⟨_, hmem, h1⟩

theorem vBoolDecl_wf : vBoolDecl.WF envNat := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false",
      VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true",
      VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"⟩,
      ⟨VName.mkStr2_ne_of_snd_ne (by decide), VName.mkStr2_ne_of_snd_ne (by decide)⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro nm hnm
    have hrt : vNameRoot nm = some "Bool".toUTF8.toList := by
      simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl <;> rfl
    exact addInduct_const_none_of_root
      (addQuot_const_none_of_root
        (addInduct_const_none_of_root rfl hrt vEqDecl_roots (by decide)) hrt (by decide))
      hrt vNatDecl_roots (by decide)
  · intro it hit
    simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc
    simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨.nil, (fun _ h => nomatch h), .nil⟩

theorem nv_bool_wfStd3 : VEnv.WFStd3 envBool :=
  .decl (d := .induct vBoolDecl) nv_nat_wfStd3 trivial (.induct vBoolDecl_wf)

theorem nv_bool_wf : VEnv.WF envBool :=
  nv_bool_wfStd3.toWF

theorem vProdDecl_wf : vProdDecl.WF envBool := by
  refine
    { nonempty := by decide
    , level_wf := ⟨Nat.zero_lt_two, Nat.lt_succ_self 1⟩
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := ?_
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vProdDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "Prod" "Prod" "mk",
      VName.mkStr1_ne_mkStr2 "Prod" "Prod" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro nm hnm
    have hrt : vNameRoot nm = some "Prod".toUTF8.toList := by
      simp only [VInductDecl.allDeclaredNames, vProdDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact addInduct_const_none_of_root
      (addInduct_const_none_of_root
        (addQuot_const_none_of_root
          (addInduct_const_none_of_root rfl hrt vEqDecl_roots (by decide)) hrt (by decide))
        hrt vNatDecl_roots (by decide))
      hrt vBoolDecl_roots (by decide)
  · exact .cons (VEnv.HasType.sort (l := .succ (.param 0)) Nat.zero_lt_two)
      (.cons (VEnv.HasType.sort (l := .succ (.param 1)) (Nat.lt_succ_self 1)) .nil)
  · intro it hit
    simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc
    simp only [vProdDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    refine ⟨?_, (fun _ h => nomatch h), .nil⟩
    exact .cons Nat.zero_lt_two (Or.inl (VLevel.succ_le_succ (VLevel.le_max_left _ _)))
      (VEnv.HasType.bvar (.succ .zero)) (Or.inl rfl)
      (.cons (Nat.lt_succ_self 1) (Or.inl (VLevel.succ_le_succ (VLevel.le_max_right _ _)))
        (VEnv.HasType.bvar (.succ .zero)) (Or.inl rfl) .nil)

theorem nv_prod_wfStd3 : VEnv.WFStd3 envProd :=
  .decl (d := .induct vProdDecl) nv_bool_wfStd3 trivial (.induct vProdDecl_wf)

theorem nv_prod_wf : VEnv.WF envProd :=
  nv_prod_wfStd3.toWF

/-- Concrete projection-reduction witness for `Prod`: both `proj 0 (Prod.mk a b) ≡ a` and
`proj 1 (Prod.mk a b) ≡ b` hold in `envProd.IsDefEq`. -/
theorem nv_prod_proj_red :
    vProdDecl.projRedDefEqs.length = 2 ∧
    ∀ df ∈ vProdDecl.projRedDefEqs,
      envProd.IsDefEq df.uvars [] df.lhs df.rhs df.type := by
  refine ⟨by decide, fun df hdf => ?_⟩
  have hall : df ∈ vProdDecl.allDefEqs := by
    simp only [VInductDecl.allDefEqs, List.mem_append]
    exact Or.inl (Or.inr hdf)
  have hwf := vProdDecl_wf.synth_closed.2.2.2 df hall
  have h1 := VEnv.IsDefEq.extra (env := envProd) (U := df.uvars) (Γ := [])
    (ls := VLevel.params df.uvars) (Or.inr hall) (VLevel.params_length _) (VLevel.params_wf _)
  rw [VExpr.instL_id hwf.1.1, VExpr.instL_id hwf.2.1.1, VExpr.instL_id hwf.2.2.1] at h1
  exact h1

/-- Concrete structure-$\eta$ witness for `Prod`: `p ≡ Prod.mk α β (proj 0 p) (proj 1 p)`
holds in `envProd.IsDefEq`. -/
theorem nv_prod_struct_eta :
    ∃ df : VDefEq, vProdDecl.structEtaDefEq? = some df ∧
      envProd.IsDefEq df.uvars [] df.lhs df.rhs df.type := by
  cases he : vProdDecl.structEtaDefEq? with
  | none => cases he
  | some df =>
    have hall : df ∈ vProdDecl.allDefEqs := by
      simp [VInductDecl.allDefEqs, he]
    have hwf := vProdDecl_wf.synth_closed.2.2.2 df hall
    have h1 := VEnv.IsDefEq.extra (env := envProd) (U := df.uvars) (Γ := [])
      (ls := VLevel.params df.uvars) (Or.inr hall) (VLevel.params_length _) (VLevel.params_wf _)
    rw [VExpr.instL_id hwf.1.1, VExpr.instL_id hwf.2.1.1, VExpr.instL_id hwf.2.2.1] at h1
    exact ⟨df, rfl, h1⟩

theorem vPUnitDecl_wf : vPUnitDecl.WF envProd := by
  refine
    { nonempty := by decide
    , level_wf := Nat.zero_lt_one
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inl (VLevel.isNotZero_succ _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => by have := h.1 (fun _ => 0); cases this)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vPUnitDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "PUnit" "PUnit" "unit",
      VName.mkStr1_ne_mkStr2 "PUnit" "PUnit" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro nm hnm
    have hrt : vNameRoot nm = some "PUnit".toUTF8.toList := by
      simp only [VInductDecl.allDeclaredNames, vPUnitDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact addInduct_const_none_of_root
      (addInduct_const_none_of_root
        (addInduct_const_none_of_root
          (addQuot_const_none_of_root
            (addInduct_const_none_of_root rfl hrt vEqDecl_roots (by decide)) hrt (by decide))
          hrt vNatDecl_roots (by decide))
        hrt vBoolDecl_roots (by decide))
      hrt vProdDecl_roots (by decide)
  · intro it hit
    simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc
    simp only [vPUnitDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨.nil, (fun _ h => nomatch h), .nil⟩

theorem nv_punit_wfStd3 : VEnv.WFStd3 envPUnit :=
  .decl (d := .induct vPUnitDecl) nv_prod_wfStd3 trivial (.induct vPUnitDecl_wf)

theorem nv_punit_wf : VEnv.WF envPUnit :=
  nv_punit_wfStd3.toWF

/-- Concrete unit-like equality witness for `PUnit.{u}` (`fun (a b : PUnit.{u}) => a ≡ b`). -/
theorem nv_punit_unit_eq :
    ∃ df : VDefEq, vPUnitDecl.unitEqDefEq? = some df ∧
      envPUnit.IsDefEq df.uvars [] df.lhs df.rhs df.type := by
  cases hu : vPUnitDecl.unitEqDefEq? with
  | none => cases hu
  | some df =>
    have hall : df ∈ vPUnitDecl.allDefEqs := by
      simp [VInductDecl.allDefEqs, hu]
    have hwf := vPUnitDecl_wf.synth_closed.2.2.2 df hall
    have h1 := VEnv.IsDefEq.extra (env := envPUnit) (U := df.uvars) (Γ := [])
      (ls := VLevel.params df.uvars) (Or.inr hall) (VLevel.params_length _) (VLevel.params_wf _)
    rw [VExpr.instL_id hwf.1.1, VExpr.instL_id hwf.2.1.1, VExpr.instL_id hwf.2.2.1] at h1
    exact ⟨df, rfl, h1⟩

theorem vFalseDecl_wf : vFalseDecl.WF envPUnit := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ⟨fun _ => Or.inr trivial, fun _ => rfl⟩
    , isK_iff := ⟨(fun h => by cases h), (fun h => False.elim h.2)⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    exact VName.mkStr1_ne_mkStr2 "False" "False" "rec"
  · intro nm hnm
    have hrt : vNameRoot nm = some "False".toUTF8.toList := by
      simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl <;> rfl
    exact addInduct_const_none_of_root
      (addInduct_const_none_of_root
        (addInduct_const_none_of_root
          (addInduct_const_none_of_root
            (addQuot_const_none_of_root
              (addInduct_const_none_of_root rfl hrt vEqDecl_roots (by decide)) hrt (by decide))
            hrt vNatDecl_roots (by decide))
          hrt vBoolDecl_roots (by decide))
        hrt vProdDecl_roots (by decide))
      hrt vPUnitDecl_roots (by decide)
  · intro it hit
    simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc
    simp only [vFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; cases hc

theorem nv_false_wfStd3 : VEnv.WFStd3 envFalse :=
  .decl (d := .induct vFalseDecl) nv_punit_wfStd3 trivial (.induct vFalseDecl_wf)

theorem nv_false_wf : VEnv.WF envFalse :=
  nv_false_wfStd3.toWF

theorem vTrueDecl_wf : vTrueDecl.WF envFalse := by
  refine
    { nonempty := by decide
    , level_wf := trivial
    , names_nodup := ?_
    , names_fresh := ?_
    , params_wf := .nil
    , indices_wf := ?_
    , ctors_wf := ?_
    , largeElim_iff := ?_
    , isK_iff := ⟨fun _ => ⟨VLevel.isZero_zero, rfl⟩, fun _ => rfl⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  · simp only [VInductDecl.allDeclaredNames, vTrueDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨VName.mkStr1_ne_mkStr2 "True" "True" "intro",
      VName.mkStr1_ne_mkStr2 "True" "True" "rec"⟩,
      VName.mkStr2_ne_of_snd_ne (by decide)⟩
  · intro nm hnm
    have hrt : vNameRoot nm = some "True".toUTF8.toList := by
      simp only [VInductDecl.allDeclaredNames, vTrueDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    exact addInduct_const_none_of_root
      (addInduct_const_none_of_root
        (addInduct_const_none_of_root
          (addInduct_const_none_of_root
            (addInduct_const_none_of_root
              (addQuot_const_none_of_root
                (addInduct_const_none_of_root rfl hrt vEqDecl_roots (by decide)) hrt (by decide))
              hrt vNatDecl_roots (by decide))
            hrt vBoolDecl_roots (by decide))
          hrt vProdDecl_roots (by decide))
        hrt vPUnitDecl_roots (by decide))
      hrt vFalseDecl_roots (by decide)
  · intro it hit
    simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit; exact .nil
  · intro it hit c hc
    simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
    subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨.nil, (fun _ h => nomatch h), .nil⟩
  · constructor
    · intro _; right; intro i hi; cases hi
    · intro _; rfl

theorem nv_true_wfStd3 : VEnv.WFStd3 envTrue :=
  .decl (d := .induct vTrueDecl) nv_false_wfStd3 trivial (.induct vTrueDecl_wf)

theorem nv_true_wf : VEnv.WF envTrue :=
  nv_true_wfStd3.toWF

/-! ## 5. Witness 4: `def id` + `thm id_rfl` (`rfl` Proof Exercising δ + β + `Eq.refl`) -/

/-- Type of `id.{u} : ∀ (α : Sort u) (a : α), α`. -/
@[expose] def vIdType : VExpr :=
  .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))

/-- Body of `id.{u} := fun (α : Sort u) (a : α) => a`. -/
@[expose] def vIdVal : VExpr :=
  .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0))

/-- Environment extending `envTrue` with `def id`. -/
@[expose] def envId : VEnv :=
  (envTrue.addConstRaw vNameId ⟨1, vIdType⟩).addDefEq
    ⟨1, .const vNameId [.param 0], vIdVal, vIdType⟩

theorem nv_id_addDecl : VEnv.AddDecl envTrue (.defn vNameId 1 vIdType vIdVal) envId := by
  have hfresh : envTrue.constants vNameId = none :=
    addInduct_const_none_of_root
      (addInduct_const_none_of_root
        (addInduct_const_none_of_root
          (addInduct_const_none_of_root
            (addInduct_const_none_of_root
              (addInduct_const_none_of_root
                (addQuot_const_none_of_root
                  (addInduct_const_none_of_root rfl rfl vEqDecl_roots (by decide))
                  rfl (by decide))
                rfl vNatDecl_roots (by decide))
              rfl vBoolDecl_roots (by decide))
            rfl vProdDecl_roots (by decide))
          rfl vPUnitDecl_roots (by decide))
        rfl vFalseDecl_roots (by decide))
      rfl vTrueDecl_roots (by decide)
  have hty : envTrue.HasType 1 [] vIdType
      (.sort (.imax (.succ (.param 0)) (.imax (.param 0) (.param 0)))) :=
    .forallEDF (VEnv.HasType.sort Nat.zero_lt_one)
      (.forallEDF (VEnv.HasType.bvar .zero) (VEnv.HasType.bvar (.succ .zero)))
  have hval : envTrue.HasType 1 [] vIdVal vIdType :=
    .lamDF (VEnv.HasType.sort Nat.zero_lt_one)
      (.lamDF (VEnv.HasType.bvar .zero) (VEnv.HasType.bvar .zero))
  exact .defn hfresh hty hval (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))

theorem nv_id_wfStd3 : VEnv.WFStd3 envId :=
  .decl (d := .defn vNameId 1 vIdType vIdVal) nv_true_wfStd3 trivial nv_id_addDecl

theorem nv_id_wf : VEnv.WF envId :=
  nv_id_wfStd3.toWF

/-- Concrete δ-unfolding witness: `id.{u} ≡ fun α a => a` in `envId`. -/
theorem nv_id_unfold :
    envId.IsDefEq 1 [] (.const vNameId [.param 0]) vIdVal vIdType := by
  have h1 := VEnv.IsDefEq.extra (env := envId) (U := 1) (Γ := [])
    (df := ⟨1, .const vNameId [.param 0], vIdVal, vIdType⟩) (ls := [.param 0])
    (Or.inr rfl) rfl (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl; exact Nat.zero_lt_one)
  simpa [vIdVal, vIdType, VExpr.instL, VLevel.inst] using h1

/-- Type of `id_rfl.{u} : ∀ (α : Sort u) (a : α), Eq.{u} α (id.{u} α a) a`. -/
@[expose] def vIdRflType : VExpr :=
  .forallE (.sort (.param 0))
    (.forallE (.bvar 0)
      (VExpr.apps (.const vNameEq [.param 0])
        [.bvar 1, VExpr.apps (.const vNameId [.param 0]) [.bvar 1, .bvar 0], .bvar 0]))

/-- Proof term `fun (α : Sort u) (a : α) => Eq.refl.{u} α a`. -/
@[expose] def vIdRflVal : VExpr :=
  .lam (.sort (.param 0))
    (.lam (.bvar 0)
      (VExpr.apps (.const vNameEqRefl [.param 0]) [.bvar 1, .bvar 0]))

/-- Full certified prelude environment (`Eq`, `Quot`, `Nat`, `Bool`, `Prod`, `PUnit`, `False`,
`True`, `id`, `id_rfl`). -/
@[expose] def envPrelude : VEnv :=
  envId.addConstRaw vNameIdRfl ⟨1, vIdRflType⟩

private theorem envEq_le_envId : envEq.LE envId :=
  VEnv.le_trans (VEnv.le_addQuot nv_quot_precond)
    (VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                nv_id_addDecl.le))))))

theorem nv_id_rfl_addDecl :
    VEnv.AddDecl envId (.thm vNameIdRfl 1 vIdRflType vIdRflVal) envPrelude := by
  have hfresh : envId.constants vNameIdRfl = none := by
    have hne : vNameIdRfl ≠ vNameId := VName.mkStr1_ne_of_ne (by decide)
    have htrue : envTrue.constants vNameIdRfl = none :=
      addInduct_const_none_of_root
        (addInduct_const_none_of_root
          (addInduct_const_none_of_root
            (addInduct_const_none_of_root
              (addInduct_const_none_of_root
                (addInduct_const_none_of_root
                  (addQuot_const_none_of_root
                    (addInduct_const_none_of_root rfl rfl vEqDecl_roots (by decide))
                    rfl (by decide))
                  rfl vNatDecl_roots (by decide))
                rfl vBoolDecl_roots (by decide))
              rfl vProdDecl_roots (by decide))
            rfl vPUnitDecl_roots (by decide))
          rfl vFalseDecl_roots (by decide))
        rfl vTrueDecl_roots (by decide)
    simp [envId, VEnv.addDefEq, VEnv.addConstRaw, hne, htrue]
  let Γ2 : List VExpr := [.bvar 0, .sort (.param 0)]
  have hEqC : envId.constants vNameEq = some ⟨1, vEqType⟩ :=
    envEq_le_envId.1 vNameEq ⟨1, vEqType⟩ nv_quot_precond.1
  have hEqReflC : envId.constants vNameEqRefl = some ⟨1, vEqReflType⟩ :=
    envEq_le_envId.1 vNameEqRefl ⟨1, vEqReflType⟩ nv_quot_precond.2.1
  have hEqTy : envId.HasType 1 Γ2 (.const vNameEq [.param 0]) vEqType := by
    have h := VEnv.HasType.const (env := envId) (U := 1) (Γ := Γ2) (ls := VLevel.params 1) hEqC rfl
      (VLevel.params_wf 1)
    rwa [VExpr.instL_id vEqType_wf.1] at h
  have hEqReflTy : envId.HasType 1 Γ2 (.const vNameEqRefl [.param 0]) vEqReflType := by
    have h := VEnv.HasType.const (env := envId) (U := 1) (Γ := Γ2) (ls := VLevel.params 1)
      hEqReflC rfl (VLevel.params_wf 1)
    rwa [VExpr.instL_id vEqReflType_wf.1] at h
  have hAlpha : envId.HasType 1 Γ2 (.bvar 1) (.sort (.param 0)) := VEnv.HasType.bvar (.succ .zero)
  have hA : envId.HasType 1 Γ2 (.bvar 0) (.bvar 1) := VEnv.HasType.bvar .zero
  -- Prove `id.{u} α a ≡ a : α` in `Γ2` via `nv_id_unfold` + `beta`!
  have hIdUnfold2 : envId.IsDefEq 1 Γ2 (.const vNameId [.param 0]) vIdVal vIdType := by
    have hw := VEnv.IsDefEq.weakenN (Δ := Γ2) nv_id_wf.closed nv_id_unfold
    have hcl0 : (VExpr.const vNameId [.param 0]).ClosedN 0 := trivial
    have hclV : vIdVal.ClosedN 0 := (VExpr.wf_of_wfBool (U := 1) (n := 0) (by decide)).2
    have hclT : vIdType.ClosedN 0 := (VExpr.wf_of_wfBool (U := 1) (n := 0) (by decide)).2
    simpa [VExpr.liftN_closed hcl0, VExpr.liftN_closed hclV, VExpr.liftN_closed hclT] using hw
  have hIdAppAlpha : envId.IsDefEq 1 Γ2
      (.app (.const vNameId [.param 0]) (.bvar 1))
      (.lam (.bvar 1) (.bvar 0))
      (.forallE (.bvar 1) (.bvar 2)) := by
    have h1 := VEnv.IsDefEq.appDF hIdUnfold2 hAlpha
    have hb : envId.IsDefEq 1 Γ2
        (.app vIdVal (.bvar 1))
        ((VExpr.lam (.bvar 0) (.bvar 0)).inst (.bvar 1) 0)
        ((VExpr.forallE (.bvar 0) (.bvar 1)).inst (.bvar 1) 0) :=
      .beta (VEnv.HasType.sort (l := .param 0) Nat.zero_lt_one)
        (.lamDF (VEnv.HasType.bvar .zero) (VEnv.HasType.bvar .zero)) hAlpha
    simpa [VExpr.inst, VExpr.liftN] using VEnv.IsDefEq.trans h1 hb
  have hIdAppA : envId.IsDefEq 1 Γ2
      (VExpr.apps (.const vNameId [.param 0]) [.bvar 1, .bvar 0])
      (.bvar 0) (.bvar 1) := by
    have h1 := VEnv.IsDefEq.appDF hIdAppAlpha hA
    have hb : envId.IsDefEq 1 Γ2
        (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0))
        ((VExpr.bvar 0).inst (.bvar 0) 0)
        ((VExpr.bvar 2).inst (.bvar 0) 0) :=
      .beta hAlpha (VEnv.HasType.bvar .zero) hA
    simpa [VExpr.apps, VExpr.inst, VExpr.liftN] using VEnv.IsDefEq.trans h1 hb
  -- Type equality `Eq.{u} α (id.{u} α a) a ≡ Eq.{u} α a a : Prop`
  have hEqAlpha : envId.HasType 1 Γ2
      (.app (.const vNameEq [.param 0]) (.bvar 1))
      (.forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero))) :=
    VEnv.IsDefEq.appDF hEqTy hAlpha
  have hEqDefEq : envId.IsDefEq 1 Γ2
      (VExpr.apps (.const vNameEq [.param 0])
        [.bvar 1, VExpr.apps (.const vNameId [.param 0]) [.bvar 1, .bvar 0], .bvar 0])
      (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0])
      (.sort .zero) := by
    have hstep1 := VEnv.IsDefEq.appDF hEqAlpha hIdAppA
    have hstep2 := VEnv.IsDefEq.appDF hstep1 hA
    simpa [VExpr.apps, VExpr.inst, VExpr.liftN] using hstep2
  -- `vIdRflType : Prop`
  have hTypeProp : envId.HasType 1 [] vIdRflType (.sort .zero) := by
    have h0 : envId.HasType 1 [] vIdRflType
        (.sort (.imax (.succ (.param 0)) (.imax (.param 0) .zero))) :=
      .forallEDF (VEnv.HasType.sort Nat.zero_lt_one)
        (.forallEDF (VEnv.HasType.bvar .zero) hEqDefEq.refl_l)
    refine VEnv.HasType.sort_equiv h0 ⟨Nat.zero_lt_one, ⟨Nat.zero_lt_one, trivial⟩⟩ trivial ?_
    intro v; simp [VLevel.eval]
  -- `vIdRflVal : vIdRflType`
  have hReflBody : envId.HasType 1 Γ2
      (VExpr.apps (.const vNameEqRefl [.param 0]) [.bvar 1, .bvar 0])
      (VExpr.apps (.const vNameEq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]) := by
    have h1 := VEnv.IsDefEq.appDF hEqReflTy hAlpha
    exact VEnv.IsDefEq.appDF h1 hA
  have hBodyConverted : envId.HasType 1 Γ2
      (VExpr.apps (.const vNameEqRefl [.param 0]) [.bvar 1, .bvar 0])
      (VExpr.apps (.const vNameEq [.param 0])
        [.bvar 1, VExpr.apps (.const vNameId [.param 0]) [.bvar 1, .bvar 0], .bvar 0]) :=
    .defeq (.symm hEqDefEq) hReflBody
  have hValTy : envId.HasType 1 [] vIdRflVal vIdRflType :=
    .lamDF (VEnv.HasType.sort Nat.zero_lt_one)
      (.lamDF (VEnv.HasType.bvar .zero) hBodyConverted)
  exact .thm hfresh hTypeProp hValTy
    (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))

theorem nv_id_rfl_wfStd3 : VEnv.WFStd3 envPrelude :=
  .decl (d := .thm vNameIdRfl 1 vIdRflType vIdRflVal) nv_id_wfStd3 trivial nv_id_rfl_addDecl

theorem nv_prelude_wf : VEnv.WF envPrelude :=
  nv_id_rfl_wfStd3.toWF

/-! ## 6. Witness 5: Layer 1B `TrExprS`, `TrProj`, `TrExpr`, & `TrEnvStd3` Witnesses -/

/-- Concrete `LkExpr` for `fun (α : Sort u) (a : α) => a`. -/
@[expose] def lkIdVal : LkExpr :=
  .lam (lkStrName1 "α") (.sort (.param (lkStrName1 "u")))
    (.lam (lkStrName1 "a") (.bvar 0) (.bvar 0) .default) .default

/-- Concrete `TrExprS` + `TrExpr` witness for `lkIdVal` translating to `vIdVal`. -/
theorem nv_trExpr_id :
    TrExprS envPrelude {} [lkStrName1 "u"] .empty lkIdVal vIdVal ∧
    TrExpr envPrelude {} [lkStrName1 "u"] .empty lkIdVal vIdVal := by
  have htrs : TrExprS envPrelude {} [lkStrName1 "u"] .empty lkIdVal vIdVal := by
    apply TrExprS.lam
    · exact .sort (by simp [lkLevelToVLevel, lkLookupParamIdx])
    · apply TrExprS.lam
      · exact .bvar rfl
      · exact .bvar rfl
  have hty : envPrelude.HasType 1 [] vIdVal vIdType :=
    .lamDF (VEnv.HasType.sort Nat.zero_lt_one)
      (.lamDF (VEnv.HasType.bvar .zero) (VEnv.HasType.bvar .zero))
  exact ⟨htrs, TrExpr.of_trExprS htrs hty⟩

/-- Concrete ground `LkExpr` exercising `.letE` ($\zeta$-reduction), `.mdata` erasure, and
`.lit (.natVal 2)` desugaring to `Nat.succ (Nat.succ Nat.zero)`. -/
@[expose] def lkLetMdataNat2 : LkExpr :=
  .letE (lkStrName1 "x") (.const (lkStrName1 "Nat") []) (.lit (.natVal 2))
    (.mdata [] (.bvar 0)) false

private theorem envNat_le_envPrelude : envNat.LE envPrelude :=
  VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
    (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
            (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le)))))

/-- Concrete `TrExprS` + `TrExpr` + `lkExprIsGround` witness for `lkLetMdataNat2` → `trNatLit 2`. -/
theorem nv_trExpr_let_mdata_lit :
    TrExprS envPrelude {} [] .empty lkLetMdataNat2 (trNatLit 2) ∧
    TrExpr envPrelude {} [] .empty lkLetMdataNat2 (trNatLit 2) ∧
    lkExprIsGround lkLetMdataNat2 = true := by
  have hNatC : envPrelude.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    apply envNat_le_envPrelude.1
    have h1 : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
    have h2 : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
    have h3 : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
    simp [envNat, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, h1, h2, h3, VInductDecl.indTypeExpr, VExpr.foralls]
  have hZeroC : envPrelude.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    apply envNat_le_envPrelude.1
    have h1 : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    have h2 : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
    simp [envNat, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, h1, h2, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars]
  have hSuccC : envPrelude.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ := by
    apply envNat_le_envPrelude.1
    have h1 : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    simp [envNat, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, h1, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars]
  have hNatTy : envPrelude.HasType 0 [] (.const vNameNat []) (.sort (.succ .zero)) :=
    VEnv.HasType.const hNatC rfl (fun _ h => nomatch h)
  have h0 : envPrelude.HasType 0 [] vNatZero (.const vNameNat []) :=
    VEnv.HasType.const hZeroC rfl (fun _ h => nomatch h)
  have hS : envPrelude.HasType 0 [] vNatSucc (.forallE (.const vNameNat []) (.const vNameNat [])) :=
    VEnv.HasType.const hSuccC rfl (fun _ h => nomatch h)
  have h2 : envPrelude.HasType 0 [] (trNatLit 2) (.const vNameNat []) :=
    VEnv.HasType.app hS (VEnv.HasType.app hS h0)
  have htrs : TrExprS envPrelude {} [] .empty lkLetMdataNat2 (trNatLit 2) :=
    .letE (.const rfl) .lit hNatTy h2 (.mdata (.bvar rfl))
  exact ⟨htrs, TrExpr.of_trExprS htrs h2, htrs.isGround_of_empty⟩

/-- Minimal `LkEnv` declaring `Prod` and `Prod.mk` for testing `TrProj`. -/
@[expose] def lkEnvProd : LkEnv :=
  let prodInfo : LkConstInfo := .inductInfo
    { toConstantVal := ⟨lkStrName1 "Prod", [lkStrName1 "u", lkStrName1 "v"], .sort .zero⟩
    , numParams := 2
    , numIndices := 0
    , all := [lkStrName1 "Prod"]
    , ctors := [lkStrName2 "Prod" "mk"]
    , numNested := 0
    , isRec := false
    , isUnsafe := false
    , isReflexive := false }
  let prodMkInfo : LkConstInfo := .ctorInfo
    { toConstantVal := ⟨lkStrName2 "Prod" "mk", [lkStrName1 "u", lkStrName1 "v"], .sort .zero⟩
    , induct := lkStrName1 "Prod"
    , cidx := 0
    , numParams := 2
    , numFields := 2
    , isUnsafe := false }
  { constants := [(lkStrName1 "Prod", prodInfo), (lkStrName2 "Prod" "mk", prodMkInfo)] }

/-- Concrete `.proj Prod 0 (Prod.mk.{0, 0} Nat Bool 0 Bool.true)` witness exercising `TrProj`
with recursor-based projection `mkStructProj` and the non-`Prop` guard! -/
theorem nv_trExpr_prod_proj :
    ∃ projE : VExpr,
      TrExprS envPrelude lkEnvProd [] .empty
        (.proj (lkStrName1 "Prod") 0
          (lkMkAppSpine (.const (lkStrName2 "Prod" "mk") [.zero, .zero])
            [.const (lkStrName1 "Nat") [], .const (lkStrName1 "Bool") [],
             .lit (.natVal 0), .const (lkStrName2 "Bool" "true") []]))
        projE ∧
      envPrelude.HasType 0 [] projE (.const vNameNat []) := by
  have hProdLe : envProd.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
          (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le)))
  have hBoolLe : envBool.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf) hProdLe
  have hNatC : envPrelude.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ := by
    apply envNat_le_envPrelude.1
    have h1 : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
    have h2 : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
    have h3 : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
    simp [envNat, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, h1, h2, h3, VInductDecl.indTypeExpr, VExpr.foralls]
  have hZeroC : envPrelude.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ := by
    apply envNat_le_envPrelude.1
    have h1 : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    have h2 : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
    simp [envNat, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vNatDecl,
      VEnv.addConstRaw, h1, h2, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars]
  have hBoolC : envPrelude.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    apply hBoolLe.1
    have h1 : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
    have h2 : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
    have h3 : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
    simp [envBool, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vBoolDecl,
      VEnv.addConstRaw, h1, h2, h3, VInductDecl.indTypeExpr, VExpr.foralls]
  have hTrueC : envPrelude.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    apply hBoolLe.1
    have h1 : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    simp [envBool, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vBoolDecl,
      VEnv.addConstRaw, h1, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars]
  let prodMkCtor : VInductCtor :=
    { name := vNameProdMk
    , fields := [.bvar 1, .bvar 1]
    , fieldSorts := [.succ (.param 0), .succ (.param 1)]
    , indices := [] }
  let prodIt : VInductType :=
    { name := vNameProd
    , indices := []
    , ctors := [prodMkCtor] }
  have hProdC : envPrelude.constants vNameProd =
      some ⟨2, vProdDecl.indTypeExpr prodIt⟩ := by
    apply hProdLe.1
    have h1 : vNameProd ≠ vNameProd.mkRec := VName.mkStr1_ne_mkStr2 "Prod" "Prod" "rec"
    have h2 : vNameProd ≠ vNameProdMk := VName.mkStr1_ne_mkStr2 "Prod" "Prod" "mk"
    simp [envProd, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vProdDecl,
      VEnv.addConstRaw, h1, h2, prodIt, prodMkCtor]
  have hProdMkC : envPrelude.constants vNameProdMk =
      some ⟨2, vProdDecl.ctorTypeExpr prodIt prodMkCtor⟩ := by
    apply hProdLe.1
    have h1 : vNameProdMk ≠ vNameProd.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
    simp [envProd, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, VInductDecl.addCtors, VInductDecl.addIndTypes, vProdDecl,
      VEnv.addConstRaw, h1, prodIt, prodMkCtor]
  have hProdRecC : envPrelude.constants vNameProd.mkRec =
      some ⟨3, vProdDecl.recTypeExpr 0 prodIt⟩ := by
    apply hProdLe.1
    simp [envProd, VInductDecl.addInduct, VEnv.addDefEqList, VInductDecl.addRecs,
      VInductDecl.addRecs.go, vProdDecl, VEnv.addConstRaw, VInductDecl.recUvars, prodIt, prodMkCtor]
  have hNatTy : envPrelude.HasType 0 [] (.const vNameNat []) (.sort (.succ .zero)) :=
    VEnv.HasType.const hNatC rfl (fun _ h => nomatch h)
  have hBoolTy : envPrelude.HasType 0 [] (.const vNameBool []) (.sort (.succ .zero)) :=
    VEnv.HasType.const hBoolC rfl (fun _ h => nomatch h)
  have h0Ty : envPrelude.HasType 0 [] vNatZero (.const vNameNat []) :=
    VEnv.HasType.const hZeroC rfl (fun _ h => nomatch h)
  have hTrueTy : envPrelude.HasType 0 [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    VEnv.HasType.const hTrueC rfl (fun _ h => nomatch h)
  let pairV : VExpr := VExpr.apps (.const vNameProdMk [.zero, .zero])
    [.const vNameNat [], .const vNameBool [], vNatZero, .const vNameBoolTrue []]
  let pairTy : VExpr := VExpr.apps (.const vNameProd [.zero, .zero])
    [.const vNameNat [], .const vNameBool []]
  have hCtorInstEq : (vProdDecl.ctorTypeExpr prodIt prodMkCtor).instL [.zero, .zero] =
      .forallE (.sort (.succ .zero))
        (.forallE (.sort (.succ .zero))
          (.forallE (.bvar 1)
            (.forallE (.bvar 1)
              (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 3, .bvar 2])))) := rfl
  have hIndInstEq : (vProdDecl.indTypeExpr prodIt).instL [.zero, .zero] =
      .forallE (.sort (.succ .zero))
        (.forallE (.sort (.succ .zero)) (.sort (.succ (.max .zero .zero)))) := rfl
  have hRecInstEq : (vProdDecl.recTypeExpr 0 prodIt).instL [.succ .zero, .zero, .zero] =
      .forallE (.sort (.succ .zero))
        (.forallE (.sort (.succ .zero))
          (.forallE (.forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 1, .bvar 0])
              (.sort (.succ .zero)))
            (.forallE
              (.forallE (.bvar 2)
                (.forallE (.bvar 2)
                  (.app (.bvar 2)
                    (VExpr.apps (.const vNameProdMk [.zero, .zero])
                      [.bvar 4, .bvar 3, .bvar 1, .bvar 0]))))
              (.forallE (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 3, .bvar 2])
                (.app (.bvar 2) (.bvar 0)))))) := rfl
  have hPairTy : envPrelude.HasType 0 [] pairV pairTy := by
    have hc := VEnv.HasType.const (env := envPrelude) (U := 0) (Γ := [])
      (ls := [.zero, .zero]) hProdMkC rfl (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial)
    rw [hCtorInstEq] at hc
    have h1 := VEnv.IsDefEq.appDF hc hNatTy
    have h2 := VEnv.IsDefEq.appDF h1 hBoolTy
    have h3 := VEnv.IsDefEq.appDF h2 h0Ty
    have h4 := VEnv.IsDefEq.appDF h3 hTrueTy
    exact h4
  have hPairTySort : envPrelude.HasType 0 [] pairTy (.sort (.succ (.max .zero .zero))) := by
    have hc := VEnv.HasType.const (env := envPrelude) (U := 0) (Γ := [])
      (ls := [.zero, .zero]) hProdC rfl (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial)
    rw [hIndInstEq] at hc
    have h1 := VEnv.IsDefEq.appDF hc hNatTy
    have h2 := VEnv.IsDefEq.appDF h1 hBoolTy
    exact h2
  -- Concrete projection term `mkStructProj Prod ... [Nat, Bool] [0, 0] pairV 0`
  let projE : VExpr := mkStructProj vNameProd prodMkCtor.fields prodMkCtor.fieldSorts
    [.const vNameNat [], .const vNameBool []] [.zero, .zero] pairV 0
  let motiveE : VExpr := .lam pairTy (.const vNameNat [])
  let minorE : VExpr := .lam (.const vNameNat []) (.lam (.const vNameBool []) (.bvar 1))
  have hProjEq : projE =
      VExpr.apps (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
        [.const vNameNat [], .const vNameBool [], motiveE, minorE, pairV] := rfl
  have hMotiveTy : envPrelude.HasType 0 [] motiveE (.forallE pairTy (.sort (.succ .zero))) :=
    .lamDF hPairTySort (VEnv.IsDefEq.weaken (B := pairTy) nv_prelude_wf.closed hNatTy)
  have hMinorTy : envPrelude.HasType 0 [] minorE
      (.forallE (.const vNameNat [])
        (.forallE (.const vNameBool [])
          (.app motiveE
            (VExpr.apps (.const vNameProdMk [.zero, .zero])
              [.const vNameNat [], .const vNameBool [], .bvar 1, .bvar 0])))) := by
    let ΓNB : List VExpr := [.const vNameBool [], .const vNameNat []]
    have hNatNB : envPrelude.HasType 0 ΓNB (.const vNameNat []) (.sort (.succ .zero)) :=
      VEnv.IsDefEq.weakenN (Δ := ΓNB) nv_prelude_wf.closed hNatTy
    have hBoolNB : envPrelude.HasType 0 ΓNB (.const vNameBool []) (.sort (.succ .zero)) :=
      VEnv.IsDefEq.weakenN (Δ := ΓNB) nv_prelude_wf.closed hBoolTy
    have hPairTyNB : envPrelude.HasType 0 ΓNB pairTy (.sort (.succ (.max .zero .zero))) :=
      VEnv.IsDefEq.weakenN (Δ := ΓNB) nv_prelude_wf.closed hPairTySort
    have hMkNB : envPrelude.HasType 0 ΓNB
        (VExpr.apps (.const vNameProdMk [.zero, .zero])
          [.const vNameNat [], .const vNameBool [], .bvar 1, .bvar 0]) pairTy := by
      have hc := VEnv.HasType.const (env := envPrelude) (U := 0) (Γ := ΓNB)
        (ls := [.zero, .zero]) hProdMkC rfl (fun l hl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> trivial)
      rw [hCtorInstEq] at hc
      have h1 := VEnv.IsDefEq.appDF hc hNatNB
      have h2 := VEnv.IsDefEq.appDF h1 hBoolNB
      have h3 := VEnv.IsDefEq.appDF h2 (VEnv.HasType.bvar (.succ .zero))
      have h4 := VEnv.IsDefEq.appDF h3 (VEnv.HasType.bvar .zero)
      exact h4
    have hMotiveBeta : envPrelude.IsDefEq 0 ΓNB
        (.app motiveE
          (VExpr.apps (.const vNameProdMk [.zero, .zero])
            [.const vNameNat [], .const vNameBool [], .bvar 1, .bvar 0]))
        (.const vNameNat []) (.sort (.succ .zero)) :=
      VEnv.IsDefEq.beta hPairTyNB
        (VEnv.IsDefEq.weaken (B := pairTy) nv_prelude_wf.closed hNatNB) hMkNB
    have hBodyConv : envPrelude.HasType 0 ΓNB (.bvar 1)
        (.app motiveE
          (VExpr.apps (.const vNameProdMk [.zero, .zero])
            [.const vNameNat [], .const vNameBool [], .bvar 1, .bvar 0])) :=
      .defeq (.symm hMotiveBeta) (VEnv.HasType.bvar (.succ .zero))
    exact .lamDF hNatTy
      (.lamDF (VEnv.IsDefEq.weaken (B := .const vNameNat []) nv_prelude_wf.closed hBoolTy)
        hBodyConv)
  -- Direct `projE : Nat` from `Prod.rec.{1, 0, 0}` on `Nat`, `Bool`, `motiveE`, `minorE`, `pairV`
  have hProdRecInst : envPrelude.HasType 0 []
      (.const vNameProd.mkRec [.succ .zero, .zero, .zero])
      ((vProdDecl.recTypeExpr 0 prodIt).instL [.succ .zero, .zero, .zero]) :=
    VEnv.HasType.const hProdRecC rfl (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> trivial)
  have hProjTy : envPrelude.HasType 0 [] projE (.const vNameNat []) := by
    rw [hRecInstEq] at hProdRecInst
    have h1 := VEnv.IsDefEq.appDF hProdRecInst hNatTy
    have h2 := VEnv.IsDefEq.appDF h1 hBoolTy
    have h3 := VEnv.IsDefEq.appDF h2 hMotiveTy
    have h4 := VEnv.IsDefEq.appDF h3 hMinorTy
    have h5 := VEnv.IsDefEq.appDF h4 hPairTy
    have hbm : envPrelude.IsDefEq 0 [] (.app motiveE pairV) (.const vNameNat [])
        (.sort (.succ .zero)) :=
      VEnv.IsDefEq.beta hPairTySort
        (VEnv.IsDefEq.weaken (B := pairTy) nv_prelude_wf.closed hNatTy) hPairTy
    rw [hProjEq]
    exact .defeq hbm h5
  -- Build `TrExprS` for `.proj Prod 0 (Prod.mk.{0, 0} Nat Bool 0 Bool.true)` via `TrProj`
  have hTrPair : TrExprS envPrelude lkEnvProd [] .empty
      (lkMkAppSpine (.const (lkStrName2 "Prod" "mk") [.zero, .zero])
        [.const (lkStrName1 "Nat") [], .const (lkStrName1 "Bool") [],
         .lit (.natVal 0), .const (lkStrName2 "Bool" "true") []])
      pairV :=
    .app (.app (.app (.app (.const rfl) (.const rfl)) (.const rfl)) .lit) (.const rfl)
  have hLkProdFind : lkEnvProd.find? (lkStrName1 "Prod") = some (.inductInfo
      { toConstantVal := ⟨lkStrName1 "Prod", [lkStrName1 "u", lkStrName1 "v"], .sort .zero⟩
      , numParams := 2, numIndices := 0, all := [lkStrName1 "Prod"]
      , ctors := [lkStrName2 "Prod" "mk"], numNested := 0
      , isRec := false, isUnsafe := false, isReflexive := false }) := by
    simp [lkEnvProd, LkEnv.find?]
  have hLkProdMkFind : lkEnvProd.find? (lkStrName2 "Prod" "mk") = some (.ctorInfo
      { toConstantVal := ⟨lkStrName2 "Prod" "mk", [lkStrName1 "u", lkStrName1 "v"], .sort .zero⟩
      , induct := lkStrName1 "Prod", cidx := 0, numParams := 2, numFields := 2
      , isUnsafe := false }) := by
    have hne : (lkStrName1 "Prod" == lkStrName2 "Prod" "mk") = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      exact VName.mkStr1_ne_mkStr2 "Prod" "Prod" "mk" (congrArg lkNameToVName heq)
    simp [lkEnvProd, LkEnv.find?, hne]
  have hPeel : TrProjPeelParams envPrelude 0 []
      ((vProdDecl.ctorTypeExpr prodIt prodMkCtor).instL [.zero, .zero])
      [.const vNameNat [], .const vNameBool []]
      (.forallE (.const vNameNat []) (.forallE (.const vNameBool []) pairTy)) := by
    rw [hCtorInstEq]
    have hCtorTySort : envPrelude.HasType 0 []
        (.forallE (.sort (.succ .zero))
          (.forallE (.sort (.succ .zero))
            (.forallE (.bvar 1)
              (.forallE (.bvar 1)
                (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 3, .bvar 2])))))
        (.sort (.imax (.succ (.succ .zero))
          (.imax (.succ (.succ .zero))
            (.imax (.succ .zero) (.imax (.succ .zero) (.succ (.max .zero .zero))))))) := by
      have hProdInst := VEnv.HasType.const (env := envPrelude) (U := 0) (Γ := [])
        (ls := [.zero, .zero]) hProdC rfl (fun l hl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> trivial)
      rw [hIndInstEq] at hProdInst
      have hP0 := VEnv.IsDefEq.weaken (B := .sort (.succ .zero)) nv_prelude_wf.closed hProdInst
      have hP1 := VEnv.IsDefEq.weaken (B := .sort (.succ .zero)) nv_prelude_wf.closed hP0
      have hP2 := VEnv.IsDefEq.weaken (B := .bvar 1) nv_prelude_wf.closed hP1
      have hP3 := VEnv.IsDefEq.weaken (B := .bvar 1) nv_prelude_wf.closed hP2
      have hApp1 := VEnv.IsDefEq.appDF hP3 (VEnv.HasType.bvar (.succ (.succ (.succ .zero))))
      have hApp2 := VEnv.IsDefEq.appDF hApp1 (VEnv.HasType.bvar (.succ (.succ .zero)))
      have hRet : envPrelude.HasType 0 [.bvar 1, .bvar 1, .sort (.succ .zero), .sort (.succ .zero)]
          (VExpr.apps (.const vNameProd [.zero, .zero]) [.bvar 3, .bvar 2])
          (.sort (.succ (.max .zero .zero))) := hApp2
      have hF1 := VEnv.HasType.forallE (VEnv.HasType.bvar (.succ .zero)) hRet
      have hF2 := VEnv.HasType.forallE (VEnv.HasType.bvar (.succ .zero)) hF1
      have hF3 := VEnv.HasType.forallE (VEnv.HasType.sort (l := .succ .zero) trivial) hF2
      exact VEnv.HasType.forallE (VEnv.HasType.sort (l := .succ .zero) trivial) hF3
    have hAfter1 : envPrelude.HasType 0 []
        (.forallE (.sort (.succ .zero))
          (.forallE (.const vNameNat [])
            (.forallE (.bvar 1)
              (VExpr.apps (.const vNameProd [.zero, .zero]) [.const vNameNat [], .bvar 2]))))
        (.sort (.imax (.succ (.succ .zero))
          (.imax (.succ .zero) (.imax (.succ .zero) (.succ (.max .zero .zero)))))) := by
      have hProdInst := VEnv.HasType.const (env := envPrelude) (U := 0) (Γ := [])
        (ls := [.zero, .zero]) hProdC rfl (fun l hl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> trivial)
      rw [hIndInstEq] at hProdInst
      have hN1 := VEnv.IsDefEq.weaken (B := .sort (.succ .zero)) nv_prelude_wf.closed hNatTy
      have hN2 := VEnv.IsDefEq.weaken (B := .const vNameNat []) nv_prelude_wf.closed hN1
      have hN3 := VEnv.IsDefEq.weaken (B := .bvar 1) nv_prelude_wf.closed hN2
      have hP1 := VEnv.IsDefEq.weaken (B := .sort (.succ .zero)) nv_prelude_wf.closed hProdInst
      have hP2 := VEnv.IsDefEq.weaken (B := .const vNameNat []) nv_prelude_wf.closed hP1
      have hP3 := VEnv.IsDefEq.weaken (B := .bvar 1) nv_prelude_wf.closed hP2
      have hApp1 := VEnv.IsDefEq.appDF hP3 hN3
      have hApp2 := VEnv.IsDefEq.appDF hApp1 (VEnv.HasType.bvar (.succ (.succ .zero)))
      have hRet : envPrelude.HasType 0 [.bvar 1, .const vNameNat [], .sort (.succ .zero)]
          (VExpr.apps (.const vNameProd [.zero, .zero]) [.const vNameNat [], .bvar 2])
          (.sort (.succ (.max .zero .zero))) := hApp2
      exact VEnv.HasType.forallE (VEnv.HasType.sort (l := .succ .zero) trivial)
        (VEnv.HasType.forallE hN1
          (VEnv.HasType.forallE (VEnv.HasType.bvar (.succ .zero)) hRet))
    refine .cons hCtorTySort hNatTy ?_
    refine .cons hAfter1 hBoolTy ?_
    exact TrProjPeelParams.nil
  have hFieldsTy : envPrelude.HasType 0 []
      (.forallE (.const vNameNat []) (.forallE (.const vNameBool []) pairTy))
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ (.max .zero .zero))))) := by
    have hB1 := VEnv.IsDefEq.weaken (B := .const vNameNat []) nv_prelude_wf.closed hBoolTy
    have hP1 := VEnv.IsDefEq.weaken (B := .const vNameNat []) nv_prelude_wf.closed hPairTySort
    have hP2 := VEnv.IsDefEq.weaken (B := .const vNameBool []) nv_prelude_wf.closed hP1
    exact VEnv.HasType.forallE hNatTy (VEnv.HasType.forallE hB1 hP2)
  have hTrProj : TrProj envPrelude lkEnvProd 0 [] (lkStrName1 "Prod") 0 pairV pairTy
      projE (.const vNameNat []) := by
    refine ⟨_, lkStrName2 "Prod" "mk", _, ⟨2, vProdDecl.ctorTypeExpr prodIt prodMkCtor⟩,
      [.zero, .zero], [.const vNameNat [], .const vNameBool []], [], .succ (.max .zero .zero),
      .forallE (.const vNameNat []) (.forallE (.const vNameBool []) pairTy),
      hLkProdFind, rfl, hLkProdMkFind, rfl, rfl, Nat.zero_lt_two, hProdMkC, rfl,
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> trivial),
      rfl, rfl, hPairTySort, hPeel, ?_⟩
    refine .done hFieldsTy hNatTy (fun hzero => by have := hzero (fun _ => 0); cases this) ?_
    have hMotiveApp : envPrelude.IsDefEq 0 [] (VExpr.apps motiveE ([] ++ [pairV]))
        (.const vNameNat []) (.sort (.succ .zero)) :=
      VEnv.IsDefEq.beta hPairTySort
        (VEnv.IsDefEq.weaken (B := pairTy) nv_prelude_wf.closed hNatTy) hPairTy
    exact ⟨⟨3, vProdDecl.recTypeExpr 0 prodIt⟩, [.succ .zero, .zero, .zero], motiveE, minorE,
      [pairTy], .const vNameNat [], [.const vNameNat [], .const vNameBool []], [],
      hProdRecC, Or.inl rfl, rfl,
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> trivial),
      rfl, rfl, hMotiveApp, Nat.zero_lt_two, rfl, (fun _ => rfl), rfl, hProjEq, hProjTy⟩
  refine ⟨projE, .proj hTrPair hPairTy hTrProj, hProjTy⟩

/-- Negative witness: `.mvar` is rejected by `TrExprS`. -/
theorem nv_trExpr_mvar_rejected (id : LkName) (e' : VExpr) :
    ¬ TrExprS envPrelude lkEnvProd [] .empty (.mvar id) e' :=
  TrExprS.no_mvar

/-- Positive `std3` axiom witness: `envPrelude` validly extends with `Quot.sound` at its exact
canonical `vQuotSoundType` under `VEnv.WFStd3`! -/
@[expose] def envPreludeQuotSound : VEnv :=
  envPrelude.addConstRaw vNameQuotSound ⟨1, vQuotSoundType⟩

theorem nv_quot_sound_wfStd3 : VEnv.WFStd3 envPreludeQuotSound := by
  have hQuotLe : envQuot.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf) envNat_le_envPrelude
  have hEqLe : envEq.LE envPrelude :=
    VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) hQuotLe
  have hfresh : envPrelude.constants vNameQuotSound = none := by
    have hne1 : vNameQuotSound ≠ vNameIdRfl := VName.mkStr2_ne_mkStr1 "Quot" "sound" "id_rfl"
    have hne2 : vNameQuotSound ≠ vNameId := VName.mkStr2_ne_mkStr1 "Quot" "sound" "id"
    have hqNone : envQuot.constants vNameQuotSound = none := by
      have h1 : vNameQuotSound ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
      have h2 : vNameQuotSound ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
      have h3 : vNameQuotSound ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
      have h4 : vNameQuotSound ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "sound" "Quot"
      have hEqNone : envEq.constants vNameQuotSound = none :=
        addInduct_const_none_of_root rfl rfl vEqDecl_roots (by decide)
      simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4, hEqNone]
    have htrue : envTrue.constants vNameQuotSound = none :=
      addInduct_const_none_of_root
        (addInduct_const_none_of_root
          (addInduct_const_none_of_root
            (addInduct_const_none_of_root
              (addInduct_const_none_of_root
                (addInduct_const_none_of_root hqNone rfl vNatDecl_roots (by decide))
                rfl vBoolDecl_roots (by decide))
              rfl vProdDecl_roots (by decide))
            rfl vPUnitDecl_roots (by decide))
          rfl vFalseDecl_roots (by decide))
        rfl vTrueDecl_roots (by decide)
    simp [envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2, htrue]
  -- Typecheck `vQuotSoundType : Prop` in `envPrelude` at `U = 1`!
  have hEqC : envPrelude.constants vNameEq = some ⟨1, vEqType⟩ :=
    hEqLe.1 _ _ nv_quot_precond.1
  have hQuotC : envPrelude.constants vNameQuot = some ⟨1, vQuotType⟩ :=
    hQuotLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).1
  have hQuotMkC : envPrelude.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ :=
    hQuotLe.1 _ _ (VEnv.quotInitialized_addQuot envEq).2.1
  let Γ1 : List VExpr := [.sort (.param 0)]
  let Γ2 : List VExpr := [vQuotRelTy, .sort (.param 0)]
  let Γ3 : List VExpr := [.bvar 1, vQuotRelTy, .sort (.param 0)]
  let Γ4 : List VExpr := [.bvar 2, .bvar 1, vQuotRelTy, .sort (.param 0)]
  let Γ5 : List VExpr :=
    [VExpr.apps (.bvar 2) [.bvar 1, .bvar 0], .bvar 2, .bvar 1, vQuotRelTy, .sort (.param 0)]
  have hRelTy : envPrelude.HasType 1 Γ1 vQuotRelTy
      (.sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) :=
    .forallEDF (VEnv.HasType.bvar .zero)
      (.forallEDF (VEnv.HasType.bvar (.succ .zero)) (VEnv.HasType.sort (l := .zero) trivial))
  have hRabTy : envPrelude.HasType 1 Γ4 (VExpr.apps (.bvar 2) [.bvar 1, .bvar 0])
      (.sort .zero) := by
    have hr : envPrelude.HasType 1 Γ4 (.bvar 2)
        (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) :=
      VEnv.HasType.bvar (.succ (.succ .zero))
    have h1 := VEnv.IsDefEq.appDF hr (VEnv.HasType.bvar (.succ .zero))
    exact VEnv.IsDefEq.appDF h1 (VEnv.HasType.bvar .zero)
  have hEq5 : envPrelude.HasType 1 Γ5 (.const vNameEq [.max (.succ .zero) (.param 0)])
      (vEqType.instL [.max (.succ .zero) (.param 0)]) :=
    VEnv.HasType.const (env := envPrelude) (U := 1) (Γ := Γ5)
      (ls := [.max (.succ .zero) (.param 0)]) hEqC rfl (fun l hl => by
        simp only [List.mem_singleton] at hl; subst hl
        exact ⟨trivial, Nat.zero_lt_one⟩)
  have hQuot5 : envPrelude.HasType 1 Γ5 (.const vNameQuot [.param 0]) vQuotType := by
    have h := VEnv.HasType.const (env := envPrelude) (U := 1) (Γ := Γ5)
      (ls := VLevel.params 1) hQuotC rfl (VLevel.params_wf 1)
    rwa [VExpr.instL_id vQuotType_wf.1] at h
  have hQuotMk5 : envPrelude.HasType 1 Γ5 (.const vNameQuotMk [.param 0]) vQuotMkType := by
    have h := VEnv.HasType.const (env := envPrelude) (U := 1) (Γ := Γ5)
      (ls := VLevel.params 1) hQuotMkC rfl (VLevel.params_wf 1)
    rwa [VExpr.instL_id vQuotMkType_wf.1] at h
  have hAlpha5 : envPrelude.HasType 1 Γ5 (.bvar 4) (.sort (.param 0)) :=
    VEnv.HasType.bvar (.succ (.succ (.succ (.succ .zero))))
  have hR5 : envPrelude.HasType 1 Γ5 (.bvar 3)
      (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) :=
    VEnv.HasType.bvar (.succ (.succ (.succ .zero)))
  have hA5 : envPrelude.HasType 1 Γ5 (.bvar 2) (.bvar 4) :=
    VEnv.HasType.bvar (.succ (.succ .zero))
  have hB5 : envPrelude.HasType 1 Γ5 (.bvar 1) (.bvar 4) :=
    VEnv.HasType.bvar (.succ .zero)
  have hQuotTy5 : envPrelude.HasType 1 Γ5
      (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3])
      (.sort (.max (.succ .zero) (.param 0))) :=
    VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hQuot5 hAlpha5) hR5
  have hMkA5 : envPrelude.HasType 1 Γ5
      (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 2])
      (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]) :=
    VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hQuotMk5 hAlpha5) hR5) hA5
  have hMkB5 : envPrelude.HasType 1 Γ5
      (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 1])
      (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]) :=
    VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hQuotMk5 hAlpha5) hR5) hB5
  have hBody5 : envPrelude.HasType 1 Γ5
      (VExpr.apps (.const vNameEq [.max (.succ .zero) (.param 0)])
        [VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3],
         VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 2],
         VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 1]])
      (.sort .zero) :=
    VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF hEq5 hQuotTy5) hMkA5) hMkB5
  have hSoundTy : envPrelude.HasType 1 [] vQuotSoundType
      (.sort (.imax (.succ (.param 0))
        (.imax (.imax (.param 0) (.imax (.param 0) (.succ .zero)))
          (.imax (.param 0) (.imax (.param 0) (.imax .zero .zero)))))) :=
    .forallEDF (VEnv.HasType.sort Nat.zero_lt_one)
      (.forallEDF hRelTy
        (.forallEDF (VEnv.HasType.bvar (.succ .zero))
          (.forallEDF (VEnv.HasType.bvar (.succ (.succ .zero)))
            (.forallEDF hRabTy hBody5))))
  have hSafe : (VDecl.ax vNameQuotSound 1 vQuotSoundType).IsStd3Safe :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  exact .decl nv_id_rfl_wfStd3 hSafe (.ax hfresh hSoundTy vQuotSoundType_wf)

/-! ## 7. `#assert_std3` Axiom Hygiene Guards (`<= std3`, `0` Extra Axioms) -/

-- Layer 1A core theory & metatheory guards
#assert_std3 VLevel.inst_id
#assert_std3 VLevel.inst_comp
#assert_std3 VLevel.imax_zero
#assert_std3 VLevel.imax_succ
#assert_std3 VExpr.liftN_zero
#assert_std3 VExpr.inst_liftN
#assert_std3 VExpr.inst_inst
#assert_std3 VEnv.le_addQuot
#assert_std3 VEnv.closed_addQuot
#assert_std3 VInductDecl.le_addInduct
#assert_std3 VInductDecl.closed_addInduct
#assert_std3 vPropextType_wf
#assert_std3 vQuotSoundType_wf
#assert_std3 vClassicalChoiceType_wf
#assert_std3 VEnv.AddDecl.le
#assert_std3 VEnv.AddDecl.closed
#assert_std3 VEnv.WF.closed
#assert_std3 VEnv.WFStd3.toWF
#assert_std3 VEnv.IsDefEq.refl_l
#assert_std3 VEnv.IsDefEq.refl_r
#assert_std3 VEnv.IsDefEq.mono_env
#assert_std3 VEnv.IsDefEq.instL
#assert_std3 VEnv.IsDefEq.liftN
#assert_std3 VEnv.IsDefEq.ctxConv
#assert_std3 VEnv.IsDefEq.subst
#assert_std3 VEnv.IsUnitLike.isDefEq

-- Layer 1B translation & bridge guards
#assert_std3 vNameToLkName_lkNameToVName
#assert_std3 lkNameToVName_vNameToLkName
#assert_std3 lkLevelToVLevel_wf
#assert_std3 lkLevelToVLevel_eval
#assert_std3 vLCtxLookupBVar_hasType
#assert_std3 vLCtxLookupFVar_hasType
#assert_std3 TrExprS.isGround_of_empty
#assert_std3 trEnvStd3_empty
#assert_std3 AddLkDecl.preserves_wf_safe
#assert_std3 trExpr_empty_closed_std3_bridge

-- Non-vacuity witness guards
#assert_std3 nv_empty_wf
#assert_std3 nv_empty_wfStd3
#assert_std3 vEqDecl_wf
#assert_std3 nv_eq_wfStd3
#assert_std3 nv_eq_wf
#assert_std3 nv_eq_k_red
#assert_std3 nv_quot_precond
#assert_std3 nv_quot_wfStd3
#assert_std3 nv_quot_wf
#assert_std3 nv_quot_lift_red
#assert_std3 vNatDecl_wf
#assert_std3 nv_nat_wfStd3
#assert_std3 nv_nat_wf
#assert_std3 nv_nat_iota_red
#assert_std3 vBoolDecl_wf
#assert_std3 nv_bool_wfStd3
#assert_std3 nv_bool_wf
#assert_std3 vProdDecl_wf
#assert_std3 nv_prod_wfStd3
#assert_std3 nv_prod_wf
#assert_std3 nv_prod_proj_red
#assert_std3 nv_prod_struct_eta
#assert_std3 vPUnitDecl_wf
#assert_std3 nv_punit_wfStd3
#assert_std3 nv_punit_wf
#assert_std3 nv_punit_unit_eq
#assert_std3 vFalseDecl_wf
#assert_std3 nv_false_wfStd3
#assert_std3 nv_false_wf
#assert_std3 vTrueDecl_wf
#assert_std3 nv_true_wfStd3
#assert_std3 nv_true_wf
#assert_std3 nv_id_addDecl
#assert_std3 nv_id_wfStd3
#assert_std3 nv_id_wf
#assert_std3 nv_id_unfold
#assert_std3 nv_id_rfl_addDecl
#assert_std3 nv_id_rfl_wfStd3
#assert_std3 nv_prelude_wf
#assert_std3 nv_trExpr_id
#assert_std3 nv_trExpr_let_mdata_lit
#assert_std3 nv_trExpr_prod_proj
#assert_std3 nv_trExpr_mvar_rejected
#assert_std3 nv_quot_sound_wfStd3

end

end LeanQbe.T.Examples.LeanKernel.Spec.Cert
