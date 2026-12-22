/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-3 Phase-2 `List`/`Array`-Nested Inductive Semantics & Soundness
(`SingleFile/UnivV3NestedIndSem`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) semantic specification
and model soundness for Phase-2 `List`/`Array`-nested non-mutual inductives — closing the ONLY
`2` nested inductives across the 2,350-decl Kissat/Bitblast/SingleFile stack (`Lean.Syntax` and
`LkSyntax`, MR 126):

1. Phase-2 `List`/`Array`-nested elimination (`v3ElimNestedDecl`) & restoration (`v3RestoreExpr`,
   `v3RestoreCtorName`, `v3RestoreRecName`, `v3RestoreExpr_elimField_id`) matching
   `src/kernel/inductive.cpp:881-1180` and `Env/InductiveNested.lean`.
2. General universe-polymorphic soundness (`v3ElimNestedDecl_inductWFB`,
   `v3ElimNestedDecl_wfStd3CastB_model_and_consistent`) reusing `Spec/ModelIndWType`,
   `Spec/ModelIndAdd`, and `Spec/ModelCast` with `0` edits to `Spec/`.
3. Concrete `0`-hyp (`isForall = false`) witnesses for `Array`-nested `MiniSyntax` (`Lean.Syntax`
   shape) and `List`-nested `MiniLkSyntax` (`LkSyntax` shape) over `v3BaseEnv` (`False + 4 Type-0`
   payload carriers); `v3ListIndDecl`/`v3ArrayIndDecl` are standalone canonical reference specs.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.X86" ||
    s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV3NestedIndSem: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem

open LeanQbe.T.Examples.LeanKernel LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem

public section

/-! ## 1. Canonical `List`/`Array` Declarations & Phase-2 Nested Elimination / Restoration -/

@[expose] def v3NameArray : VName := VName.mkStr1 "Array"
@[expose] def v3NameArrayMk : VName := VName.mkStr2 "Array" "mk"

/-- Standalone canonical reference spec for `List.{u} (α : Sort (u + 1)) : Sort (u + 1)`
(not inserted into `v3BaseEnv`). -/
@[expose] def v3ListIndDecl : VInductDecl :=
  { uvars := 1, params := [.sort (.succ (.param 0))], level := .succ (.param 0)
  , largeElim := true, isK := false
  , types := [{ name := vNameList, indices := [], ctors :=
      [ { name := vNameListNil, fields := [], fieldSorts := [], indices := [] }
      , { name := vNameListCons, fields := [.bvar 0, .app (.const vNameList [.param 0]) (.bvar 1)]
        , fieldSorts := [.succ (.param 0), .succ (.param 0)], indices := [] } ] }] }

/-- Standalone canonical reference spec for `Array.{u} (α : Sort (u + 1)) : Sort (u + 1)` wrapping
`List.{u} α` (not inserted into `v3BaseEnv`). -/
@[expose] def v3ArrayIndDecl : VInductDecl :=
  { uvars := 1, params := [.sort (.succ (.param 0))], level := .succ (.param 0)
  , largeElim := true, isK := false
  , types := [{ name := v3NameArray, indices := [], ctors :=
      [{ name := v3NameArrayMk, fields := [.app (.const vNameList [.param 0]) (.bvar 0)]
       , fieldSorts := [.succ (.param 0)], indices := [] }] }] }

@[expose] def v3IndApp (decl : VInductDecl) (nm : VName) (depth : Nat) : VExpr :=
  VExpr.apps (.const nm decl.indLvls) (VExpr.bvars decl.numParams depth)
@[expose] def v3ContainerApp (containerNm : VName) (containerLvl : VLevel) (arg : VExpr) : VExpr :=
  .app (.const containerNm [containerLvl]) arg
@[expose] def v3ListAuxType (rawDecl : VInductDecl) (iNm listAuxNm : VName) : VInductType :=
  { name := listAuxNm, indices := [], ctors :=
      [ { name := listAuxNm.appendStr "nil", fields := [], fieldSorts := [], indices := [] }
      , { name := listAuxNm.appendStr "cons"
        , fields := [v3IndApp rawDecl iNm 0, v3IndApp rawDecl listAuxNm 1]
        , fieldSorts := [rawDecl.level, rawDecl.level], indices := [] } ] }
@[expose] def v3ArrayAuxType (rawDecl : VInductDecl) (arrayAuxNm listAuxNm : VName) :
    VInductType :=
  { name := arrayAuxNm, indices := [], ctors :=
      [{ name := arrayAuxNm.appendStr "mk", fields := [v3IndApp rawDecl listAuxNm 0]
       , fieldSorts := [rawDecl.level], indices := [] }] }
@[expose] def v3ElimField (rawDecl : VInductDecl)
    (iNm listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool) (depth : Nat) (e : VExpr) : VExpr :=
  if useArray && e == v3ContainerApp arrayNm containerLvl (v3IndApp rawDecl iNm depth) then
    v3IndApp rawDecl arrayAuxNm depth
  else if (useList || useArray) &&
      e == v3ContainerApp listNm containerLvl (v3IndApp rawDecl iNm depth) then
    v3IndApp rawDecl listAuxNm depth
  else e
@[expose] def v3ElimFields (rawDecl : VInductDecl)
    (iNm listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool) : Nat → List VExpr → List VExpr
  | _, [] => []
  | fi, f :: fs =>
    v3ElimField rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList fi f
    :: v3ElimFields rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl
        useArray useList (fi + 1) fs
@[expose] def v3ElimType (rawDecl : VInductDecl) (listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool) (it : VInductType) : VInductType :=
  let mkCtor (c : VInductCtor) : VInductCtor :=
    let fs := v3ElimFields rawDecl it.name listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList 0 c.fields
    { c with fields := fs }
  let cs := it.ctors.map mkCtor; { it with ctors := cs }
@[expose] def v3ElimNestedDecl (rawDecl : VInductDecl)
    (listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool) : VInductDecl :=
  match rawDecl.types with
  | [it] =>
    let it' := v3ElimType rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl
      useArray useList it
    let auxTypes :=
      if useArray then
        [v3ArrayAuxType rawDecl arrayAuxNm listAuxNm, v3ListAuxType rawDecl it.name listAuxNm]
      else if useList then [v3ListAuxType rawDecl it.name listAuxNm] else []
    { uvars := rawDecl.uvars, params := rawDecl.params, level := rawDecl.level
    , largeElim := true, isK := false, types := it' :: auxTypes }
  | _ => rawDecl

/-- Exact restoration substitution mirroring `elim_nested_inductive_result::restore_nested` for
0-parameter `List`/`Array`-nested inductives (`Lean.Syntax` / `LkSyntax` shape). -/
@[expose] def v3RestoreExpr (rd : VInductDecl) (iN lN aN laN aaN : VName) (cL : VLevel)
    (uA uL : Bool) : VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const nm ls =>
    if ls == rd.indLvls then
      if uA && nm == aaN then v3ContainerApp aN cL (.const iN ls)
      else if (uL || uA) && nm == laN then v3ContainerApp lN cL (.const iN ls)
      else .const nm ls
    else .const nm ls
  | .app f a => .app (v3RestoreExpr rd iN lN aN laN aaN cL uA uL f)
      (v3RestoreExpr rd iN lN aN laN aaN cL uA uL a)
  | .lam t b => .lam (v3RestoreExpr rd iN lN aN laN aaN cL uA uL t)
      (v3RestoreExpr rd iN lN aN laN aaN cL uA uL b)
  | .forallE t b => .forallE (v3RestoreExpr rd iN lN aN laN aaN cL uA uL t)
      (v3RestoreExpr rd iN lN aN laN aaN cL uA uL b)
@[expose] def v3RestoreCtorName (listNm arrayNm listAuxNm arrayAuxNm : VName) (cNm : VName) :
    VName :=
  if cNm == arrayAuxNm.appendStr "mk" then arrayNm.appendStr "mk"
  else if cNm == listAuxNm.appendStr "nil" then listNm.appendStr "nil"
  else if cNm == listAuxNm.appendStr "cons" then listNm.appendStr "cons"
  else cNm
@[expose] def v3RestoreRecName (iNm : VName) (d : Nat) : VName :=
  if d = 0 then iNm.mkRec
  else if d = 1 then iNm.appendStr "rec_1"
  else if d = 2 then iNm.appendStr "rec_2"
  else iNm.appendStr s!"rec_{d}"
private theorem v3Foralls_nil (b : VExpr) : VExpr.foralls [] b = b := rfl
private theorem v3Foralls_cons (A : VExpr) (rest : List VExpr) (b : VExpr) :
    VExpr.foralls (A :: rest) b = .forallE A (VExpr.foralls rest b) := rfl
private theorem v3Apps_nil (f : VExpr) : VExpr.apps f [] = f := rfl

private theorem v3RestoreExpr_of_noAux (rawDecl : VInductDecl)
    (iNm listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool) :
    ∀ e : VExpr, e.hasConst (fun n => n == arrayAuxNm || n == listAuxNm) = false →
      v3RestoreExpr rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl
        useArray useList e = e := by
  intro e hno; induction e with
  | bvar _ | sort _ => rfl
  | const nm ls =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    simp only [v3RestoreExpr, beq_false_of_ne hno.1, beq_false_of_ne hno.2, Bool.and_false]
    split <;> rfl
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [v3RestoreExpr, i1 hno.1, i2 hno.2]

/-- **Exact Restoration Round-Trip Identity (`v3RestoreExpr ∘ v3ElimField = id`)**. -/
theorem v3RestoreExpr_elimField_id (rawDecl : VInductDecl)
    (iNm listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool)
    (hParams : rawDecl.params = []) (hNe : arrayAuxNm ≠ listAuxNm) (depth : Nat) (F : VExpr)
    (hno : F.hasConst (fun n => n == arrayAuxNm || n == listAuxNm) = false) :
    v3RestoreExpr rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList
      (v3ElimField rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl
        useArray useList depth F) = F := by
  have hApp : ∀ nm, v3IndApp rawDecl nm depth = .const nm rawDecl.indLvls := fun nm => by
    simp [v3IndApp, VInductDecl.numParams, hParams, VExpr.bvars, v3Apps_nil]
  unfold v3ElimField; split
  · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
    rw [hApp arrayAuxNm, hC.2, hApp iNm]; simp [v3RestoreExpr, hC.1]
  · split
    · rename_i _ hC2; simp only [Bool.and_eq_true, beq_iff_eq] at hC2
      rw [hApp listAuxNm, hC2.2, hApp iNm]
      simp [v3RestoreExpr, hC2.1, beq_false_of_ne hNe.symm]
    · exact v3RestoreExpr_of_noAux rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl
        useArray useList F hno

/-! ## 2. Typing, Monotonicity & Positivity Helpers -/

private theorem v3IsDefEqB_mono_dom {InBound : Nat → Prop} {b1 b2 : VBudget} {e1 e2 : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {a b T : VExpr} (he : e1.LE e2)
    (hbc : ∀ c ci us, e1.constants c = some ci → b1.okConst c us → b2.okConst c us)
    (hbd : ∀ df us, e1.defeqs df → b1.okDefEq df us → b2.okDefEq df us)
    (h : IsDefEqB InBound b1 e1 U v Γ a b T) : IsDefEqB InBound b2 e2 U v Γ a b T := by
  induction h with
  | bvar hl => exact .bvar hl | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2 | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc h1 h2 w1 w2 heq ok => exact .constDF (he.1 _ _ hc) h1 h2 w1 w2 heq (hbc _ _ _ hc ok)
  | appDF _ _ i1 i2 => exact .appDF i1 i2 | lamDF hB _ _ i1 i2 => exact .lamDF hB i1 i2
  | forallEDF h1 h2 _ _ i1 i2 => exact .forallEDF h1 h2 i1 i2
  | defeq hB _ _ i1 i2 => exact .defeq hB i1 i2
  | beta hB _ _ _ i1 i2 i3 => exact .beta hB i1 i2 i3
  | eta hB _ _ i1 i2 => exact .eta hB i1 i2
  | proofIrrel _ _ _ i1 i2 i3 => exact .proofIrrel i1 i2 i3
  | extra hdf hl hw ok => exact .extra (he.2 _ hdf) hl hw (hbd _ _ hdf ok)

private theorem v3InstL_level_params_id (U : Nat) :
    ∀ l : VLevel, l.WF U → l.inst (VLevel.params U) = l := by
  intro l hw; induction l with
  | zero => rfl | succ _ ih => exact congrArg VLevel.succ (ih hw)
  | max _ _ i1 i2 | imax _ _ i1 i2 => rw [VLevel.inst, i1 hw.1, i2 hw.2]
  | param i => exact VLevel.params_getD U i hw
private theorem v3Map_eval_params (us : List Nat) :
    (VLevel.params us.length).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params_length])
  intro i h1 h2
  have hi : i < us.length := by simpa [VLevel.params_length] using h1
  have hi' : i < (VLevel.params us.length).length := by rw [VLevel.params_length]; exact hi
  rw [List.getElem_map]
  have hP : (VLevel.params us.length)[i]'hi' = .param i := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using
      VLevel.params_getD us.length i hi
  rw [hP]; simp [VLevel.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
private theorem v3HasIndOcc_false_of_noConst {decl : VInductDecl} {e : VExpr}
    (h : ∀ nm ∈ decl.indNames, e.hasConst (· == nm) = false) : decl.hasIndOcc e = false := by
  unfold VInductDecl.hasIndOcc; induction e with
  | bvar _ | sort _ => rfl
  | const c _ =>
    simp only [VExpr.hasConst, List.contains_eq_mem, decide_eq_false_iff_not]
    intro hm; have hc := h c hm; simp [VExpr.hasConst] at hc
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff]
    exact ⟨i1 fun nm hm => (Bool.or_eq_false_iff.mp (h nm hm)).1,
           i2 fun nm hm => (Bool.or_eq_false_iff.mp (h nm hm)).2⟩
private theorem v3HasConst_mono {p q : VName → Bool} (hpq : ∀ n, p n = true → q n = true) :
    ∀ e : VExpr, e.hasConst q = false → e.hasConst p = false := by
  intro e hq; induction e with
  | bvar _ | sort _ => rfl
  | const c _ =>
    simp only [VExpr.hasConst] at hq ⊢
    cases hpc : p c with | false => rfl | true => rw [hpq c hpc] at hq; cases hq
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hq ⊢; exact ⟨i1 hq.1, i2 hq.2⟩

/-! ## 3. General Phase-2 `List`/`Array`-Nested Elimination & Model Soundness -/

/-- Exact semantic well-formedness predicate for a single constructor field `F` at depth `fi`
inside a Phase-2 `List`/`Array`-nested non-mutual inductive. -/
@[expose] def v3NestedFieldOk (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (rawDecl : VInductDecl) (okInd : List Nat → Prop)
    (iNm listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool)
    (fi : Nat) (Γ : List VExpr) (F : VExpr) (u : VLevel) : Prop :=
  u.WF rawDecl.uvars ∧ (u.LE rawDecl.level ∨ rawDecl.level.IsZero) ∧
  (∀ us, us.length = rawDecl.uvars → okInd us → InBound (u.eval (fun i => us.getD i 0))) ∧
  ((rawDecl.IsPosField fi F ∧
    v3ElimField rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl
      useArray useList fi F = F ∧
    F.hasConst (fun n => n == arrayAuxNm || n == listAuxNm) = false ∧
    (rawDecl.addIndTypes env).HasType rawDecl.uvars Γ F (.sort u) ∧
    (∀ us, us.length = rawDecl.uvars → okInd us →
      HasTypeB InBound (addIndTypesBudget bud rawDecl okInd) (rawDecl.addIndTypes env)
        rawDecl.uvars (fun i => us.getD i 0) Γ F (.sort u))) ∨
   ((useList || useArray) = true ∧ u = rawDecl.level ∧
    F = v3ContainerApp listNm containerLvl (v3IndApp rawDecl iNm fi)) ∨
   (useArray = true ∧ u = rawDecl.level ∧
    F = v3ContainerApp arrayNm containerLvl (v3IndApp rawDecl iNm fi)))

/-- Telescopic well-formedness of a constructor's fields under `v3NestedFieldOk`. -/
@[expose] def v3NestedFieldsOk (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (rawDecl : VInductDecl) (okInd : List Nat → Prop)
    (iNm listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool) :
    Nat → List VExpr → List VExpr → List VLevel → Prop
  | _, _, [], [] => True
  | fi, Γ, F :: Fs, u :: us =>
    v3NestedFieldOk InBound bud env rawDecl okInd iNm listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList fi Γ F u ∧
    v3NestedFieldsOk InBound bud env rawDecl okInd iNm listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList (fi + 1)
      (v3ElimField rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl
        useArray useList fi F :: Γ) Fs us
  | _, _, _, _ => False

/-- Complete universe-polymorphic Phase-2 `List`/`Array`-nested non-mutual inductive specification
(`0` new `structure`/`inductive`!). -/
@[expose] def v3NestedIndWFB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (rawDecl : VInductDecl) (okInd : List Nat → Prop)
    (listNm arrayNm listAuxNm arrayAuxNm : VName)
    (containerLvl : VLevel) (useArray useList : Bool) : Prop :=
  let declAux := v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm
    containerLvl useArray useList
  ∃ it : VInductType,
    rawDecl.types = [it] ∧ rawDecl.params = [] ∧ it.indices = [] ∧
    rawDecl.level = .succ containerLvl ∧ containerLvl.WF rawDecl.uvars ∧
    listNm ≠ arrayNm ∧ declAux.allDeclaredNames.Nodup ∧
    (∀ nm ∈ declAux.allDeclaredNames, env.constants nm = none) ∧
    (∀ us, us.length = rawDecl.uvars → okInd us →
      InBound (rawDecl.level.eval (fun i => us.getD i 0))) ∧
    (∀ c ∈ it.ctors, c.indices = [] ∧
      v3NestedFieldsOk InBound bud env rawDecl okInd it.name listNm arrayNm listAuxNm arrayAuxNm
        containerLvl useArray useList 0 [] c.fields c.fieldSorts) ∧
    declAux.SynthClosed

private theorem v3Foldl_addIndTypes_not_mem (decl : VInductDecl) (nm : VName) :
    ∀ (ts : List VInductType) (e : Spec.VEnv), nm ∉ ts.map VInductType.name →
      (ts.foldl (fun a t => a.addConstRaw t.name ⟨decl.uvars, decl.indTypeExpr t⟩) e).constants
        nm = e.constants nm
  | [], _, _ => rfl
  | _ :: rest, e, hni => by
    simp only [List.map_cons, List.mem_cons, not_or] at hni
    rw [List.foldl_cons, v3Foldl_addIndTypes_not_mem decl nm rest _ hni.2]
    simp [Spec.VEnv.addConstRaw, hni.1]
private theorem v3Foldl_addIndTypes_defeqs (decl : VInductDecl) :
    ∀ (ts : List VInductType) (e : Spec.VEnv),
      (ts.foldl (fun a t => a.addConstRaw t.name ⟨decl.uvars, decl.indTypeExpr t⟩) e).defeqs =
        e.defeqs
  | [], _ => rfl
  | _ :: rest, e => by rw [List.foldl_cons, v3Foldl_addIndTypes_defeqs decl rest]; rfl
private theorem v3AddIndTypes_lookup_types {env : Spec.VEnv} {decl : VInductDecl}
    (hNd : decl.indNames.Nodup) :
    ∀ (j : Nat) (it : VInductType), decl.types[j]? = some it →
      (decl.addIndTypes env).constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ := by
  have hFold : ∀ (ts : List VInductType) (e : Spec.VEnv), (ts.map VInductType.name).Nodup →
      ∀ it ∈ ts,
        (ts.foldl (fun a t => a.addConstRaw t.name ⟨decl.uvars, decl.indTypeExpr t⟩) e).constants
          it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ := by
    intro ts; induction ts with
    | nil => intro _ _ _ h; cases h
    | cons _ rest ih =>
      intro e hnd it hit; simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons] at hit ⊢
      rcases hit with rfl | hit
      · rw [v3Foldl_addIndTypes_not_mem decl it.name rest _ hnd.1]; simp [Spec.VEnv.addConstRaw]
      · exact ih _ hnd.2 it hit
  exact fun _ it hj => hFold decl.types env hNd it (List.mem_of_getElem? hj)
private theorem v3AddIndTypes_raw_le_aux {env : Spec.VEnv} {rawDecl : VInductDecl}
    {it : VInductType} {listNm arrayNm listAuxNm arrayAuxNm : VName} {containerLvl : VLevel}
    {useArray useList : Bool} (hSingle : rawDecl.types = [it])
    (hNd : (v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList).allDeclaredNames.Nodup)
    (hFresh : ∀ nm ∈ (v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList).allDeclaredNames, env.constants nm = none) :
    (rawDecl.addIndTypes env).LE
      ((v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm
        containerLvl useArray useList).addIndTypes env) := by
  let d := v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl
    useArray useList
  have hIndNd : d.indNames.Nodup := (List.nodup_append.mp (List.nodup_append.mp hNd).1).1
  have hIndFresh : ∀ nm ∈ d.indNames, env.constants nm = none :=
    fun nm hm => hFresh nm (List.mem_append_left _ (List.mem_append_left _ hm))
  refine ⟨fun nm ci hEq => ?_, fun df hdf => by
    rw [VInductDecl.addIndTypes, v3Foldl_addIndTypes_defeqs d d.types env]
    simpa [VInductDecl.addIndTypes, hSingle, Spec.VEnv.addConstRaw] using hdf⟩
  by_cases hNm : nm = it.name
  · subst hNm
    have hRaw : (rawDecl.addIndTypes env).constants it.name =
        some ⟨rawDecl.uvars, rawDecl.indTypeExpr it⟩ := by
      simp [VInductDecl.addIndTypes, hSingle, Spec.VEnv.addConstRaw]
    rw [hRaw] at hEq; injection hEq with hCi; subst hCi
    have hAux0 : d.types[0]? = some (v3ElimType rawDecl listNm arrayNm listAuxNm arrayAuxNm
        containerLvl useArray useList it) := by simp [d, v3ElimNestedDecl, hSingle]
    simpa [d, v3ElimNestedDecl, v3ElimType, VInductDecl.indTypeExpr, hSingle] using
      v3AddIndTypes_lookup_types hIndNd 0 _ hAux0
  · have hEnv : env.constants nm = some ci := by
      simpa [VInductDecl.addIndTypes, hSingle, Spec.VEnv.addConstRaw, hNm] using hEq
    rw [VInductDecl.addIndTypes, v3Foldl_addIndTypes_not_mem d nm d.types env
      (fun hm => by rw [hIndFresh nm hm] at hEnv; cases hEnv), hEnv]
private theorem v3AddIndTypes_env_le {env : Spec.VEnv} {decl : VInductDecl}
    (hFresh : ∀ nm ∈ decl.indNames, env.constants nm = none) : env.LE (decl.addIndTypes env) :=
  ⟨fun nm _ hEq => by
    rw [VInductDecl.addIndTypes, v3Foldl_addIndTypes_not_mem decl nm decl.types env
      (fun hm => by rw [hFresh nm hm] at hEq; cases hEq), hEq],
   fun _ hdf => by rw [VInductDecl.addIndTypes, v3Foldl_addIndTypes_defeqs]; exact hdf⟩

private theorem v3IsPosField_lift_raw_to_aux {rawDecl : VInductDecl} {it : VInductType}
    {listNm arrayNm listAuxNm arrayAuxNm : VName} {containerLvl : VLevel}
    {useArray useList : Bool} (hSingle : rawDecl.types = [it]) (hParams : rawDecl.params = [])
    (hIdx : it.indices = []) :
    ∀ (fi : Nat) (F : VExpr), rawDecl.IsPosField fi F →
      F.hasConst (fun n => n == arrayAuxNm || n == listAuxNm) = false →
      (v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm
        containerLvl useArray useList).IsPosField fi F := by
  let d := v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl
    useArray useList
  have hNoAux : ∀ e : VExpr, rawDecl.hasIndOcc e = false →
      e.hasConst (fun n => n == arrayAuxNm || n == listAuxNm) = false → d.hasIndOcc e = false := by
    intro e hRaw hAux; apply v3HasIndOcc_false_of_noConst; intro nm hnm
    simp only [d, v3ElimNestedDecl, hSingle, VInductDecl.indNames, v3ElimType, v3ArrayAuxType,
      v3ListAuxType] at hnm
    have hSub : nm = it.name ∨ nm = arrayAuxNm ∨ nm = listAuxNm := by
      split at hnm
      · simpa using hnm
      · split at hnm
        · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hnm
          rcases hnm with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
        · exact Or.inl (by simpa using hnm)
    rcases hSub with rfl | rfl | rfl
    · exact v3HasConst_mono (fun c hc => by
        simp only [beq_iff_eq] at hc; subst hc; simp [VInductDecl.indNames, hSingle]) e hRaw
    · exact v3HasConst_mono (fun _ hc => by simp [hc]) e hAux
    · exact v3HasConst_mono (fun _ hc => by simp [hc]) e hAux
  have hPvLift : ∀ (depth : Nat) (e : VExpr), (rawDecl.parseValidIndApp depth e).isSome = true →
      (d.parseValidIndApp depth e).isSome = true := by
    intro depth e hSome; unfold VInductDecl.parseValidIndApp at hSome ⊢
    cases hFn : e.getAppFn with
    | const nm ls =>
      rw [hFn] at hSome; dsimp only at hSome ⊢
      cases hLs : (ls == rawDecl.indLvls) with
      | false => rw [hLs] at hSome; simp at hSome
      | true =>
        rw [hLs] at hSome
        rw [show d.indLvls = rawDecl.indLvls by simp [d, v3ElimNestedDecl, hSingle,
          VInductDecl.indLvls], hLs]
        simp only [↓reduceIte] at hSome ⊢
        cases hFi : rawDecl.findIndIdx nm with
        | none => rw [hFi] at hSome; simp at hSome
        | some j' =>
          rw [hFi] at hSome
          have hNm : nm = it.name ∧ j' = 0 := by
            simp only [VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, hSingle] at hFi
            split at hFi
            · rename_i heq; simp only [beq_iff_eq] at heq
              injection hFi with hj; exact ⟨heq.symm, hj.symm⟩
            · cases hFi
          rcases hNm with ⟨rfl, rfl⟩
          rw [show d.findIndIdx it.name = some 0 by simp [d, v3ElimNestedDecl, hSingle,
            VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, v3ElimType]]
          dsimp only
          rw [show d.types[0]? = some (v3ElimType rawDecl listNm arrayNm listAuxNm arrayAuxNm
            containerLvl useArray useList it) by simp [d, v3ElimNestedDecl, hSingle]]
          simp only [hSingle, List.getElem?_cons_zero, VInductDecl.numParams, hParams, hIdx,
            List.length_nil, Nat.add_zero] at hSome; dsimp only at hSome ⊢
          split at hSome
          · rename_i hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
            simp [show d.numParams = 0 by simp [d, v3ElimNestedDecl, hSingle,
              VInductDecl.numParams, hParams], v3ElimType, hIdx,
              List.eq_nil_of_length_eq_zero hC.1.1, VExpr.bvars]
          · simp at hSome
    | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rw [hFn] at hSome; simp at hSome
  intro fi F hPos hNoA
  have hLeaf : ∀ (acc : List VExpr) (e : VExpr),
      (match e with | .forallE _ _ => False | _ => True) →
      (rawDecl.parseRecFieldAux fi acc e).isSome = true →
      (d.parseRecFieldAux fi acc e).isSome = true := by
    intro acc e hNF hSome
    have hE1 : rawDecl.parseRecFieldAux fi acc e = match rawDecl.parseValidIndApp (fi + acc.length)
        e with | some (j, r) => some (acc, j, r) | none => none := by
      cases e <;> first | rfl | exact False.elim hNF
    have hE2 : d.parseRecFieldAux fi acc e = match d.parseValidIndApp (fi + acc.length)
        e with | some (j, r) => some (acc, j, r) | none => none := by
      cases e <;> first | rfl | exact False.elim hNF
    rw [hE1] at hSome; rw [hE2]
    have h2 := hPvLift (fi + acc.length) e (by
      cases h : rawDecl.parseValidIndApp (fi + acc.length) e <;> simp [h] at hSome ⊢)
    cases h' : d.parseValidIndApp (fi + acc.length) e <;> simp [h'] at h2 ⊢
  rcases hPos with hNoOcc | hRec
  · exact Or.inl (hNoAux F hNoOcc hNoA)
  · right
    suffices ∀ (acc : List VExpr) (e : VExpr),
        e.hasConst (fun n => n == arrayAuxNm || n == listAuxNm) = false →
        (rawDecl.parseRecFieldAux fi acc e).isSome = true →
        (d.parseRecFieldAux fi acc e).isSome = true from this [] F hNoA hRec
    intro acc e; induction e generalizing acc with
    | forallE dom _ _ ihb =>
      intro hNoE hSome; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hNoE
      simp only [VInductDecl.parseRecFieldAux] at hSome ⊢
      cases hD : rawDecl.hasIndOcc dom with
      | true => simp [hD] at hSome
      | false =>
        simp only [hD] at hSome; simp only [hNoAux dom hD hNoE.1]
        exact ihb (acc ++ [dom]) hNoE.2 hSome
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      intro _ hSome; exact hLeaf acc _ trivial hSome

/-- **Master Phase-2 `List`/`Array`-Nested Elimination Soundness (`InductWFB`)**:
eliminating ANY valid Phase-2 `List`/`Array`-nested non-mutual inductive (`v3NestedIndWFB`)
produces a mutual `VInductDecl` (`[I', ListAux]` or `[I', ArrayAux, ListAux]`) satisfying full
`VInductDecl.WF` AND `InductWFB InBound bud env declAux okInd`! -/
theorem v3ElimNestedDecl_inductWFB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {rawDecl : VInductDecl} {okInd : List Nat → Prop}
    {listNm arrayNm listAuxNm arrayAuxNm : VName} {containerLvl : VLevel} {useArray useList : Bool}
    (hNested : v3NestedIndWFB InBound bud env rawDecl okInd listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList) :
    InductWFB InBound bud env
      (v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList)
      okInd := by
  let d := v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl
    useArray useList
  obtain ⟨it, hSingle, hParams, hIdx, hLvl, hContWf, hListNeArr, hNd, hFresh, hOkLvl, hCtors,
    hSynth⟩ := hNested
  have hIndNd : d.indNames.Nodup := (List.nodup_append.mp (List.nodup_append.mp hNd).1).1
  have hIndFresh : ∀ nm ∈ d.indNames, env.constants nm = none :=
    fun nm hm => hFresh nm (List.mem_append_left _ (List.mem_append_left _ hm))
  have hRawLeAux := v3AddIndTypes_raw_le_aux (listNm := listNm) (arrayNm := arrayNm)
    (listAuxNm := listAuxNm) (arrayAuxNm := arrayAuxNm) (containerLvl := containerLvl)
    (useArray := useArray) (useList := useList) hSingle hNd hFresh
  have hDeclU : d.uvars = rawDecl.uvars := by simp [d, v3ElimNestedDecl, hSingle]
  have hDeclP : d.params = [] := by simp [d, v3ElimNestedDecl, hSingle, hParams]
  have hDeclL : d.level = rawDecl.level := by simp [d, v3ElimNestedDecl, hSingle]
  have hLvlWf : d.level.WF d.uvars := by rw [hDeclL, hDeclU, hLvl]; exact hContWf
  have hRawLeDecl : rawDecl.level.LE d.level := fun _ => by rw [hDeclL]; exact Nat.le_refl _
  have hIndAppConst : ∀ nm k, v3IndApp rawDecl nm k = .const nm d.indLvls := fun nm k => by
    simp [v3IndApp, d, v3ElimNestedDecl, hSingle, VInductDecl.indLvls, VInductDecl.numParams,
      hParams, VExpr.bvars, v3Apps_nil]
  have hBudRawToAux : ∀ c ci us, (rawDecl.addIndTypes env).constants c = some ci →
      (addIndTypesBudget bud rawDecl okInd).okConst c us →
      (addIndTypesBudget bud d okInd).okConst c us := by
    intro c ci us hc hok
    simp only [addIndTypesBudget, List.contains_eq_mem, decide_eq_true_eq] at hok ⊢
    by_cases hC : c = it.name
    · subst hC
      rw [ite_eq_left (by simp [d, v3ElimNestedDecl, hSingle, VInductDecl.indNames, v3ElimType])]
      rwa [ite_eq_left (by simp [VInductDecl.indNames, hSingle])] at hok
    · have hEnvC : env.constants c = some ci := by
        simpa [VInductDecl.addIndTypes, hSingle, Spec.VEnv.addConstRaw, hC] using hc
      rw [ite_eq_right (fun hm => by rw [hIndFresh c hm] at hEnvC; cases hEnvC)]
      rwa [ite_eq_right (by simp [VInductDecl.indNames, hSingle, hC])] at hok
  have hTargetOk : ∀ (j : Nat) (tgt : VInductType) (fi : Nat) (Γ : List VExpr),
      d.types[j]? = some tgt → d.findIndIdx tgt.name = some j → tgt.indices = [] →
      (d.addIndTypes env).constants tgt.name = some ⟨d.uvars, .sort d.level⟩ →
      d.indNames.contains tgt.name = true →
      d.IsPosField fi (.const tgt.name d.indLvls) ∧
      (d.addIndTypes env).HasType d.uvars Γ (.const tgt.name d.indLvls) (.sort d.level) ∧
      (∀ us, us.length = d.uvars → okInd us →
        HasTypeB InBound (addIndTypesBudget bud d okInd) (d.addIndTypes env) d.uvars
          (fun i => us.getD i 0) Γ (.const tgt.name d.indLvls) (.sort d.level)) := by
    intro j tgt fi Γ hT hF hTi hLk hM
    have hInstSort : (VExpr.sort d.level).instL (VLevel.params d.uvars) = .sort d.level :=
      congrArg VExpr.sort (v3InstL_level_params_id d.uvars _ hLvlWf)
    refine ⟨Or.inr (by simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
        VInductDecl.parseValidIndApp, VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc,
        VInductDecl.numParams, hDeclP, VExpr.bvars, hF, hT, hTi]),
      by have h := VEnv.HasType.const (Γ := Γ) hLk (VLevel.params_length d.uvars)
          (VLevel.params_wf d.uvars); rwa [hInstSort] at h,
      fun us hLen hok => by
        have hOkC : (addIndTypesBudget bud d okInd).okConst tgt.name
            (d.indLvls.map (VLevel.eval (fun i => us.getD i 0))) := by
          simp only [addIndTypesBudget, hM, ↓reduceIte, VInductDecl.indLvls]
          rwa [← hLen, v3Map_eval_params us]
        have h := IsDefEqB.constDF (InBound := InBound) (bud := addIndTypesBudget bud d okInd)
          (v := fun i => us.getD i 0) (Γ := Γ) hLk (VLevel.params_length d.uvars)
          (VLevel.params_length d.uvars) (VLevel.params_wf d.uvars) (VLevel.params_wf d.uvars)
          (VLevel.listEquiv_refl _) hOkC
        rwa [hInstSort] at h⟩
  have hInfo0 : d.types[0]? = some (v3ElimType rawDecl listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList it) ∧ d.findIndIdx it.name = some 0 ∧
      (d.addIndTypes env).constants it.name = some ⟨d.uvars, .sort d.level⟩ ∧
      d.indNames.contains it.name = true := by
    have hT0 : d.types[0]? = some (v3ElimType rawDecl listNm arrayNm listAuxNm arrayAuxNm
        containerLvl useArray useList it) := by simp [d, v3ElimNestedDecl, hSingle]
    exact ⟨hT0, by simp [d, v3ElimNestedDecl, hSingle, VInductDecl.findIndIdx,
        VInductDecl.findIndIdx.go, v3ElimType],
      by simpa [v3ElimType, VInductDecl.indTypeExpr, hDeclP, hIdx, v3Foralls_nil] using
        v3AddIndTypes_lookup_types hIndNd 0 _ hT0,
      by simp [d, v3ElimNestedDecl, hSingle, VInductDecl.indNames, v3ElimType]⟩
  have hInfoArr : useArray = true →
      d.types[1]? = some (v3ArrayAuxType rawDecl arrayAuxNm listAuxNm) ∧
      d.findIndIdx arrayAuxNm = some 1 ∧
      (d.addIndTypes env).constants arrayAuxNm = some ⟨d.uvars, .sort d.level⟩ ∧
      d.indNames.contains arrayAuxNm = true := fun hA => by
    have hNe : it.name ≠ arrayAuxNm := by
      simp only [d, v3ElimNestedDecl, hSingle, hA, ↓reduceIte, VInductDecl.indNames, v3ElimType,
        v3ArrayAuxType, v3ListAuxType, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hIndNd; exact hIndNd.1.1
    have hT1 : d.types[1]? = some (v3ArrayAuxType rawDecl arrayAuxNm listAuxNm) := by
      simp [d, v3ElimNestedDecl, hSingle, hA]
    exact ⟨hT1, by simp [d, v3ElimNestedDecl, hSingle, hA, VInductDecl.findIndIdx,
        VInductDecl.findIndIdx.go, v3ElimType, v3ArrayAuxType, beq_false_of_ne hNe],
      by simpa [v3ArrayAuxType, VInductDecl.indTypeExpr, hDeclP, v3Foralls_nil] using
        v3AddIndTypes_lookup_types hIndNd 1 _ hT1,
      by simp [d, v3ElimNestedDecl, hSingle, hA, VInductDecl.indNames, v3ArrayAuxType]⟩
  have hInfoList : (useList || useArray) = true →
      ∃ j, d.types[j]? = some (v3ListAuxType rawDecl it.name listAuxNm) ∧
        d.findIndIdx listAuxNm = some j ∧
        (d.addIndTypes env).constants listAuxNm = some ⟨d.uvars, .sort d.level⟩ ∧
        d.indNames.contains listAuxNm = true := fun hLA => by
    cases hA : useArray with
    | true =>
      have hNd3 : it.name ≠ listAuxNm ∧ arrayAuxNm ≠ listAuxNm := by
        simp only [d, v3ElimNestedDecl, hSingle, hA, ↓reduceIte, VInductDecl.indNames, v3ElimType,
          v3ArrayAuxType, v3ListAuxType, List.map_cons, List.map_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or] at hIndNd
        exact ⟨hIndNd.1.2, hIndNd.2.1⟩
      have hT2 : d.types[2]? = some (v3ListAuxType rawDecl it.name listAuxNm) := by
        simp [d, v3ElimNestedDecl, hSingle, hA]
      exact ⟨2, hT2, by simp [d, v3ElimNestedDecl, hSingle, hA, VInductDecl.findIndIdx,
          VInductDecl.findIndIdx.go, v3ElimType, v3ArrayAuxType, v3ListAuxType,
          beq_false_of_ne hNd3.1, beq_false_of_ne hNd3.2],
        by simpa [v3ListAuxType, VInductDecl.indTypeExpr, hDeclP, v3Foralls_nil] using
          v3AddIndTypes_lookup_types hIndNd 2 _ hT2,
        by simp [d, v3ElimNestedDecl, hSingle, hA, VInductDecl.indNames, v3ListAuxType]⟩
    | false =>
      have hL : useList = true := by simpa [hA] using hLA
      have hNd2 : it.name ≠ listAuxNm := by
        simp only [d, v3ElimNestedDecl, hSingle, hA, hL, Bool.false_eq_true, ↓reduceIte,
          VInductDecl.indNames, v3ElimType, v3ListAuxType, List.map_cons, List.map_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hIndNd; exact hIndNd.1
      have hT1 : d.types[1]? = some (v3ListAuxType rawDecl it.name listAuxNm) := by
        simp [d, v3ElimNestedDecl, hSingle, hA, hL]
      exact ⟨1, hT1, by simp [d, v3ElimNestedDecl, hSingle, hA, hL, VInductDecl.findIndIdx,
          VInductDecl.findIndIdx.go, v3ElimType, v3ListAuxType, beq_false_of_ne hNd2],
        by simpa [v3ListAuxType, VInductDecl.indTypeExpr, hDeclP, v3Foralls_nil] using
          v3AddIndTypes_lookup_types hIndNd 1 _ hT1,
        by simp [d, v3ElimNestedDecl, hSingle, hA, hL, VInductDecl.indNames, v3ListAuxType]⟩
  have hFieldsBridge : ∀ (fi : Nat) (Γ Fs : List VExpr) (usS : List VLevel),
      v3NestedFieldsOk InBound bud env rawDecl okInd it.name listNm arrayNm listAuxNm arrayAuxNm
        containerLvl useArray useList fi Γ Fs usS →
      VCtorFieldsWF d (d.addIndTypes env) fi Γ (v3ElimFields rawDecl it.name listNm arrayNm
        listAuxNm arrayAuxNm containerLvl useArray useList fi Fs) usS ∧
      (∀ us, us.length = d.uvars → okInd us →
        VCtorFieldsWFB InBound (addIndTypesBudget bud d okInd) d (d.addIndTypes env)
          (fun i => us.getD i 0) fi Γ (v3ElimFields rawDecl it.name listNm arrayNm listAuxNm
            arrayAuxNm containerLvl useArray useList fi Fs) usS) := by
    intro fi Γ Fs; induction Fs generalizing fi Γ with
    | nil =>
      intro usS hOk; cases usS with
      | nil => exact ⟨.nil, fun _ _ _ => .nil⟩ | cons _ _ => exact False.elim hOk
    | cons F Fs ih =>
      intro usS hOk; cases usS with
      | nil => exact False.elim hOk
      | cons u uRest =>
        obtain ⟨⟨huWf, huLe, huIB, hCase⟩, hRest⟩ := hOk
        let Felim := v3ElimField rawDecl it.name listNm arrayNm listAuxNm arrayAuxNm
          containerLvl useArray useList fi F
        have hTail := ih (fi + 1) (Felim :: Γ) uRest hRest
        have hFBoth : d.IsPosField fi Felim ∧
            (d.addIndTypes env).HasType d.uvars Γ Felim (.sort u) ∧
            (∀ us, us.length = d.uvars → okInd us →
              HasTypeB InBound (addIndTypesBudget bud d okInd) (d.addIndTypes env) d.uvars
                (fun i => us.getD i 0) Γ Felim (.sort u)) := by
          rcases hCase with ⟨hPos, hEq, hNoAux, hTy, hTyB⟩ | ⟨hLA, rfl, rfl⟩ | ⟨hA, rfl, rfl⟩
          · change d.IsPosField fi Felim ∧ _; rw [show Felim = F from hEq]
            refine ⟨v3IsPosField_lift_raw_to_aux hSingle hParams hIdx fi F hPos hNoAux, ?_, ?_⟩
            · rw [hDeclU]
              exact (v3IsDefEqB_mono_dom (b2 := VBudget.top) hRawLeAux (fun _ _ _ _ _ => trivial)
                (fun _ _ _ _ => trivial)
                (isDefEq_to_isDefEqB_unbounded (v := fun _ => 0) hTy)).toIsDefEq
            · intro us hLen hok; rw [hDeclU]
              exact v3IsDefEqB_mono_dom hRawLeAux hBudRawToAux (fun _ _ _ h => h)
                (hTyB us (hDeclU ▸ hLen) hok)
          · obtain ⟨j, hTj, hFj, hLkj, hMj⟩ := hInfoList hLA
            have hNeC : (VExpr.app (.const listNm [containerLvl]) (.const it.name d.indLvls) ==
                VExpr.app (.const arrayNm [containerLvl]) (.const it.name d.indLvls)) = false := by
              simp only [beq_eq_false_iff_ne]
              intro h; injection h with h1 _; injection h1 with h2 _; exact hListNeArr h2
            have hElimEq : Felim = .const listAuxNm d.indLvls := by
              show v3ElimField _ _ _ _ _ _ _ _ _ _ _ = _
              unfold v3ElimField v3ContainerApp; simp [hIndAppConst, hNeC, hLA]
            rw [hElimEq, ← hDeclL]; exact hTargetOk j _ fi Γ hTj hFj rfl hLkj hMj
          · obtain ⟨hT1, hF1, hLk1, hM1⟩ := hInfoArr hA
            have hElimEq : Felim = .const arrayAuxNm d.indLvls := by
              show v3ElimField _ _ _ _ _ _ _ _ _ _ _ = _
              unfold v3ElimField v3ContainerApp; simp [hA, hIndAppConst]
            rw [hElimEq, ← hDeclL]; exact hTargetOk 1 _ fi Γ hT1 hF1 rfl hLk1 hM1
        exact ⟨.cons (hDeclU ▸ huWf) (hDeclL ▸ huLe) hFBoth.2.1 hFBoth.1 hTail.1,
          fun us hLen hok => .cons (hDeclU ▸ huWf) (hDeclL ▸ huLe)
            (huIB us (hDeclU ▸ hLen) hok) (hFBoth.2.2 us hLen hok) hFBoth.1 (hTail.2 us hLen hok)⟩
  have hAuxCtorsOk : ∀ t ∈ d.types, t.indices = [] ∧
      ∀ c ∈ t.ctors, c.indices = [] ∧
        VCtorFieldsWF d (d.addIndTypes env) 0 [] c.fields c.fieldSorts ∧
        (∀ us, us.length = d.uvars → okInd us →
          VCtorFieldsWFB InBound (addIndTypesBudget bud d okInd) d (d.addIndTypes env)
            (fun i => us.getD i 0) 0 [] c.fields c.fieldSorts) := by
    intro t ht
    have hMem : t = v3ElimType rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl
        useArray useList it ∨ (useArray = true ∧ t = v3ArrayAuxType rawDecl arrayAuxNm listAuxNm) ∨
      ((useList || useArray) = true ∧ t = v3ListAuxType rawDecl it.name listAuxNm) := by
      simp only [d, v3ElimNestedDecl, hSingle] at ht
      cases hA : useArray with
      | true =>
        simp only [hA, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        exact Or.inr (Or.inr ⟨by simp, rfl⟩)
      | false =>
        cases hL : useList with
        | true =>
          simp only [hA, hL, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at ht
          rcases ht with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr ⟨by simp, rfl⟩)
        | false =>
          simp only [hA, hL, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at ht; exact Or.inl ht
    rcases hMem with rfl | ⟨hA, rfl⟩ | ⟨hLA, rfl⟩
    · refine ⟨by simp [v3ElimType, hIdx], fun c hc => ?_⟩
      simp only [v3ElimType, List.mem_map] at hc; obtain ⟨c0, hc0, rfl⟩ := hc
      obtain ⟨hIdx0, hF0⟩ := hCtors c0 hc0
      have hBr := hFieldsBridge 0 [] c0.fields c0.fieldSorts hF0; exact ⟨hIdx0, hBr.1, hBr.2⟩
    · obtain ⟨j, hTj, hFj, hLkj, hMj⟩ := hInfoList (by simp [hA])
      refine ⟨rfl, fun c hc => ?_⟩; simp only [v3ArrayAuxType, List.mem_singleton] at hc; subst hc
      have h0 := hTargetOk j _ 0 [] hTj hFj rfl hLkj hMj
      simp only [hDeclL] at h0; rw [hIndAppConst listAuxNm 0]
      exact ⟨rfl, .cons (hDeclL ▸ hLvlWf) (Or.inl hRawLeDecl) h0.2.1 h0.1 .nil,
        fun us hLen hok => .cons (hDeclL ▸ hLvlWf) (Or.inl hRawLeDecl)
          (hOkLvl us (hDeclU ▸ hLen) hok) (h0.2.2 us hLen hok) h0.1 .nil⟩
    · obtain ⟨j, hTj, hFj, hLkj, hMj⟩ := hInfoList hLA
      refine ⟨rfl, fun c hc => ?_⟩
      simp only [v3ListAuxType, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨rfl, .nil, fun _ _ _ => .nil⟩
      · have h0 := hTargetOk 0 _ 0 [] hInfo0.1 hInfo0.2.1 (by simp [v3ElimType, hIdx])
          hInfo0.2.2.1 hInfo0.2.2.2
        have h1 := hTargetOk j _ 1 [.const it.name d.indLvls] hTj hFj rfl hLkj hMj
        simp only [hDeclL] at h0 h1; rw [hIndAppConst it.name 0, hIndAppConst listAuxNm 1]
        exact ⟨rfl, .cons (hDeclL ▸ hLvlWf) (Or.inl hRawLeDecl) h0.2.1 h0.1
            (.cons (hDeclL ▸ hLvlWf) (Or.inl hRawLeDecl) h1.2.1 h1.1 .nil),
          fun us hLen hok => .cons (hDeclL ▸ hLvlWf) (Or.inl hRawLeDecl)
            (hOkLvl us (hDeclU ▸ hLen) hok) (h0.2.2 us hLen hok) h0.1
            (.cons (hDeclL ▸ hLvlWf) (Or.inl hRawLeDecl) (hOkLvl us (hDeclU ▸ hLen) hok)
              (h1.2.2 us hLen hok) h1.1 .nil)⟩
  have hWF : d.WF env :=
    { nonempty := by simp [d, v3ElimNestedDecl, hSingle]
    , level_wf := hLvlWf, names_nodup := hNd, names_fresh := hFresh
    , params_wf := by rw [hDeclP]; exact .nil
    , indices_wf := fun t ht => by rw [(hAuxCtorsOk t ht).1]; exact .nil
    , ctors_wf := fun t ht c hc => by
        obtain ⟨hIdxT, hCT⟩ := hAuxCtorsOk t ht; obtain ⟨hIdxC, hCF, _⟩ := hCT c hc
        exact ⟨by rw [hDeclP]; exact hCF, (fun _ hm => by rw [hIdxC] at hm; cases hm),
          by rw [hIdxC, hIdxT]; exact .nil⟩
    , largeElim_iff := by
        have hLE : d.largeElim = true := by simp [d, v3ElimNestedDecl, hSingle]
        exact ⟨fun _ => Or.inl (fun v => by simp [hDeclL, hLvl, VLevel.eval]), fun _ => hLE⟩
    , isK_iff := by
        have hK : d.isK = false := by simp [d, v3ElimNestedDecl, hSingle]
        exact ⟨(fun h => by rw [hK] at h; cases h),
          fun h => by have hz := h.1 (fun _ => 0); simp [hDeclL, hLvl, VLevel.eval] at hz⟩
    , synth_closed := hSynth }
  exact ⟨hWF, fun us hLen hok => ⟨hDeclL ▸ hOkLvl us (hDeclU ▸ hLen) hok,
    by rw [hDeclP]; exact .nil, fun t ht => by rw [(hAuxCtorsOk t ht).1]; exact .nil,
    fun t ht c hc => by
      obtain ⟨hIdxT, hCT⟩ := hAuxCtorsOk t ht; obtain ⟨hIdxC, _, hCFB⟩ := hCT c hc
      exact ⟨by rw [hDeclP]; exact hCFB us hLen hok, by rw [hIdxC, hIdxT]; exact .nil⟩⟩⟩

/-- **Master `WFStd3CastB` + `SemHierarchy` `EnvModel` + `Sort 0..8` Consistency Soundness for
Phase-2 `List`/`Array`-Nested Inductives** (`0` `OmegaInaccessible`, `<= std3`)! -/
theorem v3ElimNestedDecl_wfStd3CastB_model_and_consistent
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {rawDecl : VInductDecl} {okInd : List Nat → Prop}
    {listNm arrayNm listAuxNm arrayAuxNm : VName} {containerLvl : VLevel} {useArray useList : Bool}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hNested : v3NestedIndWFB (fun k => k ≤ 8) budSub env rawDecl okInd
      listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList)
    (hStd : RespectsStdHooks (.induct
      (v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList)))
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    let declAux := v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub declAux okInd
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud declAux okInd
    let env' := declAux.addInduct env
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct declAux) I np ni nf nrecs curIdx
    InductWFB (fun k => k ≤ 8) budSub env declAux okInd ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 bud' env' M ∧ DefEqSubtermOk boundedHierarchy8 budSub' env' M ∧
      HasAllStdHooks boundedHierarchy8 env' M ∧ DefEqSemHasType boundedHierarchy8 bud' env' M ∧
      OneCtorProjSem boundedHierarchy8 bud' env' M oc') ∧
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  have hwfb := v3ElimNestedDecl_inductWFB hNested
  have hwf' : WFStd3CastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8) budSub _ okInd)
      (addInductBudget (InBound := fun k => k ≤ 8) bud _ okInd)
      ((v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm
        containerLvl useArray useList).addInduct env) _ := .decl hwf (.induct hwfb hStd)
  have hFalse' := (VInductDecl.le_addInduct hwfb.wf).1 stdFalseName _ hFalse
  obtain ⟨_, _, _, M, hM, hSub, hHooks, hDef, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwf'
  exact ⟨hwfb, hwf', ⟨M, hM, hSub, hHooks, hDef, h1c⟩, wfStd3CastB_consistent_bounded hwf' hFalse'⟩

/-! ## 4. Concrete Base Environment (`False + 4 Payload Carriers`) -/

@[expose] def v3TagName (tag : Nat) (bs : List UInt8) : VName := .str (.num .anonymous tag) bs
@[expose] def v3NameMiniSourceInfo : VName := v3TagName 1 [83, 73]
@[expose] def v3NameMiniName : VName := v3TagName 2 [78, 109]
@[expose] def v3NameMiniString : VName := v3TagName 3 [83, 116, 114]
@[expose] def v3NameMiniPreresolved : VName := v3TagName 4 [80, 114, 101]

@[expose] def v3PayloadsDecl : VInductDecl :=
  let mkCarrier (nm : VName) : VInductType :=
    { name := nm, indices := []
    , ctors := [{ name := nm.appendStr "mk", fields := [], fieldSorts := [], indices := [] }] }
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types := [v3NameMiniSourceInfo, v3NameMiniName, v3NameMiniString,
      v3NameMiniPreresolved].map mkCarrier }

@[expose] def v3BaseEnv : Spec.VEnv :=
  v3PayloadsDecl.addInduct (canonFalseDecl.addInduct Spec.VEnv.empty)
@[expose] def v3BaseBud : VBudget :=
  let b1 := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl (fun _ => True)
  addInductBudget (InBound := fun k => k ≤ 8) b1 v3PayloadsDecl (fun _ => True)

@[expose] def v3NameRoot : VName → VName
  | .anonymous => .anonymous
  | .str .anonymous s => .str .anonymous s
  | .str p _ => v3NameRoot p
  | .num .anonymous n => .num .anonymous n
  | .num p _ => v3NameRoot p

theorem v3AddInduct_const_none_of_not_mem {env : Spec.VEnv} {decl : VInductDecl}
    {nm : VName} (hEnv : env.constants nm = none) (hNot : nm ∉ decl.allDeclaredNames) :
    (decl.addInduct env).constants nm = none := by
  have hRecs : ∀ (ts : List VInductType) (d : Nat) (e : Spec.VEnv),
      nm ∉ ts.map (fun it => it.name.mkRec) →
      (VInductDecl.addRecs.go decl d e ts).constants nm = e.constants nm := by
    intro ts; induction ts with
    | nil => intro _ _ _; rfl
    | cons _ _ ih =>
      intro d e hni; simp only [List.map_cons, List.mem_cons, not_or] at hni
      rw [VInductDecl.addRecs.go, ih (d + 1) _ hni.2]; simp [Spec.VEnv.addConstRaw, hni.1]
  have hCtors : ∀ (ts : List VInductType) (e : Spec.VEnv),
      nm ∉ ts.flatMap (fun it => it.ctors.map VInductCtor.name) →
      (ts.foldl (fun acc it => it.ctors.foldl (fun acc' c =>
        acc'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩) acc) e).constants nm =
        e.constants nm := by
    intro ts; induction ts with
    | nil => intro _ _; rfl
    | cons t _ ih =>
      intro e hni; simp only [List.flatMap_cons, List.mem_append, not_or] at hni
      rw [List.foldl_cons, ih _ hni.2]
      suffices ∀ (cs : List VInductCtor) (e' : Spec.VEnv), nm ∉ cs.map VInductCtor.name →
          (cs.foldl (fun a c => a.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr t c⟩)
            e').constants nm = e'.constants nm from this t.ctors e hni.1
      intro cs; induction cs with
      | nil => intro _ _; rfl
      | cons _ _ ihc =>
        intro e' hnic; simp only [List.map_cons, List.mem_cons, not_or] at hnic
        rw [List.foldl_cons, ihc _ hnic.2]; simp [Spec.VEnv.addConstRaw, hnic.1]
  have hDefs : ∀ (dfs : List VDefEq) (e : Spec.VEnv),
      (e.addDefEqList dfs).constants nm = e.constants nm := by
    intro dfs; induction dfs with | nil => intro _; rfl | cons _ _ ih => intro e; exact ih _
  unfold VInductDecl.addInduct VInductDecl.addRecs VInductDecl.addCtors VInductDecl.addIndTypes
  rw [hDefs, hRecs decl.types 0 _ (fun h => hNot (List.mem_append_right _ h)),
      hCtors decl.types _ (fun h => hNot (List.mem_append_left _ (List.mem_append_right _ h))),
      v3Foldl_addIndTypes_not_mem decl nm decl.types env
        (fun h => hNot (List.mem_append_left _ (List.mem_append_left _ h))), hEnv]
theorem v3AddInductBudget_okConst_pres {bud : VBudget} {decl : VInductDecl}
    {okInd : List Nat → Prop} {nm : VName} {us : List Nat}
    (hNot : nm ∉ decl.allDeclaredNames) (hok : bud.okConst nm us) :
    (addInductBudget (InBound := fun k => k ≤ 8) bud decl okInd).okConst nm us := by
  have h1 : nm ∉ decl.indNames := fun hm =>
    hNot (List.mem_append_left _ (List.mem_append_left _ hm))
  have h2 : nm ∉ decl.types.flatMap (fun it => it.ctors.map VInductCtor.name) := fun hm =>
    hNot (List.mem_append_left _ (List.mem_append_right _ hm))
  have h3 : nm ∉ decl.types.map (fun it => it.name.mkRec) := fun hm =>
    hNot (List.mem_append_right _ hm)
  simp only [addInductBudget, List.contains_eq_mem, Bool.or_eq_true, decide_eq_true_eq,
    h1, h2, h3, or_self, ↓reduceIte]; exact hok
theorem v3RespectsStdHooks_of_root {vd : VInductDecl}
    (h : ∀ nm ∈ vd.allDeclaredNames,
      v3NameRoot nm ≠ VName.mkStr1 "Eq" ∧ v3NameRoot nm ≠ VName.mkStr1 "Iff" ∧
      v3NameRoot nm ≠ VName.mkStr1 "Nonempty" ∧ v3NameRoot nm ≠ VName.mkStr1 "Quot" ∧
      v3NameRoot nm ≠ VName.mkStr1 "False") : RespectsStdHooks (.induct vd) := by
  apply v2Ind_respectsStdHooks_of_noShadow; intro nm hHook hIn
  obtain ⟨h1, h2, h3, h4, h5⟩ := h nm hIn
  simp only [v2StdHookNames, List.mem_cons, List.not_mem_nil, or_false] at hHook
  rcases hHook with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl
theorem v3Ne_appendStr (p : VName) (s : String) : p ≠ p.appendStr s := fun h => by
  have := congrArg sizeOf h; simp [VName.appendStr] at this; omega
theorem v3NotMem_of_root {nm : VName} {l : List VName}
    (h : ∀ x ∈ l, v3NameRoot nm ≠ v3NameRoot x) : nm ∉ l := fun hm => h nm hm rfl
theorem v3RespectsStdHooks_of_numRoot {vd : VInductDecl}
    (h : ∀ nm ∈ vd.allDeclaredNames, ∃ tag, v3NameRoot nm = .num .anonymous tag) :
    RespectsStdHooks (.induct vd) :=
  v3RespectsStdHooks_of_root fun nm hm => by
    obtain ⟨_, hr⟩ := h nm hm
    exact ⟨(by rw [hr]; intro h; cases h), (by rw [hr]; intro h; cases h),
      (by rw [hr]; intro h; cases h), (by rw [hr]; intro h; cases h),
      (by rw [hr]; intro h; cases h)⟩

/-- Generic `allDeclaredNames.Nodup` proof from distinct type roots and distinct ctor suffixes. -/
theorem v3AllDeclaredNames_nodup_of_tags {decl : VInductDecl}
    (hIndNd : (decl.types.map fun it => v3NameRoot it.name).Nodup)
    (hCtors : ∀ it ∈ decl.types, ∃ strs : List String,
      it.ctors.map VInductCtor.name = strs.map it.name.appendStr ∧ ("rec" :: strs).Nodup)
    (hRootApp : ∀ it ∈ decl.types, ∀ s : String,
      v3NameRoot (it.name.appendStr s) = v3NameRoot it.name) :
    decl.allDeclaredNames.Nodup := by
  have hOfMap : ∀ {α β : Type} (f : α → β) {l : List α}, (l.map f).Nodup → l.Nodup := by
    intro _ _ f l; induction l with
    | nil => exact fun _ => List.nodup_nil
    | cons _ _ ih =>
      intro h; simp only [List.map_cons, List.nodup_cons] at h ⊢
      exact ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
  have hMapInj : ∀ {α β : Type} {f : α → β}, (∀ a b, f a = f b → a = b) →
      ∀ {l : List α}, l.Nodup → (l.map f).Nodup := by
    intro _ _ f hi l; induction l with
    | nil => exact fun _ => List.nodup_nil
    | cons _ _ ih =>
      intro h; simp only [List.map_cons, List.nodup_cons] at h ⊢
      exact ⟨fun hm => by
        rw [List.mem_map] at hm; obtain ⟨_, hb, he⟩ := hm; exact h.1 (hi _ _ he ▸ hb), ih h.2⟩
  have hInd : decl.indNames.Nodup := hOfMap v3NameRoot
    (by simpa [VInductDecl.indNames, List.map_map, Function.comp_def] using hIndNd)
  have hRec : (decl.types.map fun it => it.name.mkRec).Nodup := by
    have hM : ((decl.types.map fun it => it.name.mkRec).map v3NameRoot) =
        decl.types.map (fun it => v3NameRoot it.name) := by
      rw [List.map_map]; exact List.map_congr_left fun it hit => hRootApp it hit "rec"
    exact hOfMap v3NameRoot (hM ▸ hIndNd)
  have hEqOfRoot : ∀ (ts : List VInductType), (ts.map fun it => v3NameRoot it.name).Nodup →
      ∀ {t1 t2}, t1 ∈ ts → t2 ∈ ts → v3NameRoot t1.name = v3NameRoot t2.name → t1 = t2 := by
    intro ts; induction ts with
    | nil => intro _ _ _ h; cases h
    | cons _ _ ih =>
      intro hnd _ _ h1 h2 heq; simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · rfl
      · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem h2))
      · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem h1))
      · exact ih hnd.2 h1 h2 heq
  have hCtorNd : ∀ (ts : List VInductType), (ts.map fun it => v3NameRoot it.name).Nodup →
      (∀ it ∈ ts, ∃ strs : List String,
        it.ctors.map VInductCtor.name = strs.map it.name.appendStr ∧ ("rec" :: strs).Nodup) →
      (∀ it ∈ ts, ∀ s, v3NameRoot (it.name.appendStr s) = v3NameRoot it.name) →
      (ts.flatMap fun it => it.ctors.map VInductCtor.name).Nodup := by
    intro ts; induction ts with
    | nil => intro _ _ _; exact List.nodup_nil
    | cons t _ ih =>
      intro hnd hC hR; simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]; obtain ⟨strs, hEq, hNdS⟩ := hC t List.mem_cons_self
      refine ⟨?_, ih hnd.2 (fun x hx => hC x (List.mem_cons_of_mem _ hx))
          (fun x hx => hR x (List.mem_cons_of_mem _ hx)), fun a ha b hb hEqAB => ?_⟩
      · rw [hEq]
        exact hMapInj (fun _ _ h => by injection h with _ hs; exact String.toUTF8_toList_inj hs)
          (List.nodup_cons.mp hNdS).2
      · subst hEqAB; rw [hEq, List.mem_map] at ha; obtain ⟨x, _, rfl⟩ := ha
        rw [List.mem_flatMap] at hb; obtain ⟨t2, h2, hcx⟩ := hb
        obtain ⟨s2, hEq2, _⟩ := hC t2 (List.mem_cons_of_mem _ h2); rw [hEq2, List.mem_map] at hcx
        obtain ⟨y, _, hy⟩ := hcx; have hr := congrArg v3NameRoot hy
        rw [hR t2 (List.mem_cons_of_mem _ h2) y, hR t List.mem_cons_self x] at hr
        exact hnd.1 (hr ▸ List.mem_map_of_mem h2)
  unfold VInductDecl.allDeclaredNames; rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hInd, hCtorNd decl.types hIndNd hCtors hRootApp, fun a ha b hb hEqAB => ?_⟩, hRec,
    fun a ha b hb hEqAB => ?_⟩
  · subst hEqAB; rw [List.mem_map] at ha; obtain ⟨t1, h1, rfl⟩ := ha
    rw [List.mem_flatMap] at hb; obtain ⟨t2, h2, hcx⟩ := hb
    obtain ⟨strs, hEq, _⟩ := hCtors t2 h2; rw [hEq, List.mem_map] at hcx; obtain ⟨s, _, hs⟩ := hcx
    have hEqT := hEqOfRoot decl.types hIndNd h1 h2 (by rw [← hs, hRootApp t2 h2 s])
    subst hEqT; exact v3Ne_appendStr t1.name s hs.symm
  · subst hEqAB; rw [List.mem_map] at hb; obtain ⟨t2, h2, rfl⟩ := hb
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_map] at ha; obtain ⟨t1, h1, hEq⟩ := ha
      have hEqT := hEqOfRoot decl.types hIndNd h1 h2
        (by rw [hEq, VName.mkRec, hRootApp t2 h2 "rec"])
      subst hEqT; exact v3Ne_appendStr t1.name "rec" hEq
    · rw [List.mem_flatMap] at ha; obtain ⟨t1, h1, hcx⟩ := ha
      obtain ⟨strs, hEq, hNdS⟩ := hCtors t1 h1; rw [hEq, List.mem_map] at hcx
      obtain ⟨s, hsMem, hs⟩ := hcx
      have hEqT := hEqOfRoot decl.types hIndNd h1 h2 (by
        have := congrArg v3NameRoot hs
        rw [VName.mkRec, hRootApp t2 h2 "rec", hRootApp t1 h1 s] at this; exact this)
      subst hEqT
      exact VName.appendStr_ne_of_ne (s1 := s) (s2 := "rec")
        (fun h => (List.nodup_cons.mp hNdS).1 (h ▸ hsMem)) hs

/-- `Sort 0..8` `WFStd3CastB` proof for `v3BaseEnv` (`False + 4 payload carriers`). -/
theorem v3BaseEnv_wfStd3CastB :
    ∃ ocBase, WFStd3CastB (fun k => k ≤ 8) v3BaseBud v3BaseBud v3BaseEnv ocBase ∧
      v3BaseEnv.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      v3BaseEnv.constants v3NameMiniSourceInfo = some ⟨0, .sort (.succ .zero)⟩ ∧
      v3BaseEnv.constants v3NameMiniName = some ⟨0, .sort (.succ .zero)⟩ ∧
      v3BaseEnv.constants v3NameMiniString = some ⟨0, .sort (.succ .zero)⟩ ∧
      v3BaseEnv.constants v3NameMiniPreresolved = some ⟨0, .sort (.succ .zero)⟩ ∧
      v3BaseBud.okConst v3NameMiniSourceInfo [] ∧ v3BaseBud.okConst v3NameMiniName [] ∧
      v3BaseBud.okConst v3NameMiniString [] ∧ v3BaseBud.okConst v3NameMiniPreresolved [] := by
  let env1 := canonFalseDecl.addInduct Spec.VEnv.empty
  let b1 := addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty canonFalseDecl (fun _ => True)
  have hFalseWF : canonFalseDecl.WF Spec.VEnv.empty :=
    { nonempty := by decide, level_wf := trivial, names_fresh := fun _ _ => rfl, params_wf := .nil
    , names_nodup := by
        simp [VInductDecl.allDeclaredNames, canonFalseDecl]; exact v3Ne_appendStr _ _
    , indices_wf := fun _ h => (by simp [canonFalseDecl] at h; subst h; exact .nil)
    , ctors_wf := fun _ h _ hc => (by simp [canonFalseDecl] at h; subst h; cases hc)
    , largeElim_iff := ⟨fun _ => Or.inr (by simp [canonFalseDecl]), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => nomatch h),
        fun h => by simp [VInductDecl.IsKTarget, canonFalseDecl] at h⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  have hwf1 : WFStd3CastB (fun k => k ≤ 8) b1 b1 env1 _ :=
    .decl (.empty rfl fun _ _ h => h) (.induct ⟨hFalseWF, fun _ _ _ =>
      ⟨by simp [canonFalseDecl, VLevel.eval], .nil,
       fun _ h => by simp [canonFalseDecl] at h; subst h; exact .nil,
       fun _ h _ hc => by simp [canonFalseDecl] at h; subst h; cases hc⟩⟩
      (v2Ind_respectsStdHooks_canon (by simp)))
  have hFalseR : ∀ nm ∈ canonFalseDecl.allDeclaredNames, v3NameRoot nm = stdFalseName :=
    fun _ hm => by simp [VInductDecl.allDeclaredNames, canonFalseDecl] at hm
                   rcases hm with rfl | rfl <;> rfl
  have hPayR : ∀ nm ∈ v3PayloadsDecl.allDeclaredNames,
      ∃ tag, v3NameRoot nm = .num .anonymous tag := fun _ hm => by
    simp only [VInductDecl.allDeclaredNames, v3PayloadsDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl⟩
  have hPayWF : v3PayloadsDecl.WF env1 :=
    { nonempty := by decide, level_wf := trivial, params_wf := .nil
    , names_fresh := fun nm hm => by
        obtain ⟨_, hr⟩ := hPayR nm hm
        exact v3AddInduct_const_none_of_not_mem rfl
          (v3NotMem_of_root fun x hx => by rw [hr, hFalseR x hx]; intro h; cases h)
    , names_nodup := v3AllDeclaredNames_nodup_of_tags (by decide)
        (fun _ h => by simp only [v3PayloadsDecl, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h
                       exact ⟨["mk"], rfl, by decide⟩)
        (fun _ h _ => by
          simp only [v3PayloadsDecl, List.mem_map] at h; obtain ⟨_, hm, rfl⟩ := h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> rfl)
    , indices_wf := fun _ h => by
        simp only [v3PayloadsDecl, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; exact .nil
    , ctors_wf := fun _ h _ hc => by
        simp only [v3PayloadsDecl, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h
        simp only [List.mem_singleton] at hc; subst hc; exact ⟨.nil, (fun _ h => by cases h), .nil⟩
    , largeElim_iff := ⟨fun _ => Or.inl (fun _ => Nat.succ_pos _), fun _ => rfl⟩
    , isK_iff := ⟨(fun h => nomatch h), fun h => by
        have := h.1 (fun _ => 0); simp [v3PayloadsDecl, VLevel.eval] at this⟩
    , synth_closed := VInductDecl.synthClosed_of_bool (by decide) }
  have hwf2 : WFStd3CastB (fun k => k ≤ 8) v3BaseBud v3BaseBud v3BaseEnv _ :=
    .decl hwf1 (.induct ⟨hPayWF, fun _ _ _ => ⟨by simp [v3PayloadsDecl, VLevel.eval], .nil,
      fun _ h => by
        simp only [v3PayloadsDecl, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; exact .nil,
      fun _ h _ hc => by simp only [v3PayloadsDecl, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h
                         simp only [List.mem_singleton] at hc; subst hc; exact ⟨.nil, .nil⟩⟩⟩
      (v3RespectsStdHooks_of_numRoot hPayR))
  have hLkP := (addInduct_const_lookup hPayWF).1
  have hLkI : ∀ i (hi : i < 4), v3BaseEnv.constants (v3PayloadsDecl.types[i]'hi).name =
      some ⟨0, .sort (.succ .zero)⟩ := fun i hi => by
    have h := hLkP i hi
    rcases i with _ | _ | _ | _ | i <;>
      first | simpa [v3BaseEnv, v3PayloadsDecl, VInductDecl.indTypeExpr, v3Foralls_nil] using h |
        omega
  exact ⟨_, hwf2,
    (VInductDecl.le_addInduct hPayWF).1 _ _ (by
      simpa [env1, canonFalseDecl, VInductDecl.indTypeExpr, v3Foralls_nil, stdFalseName] using
        (addInduct_const_lookup hFalseWF).1 0 (by simp [canonFalseDecl])),
    hLkI 0 (by decide), hLkI 1 (by decide), hLkI 2 (by decide), hLkI 3 (by decide),
    by simp [v3BaseBud, addInductBudget, v3PayloadsDecl, VInductDecl.indNames],
    by simp [v3BaseBud, addInductBudget, v3PayloadsDecl, VInductDecl.indNames],
    by simp [v3BaseBud, addInductBudget, v3PayloadsDecl, VInductDecl.indNames],
    by simp [v3BaseBud, addInductBudget, v3PayloadsDecl, VInductDecl.indNames]⟩

/-! ## 5. Concrete `0`-Hyp Witnesses: `MiniSyntax` & `MiniLkSyntax` -/

@[expose] def v3NameMiniSyntax : VName :=
  v3TagName 10 [77, 105, 110, 105, 83, 121, 110, 116, 97, 120]
@[expose] def v3NameMiniSyntaxArrAux : VName := v3TagName 11 [65, 114, 114, 65, 117, 120]
@[expose] def v3NameMiniSyntaxListAux : VName := v3TagName 12 [76, 105, 115, 116, 65, 117, 120]
@[expose] def v3NameMiniLkSyntax : VName :=
  v3TagName 20 [77, 105, 110, 105, 76, 107, 83, 121, 110, 116, 97, 120]
@[expose] def v3NameMiniLkSyntaxArrAux : VName := v3TagName 21 [65, 114, 114, 65, 117, 120]
@[expose] def v3NameMiniLkSyntaxListAux : VName := v3TagName 22 [76, 105, 115, 116, 65, 117, 120]

/-- Shared 4-constructor syntax-family type (`missing | node (args : argExpr) | atom | ident`). -/
@[expose] def v3SyntaxFamilyType (iNm : VName) (nodeArgExpr : VExpr) : VInductType :=
  { name := iNm, indices := [], ctors :=
      [ { name := iNm.appendStr "missing", fields := [], fieldSorts := [], indices := [] }
      , { name := iNm.appendStr "node"
        , fields := [.const v3NameMiniSourceInfo [], .const v3NameMiniName [], nodeArgExpr]
        , fieldSorts := [.succ .zero, .succ .zero, .succ .zero], indices := [] }
      , { name := iNm.appendStr "atom"
        , fields := [.const v3NameMiniSourceInfo [], .const v3NameMiniString []]
        , fieldSorts := [.succ .zero, .succ .zero], indices := [] }
      , { name := iNm.appendStr "ident"
        , fields := [.const v3NameMiniSourceInfo [], .const v3NameMiniString []
            , .const v3NameMiniName [], .const v3NameMiniPreresolved []]
        , fieldSorts := [.succ .zero, .succ .zero, .succ .zero, .succ .zero]
        , indices := [] } ] }

@[expose] def v3SyntaxFamilyRawDecl (iNm containerNm : VName) : VInductDecl :=
  { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
  , types := [v3SyntaxFamilyType iNm (v3ContainerApp containerNm .zero (.const iNm []))] }

@[expose] def v3MiniSyntaxRawDecl : VInductDecl :=
  v3SyntaxFamilyRawDecl v3NameMiniSyntax v3NameArray
@[expose] def v3MiniSyntaxAuxDecl : VInductDecl := v3ElimNestedDecl v3MiniSyntaxRawDecl vNameList
  v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero true false
@[expose] def v3MiniLkSyntaxRawDecl : VInductDecl :=
  v3SyntaxFamilyRawDecl v3NameMiniLkSyntax vNameList
@[expose] def v3MiniLkSyntaxAuxDecl : VInductDecl := v3ElimNestedDecl v3MiniLkSyntaxRawDecl
  vNameList v3NameArray v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero false true

theorem v3SyntaxFamily_nestedWFB {bud : VBudget} {env : Spec.VEnv}
    {iNm containerNm listAuxNm arrayAuxNm : VName} {useArray useList : Bool}
    (hCont : (containerNm = v3NameArray ∧ useArray = true) ∨
      (containerNm = vNameList ∧ (useList || useArray) = true))
    (hFresh : ∀ nm ∈ (v3ElimNestedDecl (v3SyntaxFamilyRawDecl iNm containerNm) vNameList
      v3NameArray listAuxNm arrayAuxNm .zero useArray useList).allDeclaredNames,
      env.constants nm = none)
    (hNd : (v3ElimNestedDecl (v3SyntaxFamilyRawDecl iNm containerNm) vNameList
      v3NameArray listAuxNm arrayAuxNm .zero useArray useList).allDeclaredNames.Nodup)
    (hSynth : (v3ElimNestedDecl (v3SyntaxFamilyRawDecl iNm containerNm) vNameList
      v3NameArray listAuxNm arrayAuxNm .zero useArray useList).SynthClosed)
    (hTags : ∃ ti ta tl, 10 ≤ ti ∧ 10 ≤ ta ∧ 10 ≤ tl ∧
      v3NameRoot iNm = .num .anonymous ti ∧ v3NameRoot arrayAuxNm = .num .anonymous ta ∧
      v3NameRoot listAuxNm = .num .anonymous tl)
    (hLkSI : env.constants v3NameMiniSourceInfo = some ⟨0, .sort (.succ .zero)⟩)
    (hLkNm : env.constants v3NameMiniName = some ⟨0, .sort (.succ .zero)⟩)
    (hLkStr : env.constants v3NameMiniString = some ⟨0, .sort (.succ .zero)⟩)
    (hLkPre : env.constants v3NameMiniPreresolved = some ⟨0, .sort (.succ .zero)⟩)
    (hOkSI : bud.okConst v3NameMiniSourceInfo []) (hOkNm : bud.okConst v3NameMiniName [])
    (hOkStr : bud.okConst v3NameMiniString []) (hOkPre : bud.okConst v3NameMiniPreresolved []) :
    v3NestedIndWFB (fun k => k ≤ 8) bud env (v3SyntaxFamilyRawDecl iNm containerNm)
      (fun _ => True) vNameList v3NameArray listAuxNm arrayAuxNm .zero useArray useList := by
  let raw := v3SyntaxFamilyRawDecl iNm containerNm
  obtain ⟨ti, ta, tl, hti, hta, htl, hri, hra, hrl⟩ := hTags
  have hNeNum : ∀ {a b : VName} {n1 n2 : Nat},
      v3NameRoot a = .num .anonymous n1 → v3NameRoot b = .num .anonymous n2 →
      n1 ≠ n2 → a ≠ b := fun h1 h2 hn he => by
    have := congrArg v3NameRoot he; rw [h1, h2] at this; injection this with _ h; exact hn h
  have hRawLe : env.LE (raw.addIndTypes env) :=
    v3AddIndTypes_env_le (fun nm hm => hFresh nm (by
      simp only [raw, v3SyntaxFamilyRawDecl, v3SyntaxFamilyType, VInductDecl.indNames,
        List.map_cons, List.map_nil, List.mem_singleton] at hm; subst hm
      simp [v3ElimNestedDecl, v3SyntaxFamilyRawDecl, v3SyntaxFamilyType,
        VInductDecl.allDeclaredNames, v3ElimType]))
  have hConstOk : ∀ (cNm : VName) (tc fi : Nat) (Γ : List VExpr),
      tc < 10 → v3NameRoot cNm = .num .anonymous tc →
      env.constants cNm = some ⟨0, .sort (.succ .zero)⟩ → bud.okConst cNm [] →
      v3NestedFieldOk (fun k => k ≤ 8) bud env raw (fun _ => True)
        iNm vNameList v3NameArray listAuxNm arrayAuxNm .zero useArray useList
        fi Γ (.const cNm []) (.succ .zero) := fun cNm tc fi Γ htc hrc hLk hOk => by
    have h1 := hNeNum hri hrc (by omega)
    have h2 := hNeNum hra hrc (by omega); have h3 := hNeNum hrl hrc (by omega)
    exact ⟨trivial, Or.inl (fun _ => Nat.le_refl _), fun _ _ _ => by simp [VLevel.eval],
      Or.inl ⟨Or.inl (by simp [VInductDecl.hasIndOcc, VExpr.hasConst, raw, v3SyntaxFamilyRawDecl,
          v3SyntaxFamilyType, VInductDecl.indNames, Ne.symm h1]),
        (by unfold v3ElimField v3ContainerApp; simp),
        (by simp [VExpr.hasConst, beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3)]),
        VEnv.HasType.const (U := 0) (Γ := Γ) (ls := []) (hRawLe.1 _ _ hLk) rfl
          (fun _ h => by cases h),
        fun _ _ _ => IsDefEqB.constDF (U := 0) (Γ := Γ) (ls1 := []) (ls2 := []) (hRawLe.1 _ _ hLk)
          rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) (VLevel.listEquiv_refl _)
          (by simp only [addIndTypesBudget, raw, v3SyntaxFamilyRawDecl, v3SyntaxFamilyType,
                VInductDecl.indNames, List.map_cons, List.map_nil, List.contains_eq_mem,
                List.mem_singleton, decide_eq_true_eq]; rw [ite_eq_right (Ne.symm h1)]; exact hOk)⟩⟩
  refine ⟨v3SyntaxFamilyType iNm (v3ContainerApp containerNm .zero (.const iNm [])), rfl, rfl, rfl,
    rfl, trivial, VName.mkStr1_ne_of_ne (by decide), hNd, hFresh,
    fun _ _ _ => by simp [v3SyntaxFamilyRawDecl, VLevel.eval], fun c hc => ?_, hSynth⟩
  simp only [v3SyntaxFamilyType, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨rfl, trivial⟩
  · refine ⟨rfl, hConstOk _ 1 0 _ (by omega) rfl hLkSI hOkSI,
      hConstOk _ 2 1 _ (by omega) rfl hLkNm hOkNm,
      ⟨trivial, Or.inl (fun _ => Nat.le_refl _), fun _ _ _ => by simp [VLevel.eval], ?_⟩, trivial⟩
    rcases hCont with ⟨rfl, hA⟩ | ⟨rfl, hLA⟩
    · exact Or.inr (Or.inr ⟨hA, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨hLA, rfl, rfl⟩)
  · exact ⟨rfl, hConstOk _ 1 0 _ (by omega) rfl hLkSI hOkSI,
      hConstOk _ 3 1 _ (by omega) rfl hLkStr hOkStr, trivial⟩
  · exact ⟨rfl, hConstOk _ 1 0 _ (by omega) rfl hLkSI hOkSI,
      hConstOk _ 3 1 _ (by omega) rfl hLkStr hOkStr,
      hConstOk _ 2 2 _ (by omega) rfl hLkNm hOkNm,
      hConstOk _ 4 3 _ (by omega) rfl hLkPre hOkPre, trivial⟩

theorem v3BaseEnv_const_none_of_tag_ge10 {nm : VName} {tag : Nat}
    (hr : v3NameRoot nm = .num .anonymous tag) (ht : 10 ≤ tag) : v3BaseEnv.constants nm = none := by
  have hNotF := v3NotMem_of_root (nm := nm) (l := canonFalseDecl.allDeclaredNames) fun x hx => by
    simp [VInductDecl.allDeclaredNames, canonFalseDecl] at hx; rw [hr]
    rcases hx with rfl | rfl <;> (intro h; cases h)
  have hNotP := v3NotMem_of_root (nm := nm) (l := v3PayloadsDecl.allDeclaredNames) fun x hx => by
    simp only [VInductDecl.allDeclaredNames, v3PayloadsDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hx; rw [hr]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro h; injection h with _ hn; omega)
  exact v3AddInduct_const_none_of_not_mem (v3AddInduct_const_none_of_not_mem rfl hNotF) hNotP

/-- Exact eliminated 3-type normal form of `v3MiniSyntaxAuxDecl`. -/
theorem v3MiniSyntaxAuxDecl_nf : v3MiniSyntaxAuxDecl =
    { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
    , types := [v3SyntaxFamilyType v3NameMiniSyntax (.const v3NameMiniSyntaxArrAux [])
        , v3ArrayAuxType v3MiniSyntaxRawDecl v3NameMiniSyntaxArrAux v3NameMiniSyntaxListAux
        , v3ListAuxType v3MiniSyntaxRawDecl v3NameMiniSyntax v3NameMiniSyntaxListAux] } := by
  have hEqC : ∀ (nm : VName),
      (VExpr.const nm [] == VExpr.app (.const v3NameArray [.zero]) (.const v3NameMiniSyntax [])) =
        false ∧
      (VExpr.const nm [] == VExpr.app (.const vNameList [.zero]) (.const v3NameMiniSyntax [])) =
        false := fun _ => ⟨by simp, by simp⟩
  dsimp only [v3MiniSyntaxAuxDecl, v3ElimNestedDecl, v3MiniSyntaxRawDecl, v3SyntaxFamilyRawDecl,
    v3SyntaxFamilyType, v3ElimType, v3ElimFields, v3ElimField, v3ContainerApp, v3IndApp,
    VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.bvars, VExpr.apps,
    List.map, List.length, List.foldl]
  simp only [List.range_zero, List.map_nil,
    (hEqC v3NameMiniSourceInfo).1, (hEqC v3NameMiniSourceInfo).2,
    (hEqC v3NameMiniName).1, (hEqC v3NameMiniName).2,
    (hEqC v3NameMiniString).1, (hEqC v3NameMiniString).2,
    (hEqC v3NameMiniPreresolved).1, (hEqC v3NameMiniPreresolved).2,
    beq_self_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte]; rfl

/-- Exact eliminated 2-type normal form of `v3MiniLkSyntaxAuxDecl`. -/
theorem v3MiniLkSyntaxAuxDecl_nf : v3MiniLkSyntaxAuxDecl =
    { uvars := 0, params := [], level := .succ .zero, largeElim := true, isK := false
    , types := [v3SyntaxFamilyType v3NameMiniLkSyntax (.const v3NameMiniLkSyntaxListAux [])
        , v3ListAuxType v3MiniLkSyntaxRawDecl v3NameMiniLkSyntax v3NameMiniLkSyntaxListAux] } := by
  have hEqC : ∀ (nm : VName),
      (VExpr.const nm [] == VExpr.app (.const vNameList [.zero]) (.const v3NameMiniLkSyntax [])) =
        false := fun _ => by simp
  dsimp only [v3MiniLkSyntaxAuxDecl, v3ElimNestedDecl, v3MiniLkSyntaxRawDecl, v3SyntaxFamilyRawDecl,
    v3SyntaxFamilyType, v3ElimType, v3ElimFields, v3ElimField, v3ContainerApp, v3IndApp,
    VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.bvars, VExpr.apps,
    List.map, List.length, List.foldl]
  simp only [List.range_zero, List.map_nil, hEqC v3NameMiniSourceInfo, hEqC v3NameMiniName,
    hEqC v3NameMiniString, hEqC v3NameMiniPreresolved, beq_self_eq_true, Bool.and_true,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Shared `0`-hyp soundness closure for any `v3SyntaxFamilyRawDecl` over `v3BaseEnv`. -/
private theorem v3SyntaxFamily_zero_hyp {iNm containerNm listAuxNm arrayAuxNm : VName}
    {useArray useList : Bool}
    (hCont : (containerNm = v3NameArray ∧ useArray = true) ∨
      (containerNm = vNameList ∧ (useList || useArray) = true))
    (hRoots : ∀ nm ∈ (v3ElimNestedDecl (v3SyntaxFamilyRawDecl iNm containerNm) vNameList
      v3NameArray listAuxNm arrayAuxNm .zero useArray useList).allDeclaredNames,
      ∃ tag, 10 ≤ tag ∧ v3NameRoot nm = .num .anonymous tag)
    (hNd : (v3ElimNestedDecl (v3SyntaxFamilyRawDecl iNm containerNm) vNameList
      v3NameArray listAuxNm arrayAuxNm .zero useArray useList).allDeclaredNames.Nodup)
    (hSynth : (v3ElimNestedDecl (v3SyntaxFamilyRawDecl iNm containerNm) vNameList
      v3NameArray listAuxNm arrayAuxNm .zero useArray useList).SynthClosed)
    (hTags : ∃ ti ta tl, 10 ≤ ti ∧ 10 ≤ ta ∧ 10 ≤ tl ∧
      v3NameRoot iNm = .num .anonymous ti ∧ v3NameRoot arrayAuxNm = .num .anonymous ta ∧
      v3NameRoot listAuxNm = .num .anonymous tl) :
    let declAux := v3ElimNestedDecl (v3SyntaxFamilyRawDecl iNm containerNm) vNameList
      v3NameArray listAuxNm arrayAuxNm .zero useArray useList
    ∃ ocS,
      let budS := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud declAux (fun _ => True)
      let envS := declAux.addInduct v3BaseEnv
      InductWFB (fun k => k ≤ 8) v3BaseBud v3BaseEnv declAux (fun _ => True) ∧
      WFStd3CastB (fun k => k ≤ 8) budS budS envS ocS ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 budS envS M ∧ DefEqSubtermOk boundedHierarchy8 budS envS M ∧
        HasAllStdHooks boundedHierarchy8 envS M ∧ DefEqSemHasType boundedHierarchy8 budS envS M ∧
        OneCtorProjSem boundedHierarchy8 budS envS M ocS) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budS envS ocS 0 (fun _ => 0) [] t
        (.const stdFalseName []) := by
  obtain ⟨_, hwfB, hF, hSI, hNm, hStr, hPre, hOkSI, hOkNm, hOkStr, hOkPre⟩ := v3BaseEnv_wfStd3CastB
  have hNested := v3SyntaxFamily_nestedWFB hCont
    (fun nm hm => by obtain ⟨_, ht, hr⟩ := hRoots nm hm
                     exact v3BaseEnv_const_none_of_tag_ge10 hr ht)
    hNd hSynth hTags hSI hNm hStr hPre hOkSI hOkNm hOkStr hOkPre
  exact ⟨_, v3ElimNestedDecl_wfStd3CastB_model_and_consistent hwfB hNested
    (v3RespectsStdHooks_of_numRoot fun nm hm => by obtain ⟨t, _, hr⟩ := hRoots nm hm; exact ⟨t, hr⟩)
    hF⟩

/-- **`0`-Hyp (`isForall = false`) Witness for `Array`-Nested `MiniSyntax`** (`Lean.Syntax`). -/
theorem v3MiniSyntax_wfStd3CastB_and_consistent_zero_hyp :
    v3MiniSyntaxAuxDecl.types.length = 3 ∧
    (∃ ocS,
      let budS := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v3MiniSyntaxAuxDecl
        (fun _ => True)
      let envS := v3MiniSyntaxAuxDecl.addInduct v3BaseEnv
      InductWFB (fun k => k ≤ 8) v3BaseBud v3BaseEnv v3MiniSyntaxAuxDecl (fun _ => True) ∧
      WFStd3CastB (fun k => k ≤ 8) budS budS envS ocS ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 budS envS M ∧ DefEqSubtermOk boundedHierarchy8 budS envS M ∧
        HasAllStdHooks boundedHierarchy8 envS M ∧ DefEqSemHasType boundedHierarchy8 budS envS M ∧
        OneCtorProjSem boundedHierarchy8 budS envS M ocS) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budS envS ocS 0 (fun _ => 0) [] t
        (.const stdFalseName [])) := by
  refine ⟨by rw [v3MiniSyntaxAuxDecl_nf]; rfl,
    v3SyntaxFamily_zero_hyp (Or.inl ⟨rfl, rfl⟩) ?_ ?_
      (by change v3MiniSyntaxAuxDecl.SynthClosed; rw [v3MiniSyntaxAuxDecl_nf]
          exact VInductDecl.synthClosed_of_bool (by decide))
      ⟨10, 11, 12, by decide, by decide, by decide, rfl, rfl, rfl⟩⟩
  · intro nm hm; change nm ∈ v3MiniSyntaxAuxDecl.allDeclaredNames at hm
    rw [v3MiniSyntaxAuxDecl_nf] at hm
    simp only [VInductDecl.allDeclaredNames, v3SyntaxFamilyType, v3ArrayAuxType, v3ListAuxType,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, by decide, rfl⟩
  · change v3MiniSyntaxAuxDecl.allDeclaredNames.Nodup; rw [v3MiniSyntaxAuxDecl_nf]
    refine v3AllDeclaredNames_nodup_of_tags (by decide) (fun it hit => ?_) (fun it hit _ => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl
      · exact ⟨["missing", "node", "atom", "ident"], rfl, by decide⟩
      · exact ⟨["mk"], rfl, by decide⟩
      · exact ⟨["nil", "cons"], rfl, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl <;> rfl

/-- **`0`-Hyp (`isForall = false`) Witness for `List`-Nested `MiniLkSyntax`** (`LkSyntax`). -/
theorem v3MiniLkSyntax_wfStd3CastB_and_consistent_zero_hyp :
    v3MiniLkSyntaxAuxDecl.types.length = 2 ∧
    (∃ ocL,
      let budL := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v3MiniLkSyntaxAuxDecl
        (fun _ => True)
      let envL := v3MiniLkSyntaxAuxDecl.addInduct v3BaseEnv
      InductWFB (fun k => k ≤ 8) v3BaseBud v3BaseEnv v3MiniLkSyntaxAuxDecl (fun _ => True) ∧
      WFStd3CastB (fun k => k ≤ 8) budL budL envL ocL ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 budL envL M ∧ DefEqSubtermOk boundedHierarchy8 budL envL M ∧
        HasAllStdHooks boundedHierarchy8 envL M ∧ DefEqSemHasType boundedHierarchy8 budL envL M ∧
        OneCtorProjSem boundedHierarchy8 budL envL M ocL) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budL envL ocL 0 (fun _ => 0) [] t
        (.const stdFalseName [])) := by
  refine ⟨by rw [v3MiniLkSyntaxAuxDecl_nf]; rfl,
    v3SyntaxFamily_zero_hyp (Or.inr ⟨rfl, rfl⟩) ?_ ?_
      (by change v3MiniLkSyntaxAuxDecl.SynthClosed; rw [v3MiniLkSyntaxAuxDecl_nf]
          exact VInductDecl.synthClosed_of_bool (by decide))
      ⟨20, 21, 22, by decide, by decide, by decide, rfl, rfl, rfl⟩⟩
  · intro nm hm; change nm ∈ v3MiniLkSyntaxAuxDecl.allDeclaredNames at hm
    rw [v3MiniLkSyntaxAuxDecl_nf] at hm
    simp only [VInductDecl.allDeclaredNames, v3SyntaxFamilyType, v3ListAuxType, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, by decide, rfl⟩
  · change v3MiniLkSyntaxAuxDecl.allDeclaredNames.Nodup; rw [v3MiniLkSyntaxAuxDecl_nf]
    refine v3AllDeclaredNames_nodup_of_tags (by decide) (fun it hit => ?_) (fun it hit _ => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact ⟨["missing", "node", "atom", "ident"], rfl, by decide⟩
      · exact ⟨["nil", "cons"], rfl, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl

end

/-! ## 6. Direct `#assert_std3` Guards (100% Public Coverage) -/

#assert_std3 v3NameArray
#assert_std3 v3NameArrayMk
#assert_std3 v3ListIndDecl
#assert_std3 v3ArrayIndDecl
#assert_std3 v3IndApp
#assert_std3 v3ContainerApp
#assert_std3 v3ListAuxType
#assert_std3 v3ArrayAuxType
#assert_std3 v3ElimField
#assert_std3 v3ElimFields
#assert_std3 v3ElimType
#assert_std3 v3ElimNestedDecl
#assert_std3 v3RestoreExpr
#assert_std3 v3RestoreCtorName
#assert_std3 v3RestoreRecName
#assert_std3 v3RestoreExpr_elimField_id
#assert_std3 v3NestedFieldOk
#assert_std3 v3NestedFieldsOk
#assert_std3 v3NestedIndWFB
#assert_std3 v3ElimNestedDecl_inductWFB
#assert_std3 v3ElimNestedDecl_wfStd3CastB_model_and_consistent
#assert_std3 v3TagName
#assert_std3 v3NameMiniSourceInfo
#assert_std3 v3NameMiniName
#assert_std3 v3NameMiniString
#assert_std3 v3NameMiniPreresolved
#assert_std3 v3PayloadsDecl
#assert_std3 v3BaseEnv
#assert_std3 v3BaseBud
#assert_std3 v3NameRoot
#assert_std3 v3AddInduct_const_none_of_not_mem
#assert_std3 v3AddInductBudget_okConst_pres
#assert_std3 v3RespectsStdHooks_of_root
#assert_std3 v3Ne_appendStr
#assert_std3 v3NotMem_of_root
#assert_std3 v3RespectsStdHooks_of_numRoot
#assert_std3 v3AllDeclaredNames_nodup_of_tags
#assert_std3 v3BaseEnv_wfStd3CastB
#assert_std3 v3NameMiniSyntax
#assert_std3 v3NameMiniSyntaxArrAux
#assert_std3 v3NameMiniSyntaxListAux
#assert_std3 v3NameMiniLkSyntax
#assert_std3 v3NameMiniLkSyntaxArrAux
#assert_std3 v3NameMiniLkSyntaxListAux
#assert_std3 v3SyntaxFamilyType
#assert_std3 v3SyntaxFamilyRawDecl
#assert_std3 v3MiniSyntaxRawDecl
#assert_std3 v3MiniSyntaxAuxDecl
#assert_std3 v3MiniLkSyntaxRawDecl
#assert_std3 v3MiniLkSyntaxAuxDecl
#assert_std3 v3SyntaxFamily_nestedWFB
#assert_std3 v3BaseEnv_const_none_of_tag_ge10
#assert_std3 v3MiniSyntaxAuxDecl_nf
#assert_std3 v3MiniLkSyntaxAuxDecl_nf
#assert_std3 v3MiniSyntax_wfStd3CastB_and_consistent_zero_hyp
#assert_std3 v3MiniLkSyntax_wfStd3CastB_and_consistent_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem
