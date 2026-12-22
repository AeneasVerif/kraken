/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-3 Nested-Inductive `0`-Hyp Witness & `SimpleInductV3` C++0 Hook Specification

Standalone, arch-free, zero-open-structure witness companion to `UnivV3NestedIndSem.lean`:
1. **Exact `SimpleInductV3` C++0 check & translation hook specification** (`v3HookFieldKind`,
   `v3HookNeedsArray`, `v3HookNeedsList`, `v3HookAuxTypeCount`, `v3HookTranslateDecl`,
   `v3HookAcceptSpec`, `v3Hook_sound_wfStd3CastB_model_consistent_and_restore`): specifies the
   minimal Phase-2 upgrade to `SimpleInductV2.lean`'s `lk_v2_ind_check_positivity` (line 574)
   and `lk_v2_add_inductive` needed to close the ONLY `2` nested inductives in the entire
   2,350-decl Kissat/Bitblast/SingleFile stack (`Lean.Syntax` and `LkSyntax`), proving a bounded
   `nmut ≤ 3` mutual array (`[I']`, `[I', ListAux]`, or `[I', ArrayAux, ListAux]`) suffices with
   full `WFStd3CastB` + `SemHierarchy` `EnvModel` + `Sort 0..8` consistency + exact restoration
   round-trip (`v3RestoreExpr ∘ v3ElimField = id`).
2. **Concrete combined `MiniSyntax + MiniLkSyntax` environment** (`v3CombinedSyntaxEnv`):
   proves BOTH `Array`-nested `MiniSyntax` (`Lean.Syntax` shape) AND `List`-nested `MiniLkSyntax`
   (`LkSyntax` shape) coexist simultaneously in a single `WFStd3CastB (fun k => k ≤ 8)` env with
   `SemHierarchy` `EnvModel` and unconditional `Sort 0..8` consistency.
3. **Compile-time `isForall = false` master `0`-hyp witness** (`nv_univV3NestedInd_zero_hyp`),
   `0` ISA imports `#eval` guard, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`,
   `100%` direct `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

/-! ## 0. Zero-ISA Import Guard -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.X86" ||
    s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV3NestedIndWitness: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWitness

open LeanQbe.T.Examples.LeanKernel LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem

public section

/-! ## 1. Exact `SimpleInductV3` C++0 Check & Translation Hook Specification

At `SimpleInductV2.lean:574` (`lk_v2_ind_check_positivity`), Phase-1 rejects ANY constructor field
`F` that mentions the inductive `I` inside an outer application (nested occurrence).

To upgrade `SimpleInductV2` → `SimpleInductV3` and close BOTH `Lean.Syntax` (`Array`-nested) and
`LkSyntax` (`List`-nested) — the ONLY `2` nested inductives across all 2,350 Kissat/Bitblast/
SingleFile declarations — the C++0 checker needs ONLY the following bounded `nmut ≤ 3` hook:

1. **Field classifier (`v3HookFieldKind`)** inside `lk_v3_ind_check_positivity`:
   - `2` if `F == Array.{containerLvl} (I u0..u_{m-1})` (positive `Array`-nested occurrence);
   - `1` if `F == List.{containerLvl} (I u0..u_{m-1})` (positive `List`-nested occurrence);
   - `0` otherwise (dispatched unchanged to Phase-1 strict positivity & non-nestedness check).
2. **Pre-pass flags (`v3HookNeedsArray`, `v3HookNeedsList`)**:
   - scan all constructor fields of the single inductive type `I`;
   - if neither flag is set, run Phase-1 (`nmut = 1`) unchanged;
   - if `useArray = true`, allocate `nmut = 3` mutual slots `[I', I._nested_Array, I._nested_List]`;
   - else (`useList = true`), allocate `nmut = 2` mutual slots `[I', I._nested_List]`.
3. **Elimination (`v3HookTranslateDecl`)**:
   - replace every kind-`2` field with `I._nested_Array u0..u_{m-1}` and every kind-`1` field
     with `I._nested_List u0..u_{m-1}`;
   - synthesize auxiliary ctors `ArrayAux.mk (toList : ListAux)` and
     `ListAux.nil | ListAux.cons (head : I') (tail : ListAux)`.
4. **Mutual check (`nmut ≤ 3`)**:
   - run the bounded mutual inductive checker (identical to `VInductDecl.WF` / `InductWFB`) on the
     translated `≤ 3`-type `VInductDecl`.
5. **Restoration (`v3RestoreExpr`, `v3RestoreCtorName`, `v3RestoreRecName`)**:
   - rewrite `I._nested_Array` back to `Array.{containerLvl} I` and `I._nested_List` back to
     `List.{containerLvl} I` in the generated recursor types and iota-reduction rules;
   - map auxiliary ctor names (`ArrayAux.mk ↦ Array.mk`, `ListAux.nil ↦ List.nil`,
     `ListAux.cons ↦ List.cons`) and emit recursors `I.rec`, `I.rec_1`, `I.rec_2`.
-/

/-- Exact field classifier for `SimpleInductV3`'s `lk_v3_ind_check_positivity` hook:
`2` = positive `Array`-nested, `1` = positive `List`-nested, `0` = ordinary Phase-1 field. -/
@[expose] def v3HookFieldKind (rawDecl : VInductDecl) (iNm listNm arrayNm : VName)
    (containerLvl : VLevel) (depth : Nat) (F : VExpr) : Nat :=
  let iApp := v3IndApp rawDecl iNm depth
  if F == v3ContainerApp arrayNm containerLvl iApp then 2
  else if F == v3ContainerApp listNm containerLvl iApp then 1
  else 0

/-- Scans constructor fields at increasing binder depth for a specific hook kind (`1` or `2`). -/
@[expose] def v3HookFieldsHaveKind (rawDecl : VInductDecl) (iNm listNm arrayNm : VName)
    (containerLvl : VLevel) (target : Nat) (depth : Nat) : List VExpr → Bool
  | [] => false
  | F :: rest =>
    (v3HookFieldKind rawDecl iNm listNm arrayNm containerLvl depth F == target) ||
      v3HookFieldsHaveKind rawDecl iNm listNm arrayNm containerLvl target (depth + 1) rest

/-- Pre-pass scan: returns `true` iff any constructor field of `rawDecl` is `Array`-nested. -/
@[expose] def v3HookNeedsArray (rawDecl : VInductDecl) (listNm arrayNm : VName)
    (containerLvl : VLevel) : Bool :=
  match rawDecl.types with
  | [it] => it.ctors.any fun c =>
      v3HookFieldsHaveKind rawDecl it.name listNm arrayNm containerLvl 2 0 c.fields
  | _ => false

/-- Pre-pass scan: returns `true` iff any constructor field of `rawDecl` is `List`-nested. -/
@[expose] def v3HookNeedsList (rawDecl : VInductDecl) (listNm arrayNm : VName)
    (containerLvl : VLevel) : Bool :=
  match rawDecl.types with
  | [it] => it.ctors.any fun c =>
      v3HookFieldsHaveKind rawDecl it.name listNm arrayNm containerLvl 1 0 c.fields
  | _ => false

/-- Exact bounded mutual type count (`nmut ≤ 3`) required in `SimpleInductV3`'s C++0 state. -/
@[expose] def v3HookAuxTypeCount (useArray useList : Bool) : Nat :=
  if useArray then 3 else if useList then 2 else 1

/-- Canonical `SimpleInductV3` translation hook: auto-detects `useArray` / `useList` and invokes
`v3ElimNestedDecl`. -/
@[expose] def v3HookTranslateDecl (rawDecl : VInductDecl)
    (listNm arrayNm listAuxNm arrayAuxNm : VName) (containerLvl : VLevel) : VInductDecl :=
  let useArray := v3HookNeedsArray rawDecl listNm arrayNm containerLvl
  let useList := v3HookNeedsList rawDecl listNm arrayNm containerLvl
  v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList

/-- Exact semantic acceptance contract for `SimpleInductV3`'s Phase-2 `List`/`Array`-nested hook
over a `Sort 0..8` bounded `WFStd3CastB` environment. -/
@[expose] def v3HookAcceptSpec (budSub : VBudget) (env : Spec.VEnv)
    (rawDecl : VInductDecl) (okInd : List Nat → Prop)
    (listNm arrayNm listAuxNm arrayAuxNm : VName) (containerLvl : VLevel) : Prop :=
  let useArray := v3HookNeedsArray rawDecl listNm arrayNm containerLvl
  let useList := v3HookNeedsList rawDecl listNm arrayNm containerLvl
  v3NestedIndWFB (fun k => k ≤ 8) budSub env rawDecl okInd listNm arrayNm listAuxNm arrayAuxNm
    containerLvl useArray useList ∧
  RespectsStdHooks (.induct
    (v3HookTranslateDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl)) ∧
  env.constants stdFalseName = some ⟨0, .sort .zero⟩

/-- Bounded mutual arity theorem: `SimpleInductV3` NEVER needs more than `3` mutual types
(`1` non-nested, `2` `List`-nested, `3` `Array`-nested). -/
theorem v3Hook_translate_typeCount (rawDecl : VInductDecl) (it : VInductType)
    (listNm arrayNm listAuxNm arrayAuxNm : VName) (containerLvl : VLevel)
    (hSingle : rawDecl.types = [it]) :
    let useArray := v3HookNeedsArray rawDecl listNm arrayNm containerLvl
    let useList := v3HookNeedsList rawDecl listNm arrayNm containerLvl
    let declAux := v3HookTranslateDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl
    declAux.types.length = v3HookAuxTypeCount useArray useList ∧ declAux.types.length ≤ 3 := by
  dsimp only [v3HookTranslateDecl, v3ElimNestedDecl, v3HookAuxTypeCount]
  rw [hSingle]
  cases v3HookNeedsArray rawDecl listNm arrayNm containerLvl <;>
    cases v3HookNeedsList rawDecl listNm arrayNm containerLvl <;> simp

/-- **Master `SimpleInductV3` Hook Soundness & Restoration Theorem**:
ANY raw inductive accepted by `v3HookAcceptSpec` over a `WFStd3CastB (fun k => k ≤ 8)` env:
1. translates to a bounded `≤ 3`-type mutual `VInductDecl` satisfying `InductWFB`, `WFStd3CastB`,
   all 5 `SemHierarchy` `EnvModel` invariants, and `Sort 0..8` consistency;
2. round-trips every non-auxiliary field identically under `v3RestoreExpr ∘ v3ElimField`;
3. restores auxiliary ctor names (`Array.mk`, `List.nil`, `List.cons`) and recursor names
   (`I.rec`, `I.rec_1`, `I.rec_2`). -/
theorem v3Hook_sound_wfStd3CastB_model_consistent_and_restore
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {rawDecl : VInductDecl} {okInd : List Nat → Prop}
    {listNm arrayNm listAuxNm arrayAuxNm : VName} {containerLvl : VLevel}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hSpec : v3HookAcceptSpec budSub env rawDecl okInd listNm arrayNm listAuxNm arrayAuxNm
      containerLvl)
    (hNeAux : arrayAuxNm ≠ listAuxNm) :
    let useArray := v3HookNeedsArray rawDecl listNm arrayNm containerLvl
    let useList := v3HookNeedsList rawDecl listNm arrayNm containerLvl
    let declAux := v3HookTranslateDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub declAux okInd
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud declAux okInd
    let env' := declAux.addInduct env
    declAux.types.length = v3HookAuxTypeCount useArray useList ∧ declAux.types.length ≤ 3 ∧
    InductWFB (fun k => k ≤ 8) budSub env declAux okInd ∧
    (∃ oc',
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 bud' env' M ∧ DefEqSubtermOk boundedHierarchy8 budSub' env' M ∧
        HasAllStdHooks boundedHierarchy8 env' M ∧ DefEqSemHasType boundedHierarchy8 bud' env' M ∧
        OneCtorProjSem boundedHierarchy8 bud' env' M oc') ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
    (∀ (iNm : VName) (depth : Nat) (F : VExpr),
      F.hasConst (fun n => n == arrayAuxNm || n == listAuxNm) = false →
      v3RestoreExpr rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList
        (v3ElimField rawDecl iNm listNm arrayNm listAuxNm arrayAuxNm containerLvl
          useArray useList depth F) = F) ∧
    (v3RestoreCtorName listNm arrayNm listAuxNm arrayAuxNm (arrayAuxNm.appendStr "mk") =
        arrayNm.appendStr "mk" ∧
      v3RestoreCtorName listNm arrayNm listAuxNm arrayAuxNm (listAuxNm.appendStr "nil") =
        listNm.appendStr "nil" ∧
      v3RestoreCtorName listNm arrayNm listAuxNm arrayAuxNm (listAuxNm.appendStr "cons") =
        listNm.appendStr "cons") ∧
    (∀ iNm, v3RestoreRecName iNm 0 = iNm.mkRec ∧
      v3RestoreRecName iNm 1 = iNm.appendStr "rec_1" ∧
      v3RestoreRecName iNm 2 = iNm.appendStr "rec_2") := by
  obtain ⟨hNested, hStd, hFalse⟩ := hSpec
  have ⟨it, hSingle, hParams, _⟩ := hNested
  have hCnt := v3Hook_translate_typeCount rawDecl it listNm arrayNm listAuxNm arrayAuxNm
    containerLvl hSingle
  have hSound := v3ElimNestedDecl_wfStd3CastB_model_and_consistent hwf hNested hStd hFalse
  have hMkNeNil : listAuxNm.appendStr "nil" ≠ arrayAuxNm.appendStr "mk" := fun h => by
    simp only [VName.appendStr] at h; injection h with hp _; exact hNeAux hp.symm
  have hMkNeCons : listAuxNm.appendStr "cons" ≠ arrayAuxNm.appendStr "mk" := fun h => by
    simp only [VName.appendStr] at h; injection h with hp _; exact hNeAux hp.symm
  have hConsNeNil : listAuxNm.appendStr "cons" ≠ listAuxNm.appendStr "nil" :=
    VName.appendStr_ne_of_ne (by decide)
  exact ⟨hCnt.1, hCnt.2, hSound.1, ⟨_, hSound.2⟩,
    fun iNm depth F hno => v3RestoreExpr_elimField_id rawDecl iNm listNm arrayNm listAuxNm
      arrayAuxNm containerLvl _ _ hParams hNeAux depth F hno,
    ⟨by simp [v3RestoreCtorName],
     by simp [v3RestoreCtorName, beq_false_of_ne hMkNeNil],
     by simp [v3RestoreCtorName, beq_false_of_ne hMkNeCons, beq_false_of_ne hConsNeNil]⟩,
    fun _ => ⟨rfl, rfl, rfl⟩⟩

/-! ## 2. Concrete Hook Verification & Combined `MiniSyntax + MiniLkSyntax` Env -/

private theorem v3NameArray_ne_list : v3NameArray ≠ vNameList :=
  VName.mkStr1_ne_of_ne (by decide)

private theorem v3MiniSyntax_const_ne_app (nm : VName) :
    (VExpr.const nm [] == VExpr.app (.const v3NameArray [.zero]) (.const v3NameMiniSyntax [])) =
      false ∧
    (VExpr.const nm [] == VExpr.app (.const vNameList [.zero]) (.const v3NameMiniSyntax [])) =
      false := ⟨by simp, by simp⟩

private theorem v3MiniLkSyntax_const_ne_app (nm : VName) :
    (VExpr.const nm [] == VExpr.app (.const v3NameArray [.zero]) (.const v3NameMiniLkSyntax [])) =
      false ∧
    (VExpr.const nm [] == VExpr.app (.const vNameList [.zero]) (.const v3NameMiniLkSyntax [])) =
      false := ⟨by simp, by simp⟩

/-- Concrete `0`-hyp hook detection, translation, and full per-field restoration proof for
`Array`-nested `MiniSyntax` (`Lean.Syntax` shape). -/
theorem v3MiniSyntax_hook_detect_and_restore :
    v3HookNeedsArray v3MiniSyntaxRawDecl vNameList v3NameArray .zero = true ∧
    v3HookNeedsList v3MiniSyntaxRawDecl vNameList v3NameArray .zero = false ∧
    v3HookTranslateDecl v3MiniSyntaxRawDecl vNameList v3NameArray
      v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero = v3MiniSyntaxAuxDecl ∧
    (∀ (F : VExpr),
      F ∈ [VExpr.const v3NameMiniSourceInfo [], VExpr.const v3NameMiniName [],
        v3ContainerApp v3NameArray .zero (.const v3NameMiniSyntax []),
        VExpr.const v3NameMiniString [], VExpr.const v3NameMiniPreresolved []] →
      v3RestoreExpr v3MiniSyntaxRawDecl v3NameMiniSyntax vNameList v3NameArray
        v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero true false
        (v3ElimField v3MiniSyntaxRawDecl v3NameMiniSyntax vNameList v3NameArray
          v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero true false 0 F) = F) ∧
    v3RestoreCtorName vNameList v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux
      (v3NameMiniSyntaxArrAux.appendStr "mk") = v3NameArrayMk ∧
    v3RestoreCtorName vNameList v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux
      (v3NameMiniSyntaxListAux.appendStr "nil") = vNameList.appendStr "nil" ∧
    v3RestoreCtorName vNameList v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux
      (v3NameMiniSyntaxListAux.appendStr "cons") = vNameList.appendStr "cons" ∧
    v3RestoreCtorName vNameList v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux
      (v3NameMiniSyntax.appendStr "node") = v3NameMiniSyntax.appendStr "node" ∧
    v3RestoreRecName v3NameMiniSyntax 0 = v3NameMiniSyntax.mkRec ∧
    v3RestoreRecName v3NameMiniSyntax 1 = v3NameMiniSyntax.appendStr "rec_1" ∧
    v3RestoreRecName v3NameMiniSyntax 2 = v3NameMiniSyntax.appendStr "rec_2" := by
  have hNeedA : v3HookNeedsArray v3MiniSyntaxRawDecl vNameList v3NameArray .zero = true := by
    dsimp only [v3HookNeedsArray, v3HookFieldsHaveKind, v3HookFieldKind, v3MiniSyntaxRawDecl,
      v3SyntaxFamilyRawDecl, v3SyntaxFamilyType, v3ContainerApp, v3IndApp,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.bvars, VExpr.apps,
      List.any, List.map, List.length, List.foldl]
    simp only [List.range_zero, List.map_nil,
      (v3MiniSyntax_const_ne_app v3NameMiniSourceInfo).1,
      (v3MiniSyntax_const_ne_app v3NameMiniSourceInfo).2,
      (v3MiniSyntax_const_ne_app v3NameMiniName).1,
      (v3MiniSyntax_const_ne_app v3NameMiniName).2,
      (v3MiniSyntax_const_ne_app v3NameMiniString).1,
      (v3MiniSyntax_const_ne_app v3NameMiniString).2,
      (v3MiniSyntax_const_ne_app v3NameMiniPreresolved).1,
      (v3MiniSyntax_const_ne_app v3NameMiniPreresolved).2,
      beq_self_eq_true, ↓reduceIte, Bool.or_true, Bool.true_or, Bool.or_false]
  have hNeedL : v3HookNeedsList v3MiniSyntaxRawDecl vNameList v3NameArray .zero = false := by
    dsimp only [v3HookNeedsList, v3HookFieldsHaveKind, v3HookFieldKind, v3MiniSyntaxRawDecl,
      v3SyntaxFamilyRawDecl, v3SyntaxFamilyType, v3ContainerApp, v3IndApp,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.bvars, VExpr.apps,
      List.any, List.map, List.length, List.foldl]
    simp only [List.range_zero, List.map_nil,
      (v3MiniSyntax_const_ne_app v3NameMiniSourceInfo).1,
      (v3MiniSyntax_const_ne_app v3NameMiniSourceInfo).2,
      (v3MiniSyntax_const_ne_app v3NameMiniName).1,
      (v3MiniSyntax_const_ne_app v3NameMiniName).2,
      (v3MiniSyntax_const_ne_app v3NameMiniString).1,
      (v3MiniSyntax_const_ne_app v3NameMiniString).2,
      (v3MiniSyntax_const_ne_app v3NameMiniPreresolved).1,
      (v3MiniSyntax_const_ne_app v3NameMiniPreresolved).2,
      beq_self_eq_true, ↓reduceIte, Bool.or_false, Bool.false_or]
    decide
  have hTr : v3HookTranslateDecl v3MiniSyntaxRawDecl vNameList v3NameArray
      v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero = v3MiniSyntaxAuxDecl := by
    simp only [v3HookTranslateDecl, hNeedA, hNeedL]; rfl
  have hNeAux : v3NameMiniSyntaxArrAux ≠ v3NameMiniSyntaxListAux := by decide
  have hNeMkNil :
      v3NameMiniSyntaxListAux.appendStr "nil" ≠ v3NameMiniSyntaxArrAux.appendStr "mk" := fun h => by
    simp only [VName.appendStr] at h; injection h with hp _; exact hNeAux hp.symm
  have hNeMkCons :
      v3NameMiniSyntaxListAux.appendStr "cons" ≠ v3NameMiniSyntaxArrAux.appendStr "mk" :=
    fun h => by simp only [VName.appendStr] at h; injection h with hp _; exact hNeAux hp.symm
  have hNeConsNil :
      v3NameMiniSyntaxListAux.appendStr "cons" ≠ v3NameMiniSyntaxListAux.appendStr "nil" :=
    VName.appendStr_ne_of_ne (by decide)
  have hNeNodeP : ∀ (p : VName) (s : String), v3NameMiniSyntax ≠ p →
      (v3NameMiniSyntax.appendStr "node" == p.appendStr s) = false := fun _ _ hp =>
    beq_false_of_ne fun he => by
      simp only [VName.appendStr] at he; injection he with h1 _; exact hp h1
  refine ⟨hNeedA, hNeedL, hTr, fun F hF => ?_,
    by simp [v3RestoreCtorName]; rfl,
    by simp [v3RestoreCtorName, beq_false_of_ne hNeMkNil],
    by simp [v3RestoreCtorName, beq_false_of_ne hNeMkCons, beq_false_of_ne hNeConsNil],
    by simp [v3RestoreCtorName,
         hNeNodeP v3NameMiniSyntaxArrAux "mk" (by decide),
         hNeNodeP v3NameMiniSyntaxListAux "nil" (by decide),
         hNeNodeP v3NameMiniSyntaxListAux "cons" (by decide)],
    rfl, rfl, rfl⟩
  have hno : F.hasConst (fun n => n == v3NameMiniSyntaxArrAux || n == v3NameMiniSyntaxListAux) =
      false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · simp only [v3ContainerApp, VExpr.hasConst, Bool.or_eq_false_iff]
      refine ⟨⟨beq_false_of_ne (fun h => by cases h), beq_false_of_ne (fun h => by cases h)⟩,
        by decide⟩
    · decide
    · decide
  exact v3RestoreExpr_elimField_id v3MiniSyntaxRawDecl v3NameMiniSyntax vNameList v3NameArray
    v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero true false rfl hNeAux 0 F hno

/-- Concrete `0`-hyp hook detection, translation, and full per-field restoration proof for
`List`-nested `MiniLkSyntax` (`LkSyntax` shape). -/
theorem v3MiniLkSyntax_hook_detect_and_restore :
    v3HookNeedsArray v3MiniLkSyntaxRawDecl vNameList v3NameArray .zero = false ∧
    v3HookNeedsList v3MiniLkSyntaxRawDecl vNameList v3NameArray .zero = true ∧
    v3HookTranslateDecl v3MiniLkSyntaxRawDecl vNameList v3NameArray
      v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero = v3MiniLkSyntaxAuxDecl ∧
    (∀ (F : VExpr),
      F ∈ [VExpr.const v3NameMiniSourceInfo [], VExpr.const v3NameMiniName [],
        v3ContainerApp vNameList .zero (.const v3NameMiniLkSyntax []),
        VExpr.const v3NameMiniString [], VExpr.const v3NameMiniPreresolved []] →
      v3RestoreExpr v3MiniLkSyntaxRawDecl v3NameMiniLkSyntax vNameList v3NameArray
        v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero false true
        (v3ElimField v3MiniLkSyntaxRawDecl v3NameMiniLkSyntax vNameList v3NameArray
          v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero false true 0 F) = F) ∧
    v3RestoreCtorName vNameList v3NameArray v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux
      (v3NameMiniLkSyntaxListAux.appendStr "nil") = vNameList.appendStr "nil" ∧
    v3RestoreCtorName vNameList v3NameArray v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux
      (v3NameMiniLkSyntaxListAux.appendStr "cons") = vNameList.appendStr "cons" ∧
    v3RestoreCtorName vNameList v3NameArray v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux
      (v3NameMiniLkSyntax.appendStr "node") = v3NameMiniLkSyntax.appendStr "node" ∧
    v3RestoreRecName v3NameMiniLkSyntax 0 = v3NameMiniLkSyntax.mkRec ∧
    v3RestoreRecName v3NameMiniLkSyntax 1 = v3NameMiniLkSyntax.appendStr "rec_1" := by
  have hListNeArrE :
      (VExpr.app (.const vNameList [.zero]) (.const v3NameMiniLkSyntax []) ==
        VExpr.app (.const v3NameArray [.zero]) (.const v3NameMiniLkSyntax [])) = false :=
    beq_false_of_ne fun h => by
      injection h with h1 _; injection h1 with h2 _; exact v3NameArray_ne_list h2.symm
  have hNeedA : v3HookNeedsArray v3MiniLkSyntaxRawDecl vNameList v3NameArray .zero = false := by
    dsimp only [v3HookNeedsArray, v3HookFieldsHaveKind, v3HookFieldKind, v3MiniLkSyntaxRawDecl,
      v3SyntaxFamilyRawDecl, v3SyntaxFamilyType, v3ContainerApp, v3IndApp,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.bvars, VExpr.apps,
      List.any, List.map, List.length, List.foldl]
    simp only [List.range_zero, List.map_nil, hListNeArrE,
      (v3MiniLkSyntax_const_ne_app v3NameMiniSourceInfo).1,
      (v3MiniLkSyntax_const_ne_app v3NameMiniSourceInfo).2,
      (v3MiniLkSyntax_const_ne_app v3NameMiniName).1,
      (v3MiniLkSyntax_const_ne_app v3NameMiniName).2,
      (v3MiniLkSyntax_const_ne_app v3NameMiniString).1,
      (v3MiniLkSyntax_const_ne_app v3NameMiniString).2,
      (v3MiniLkSyntax_const_ne_app v3NameMiniPreresolved).1,
      (v3MiniLkSyntax_const_ne_app v3NameMiniPreresolved).2,
      beq_self_eq_true, ↓reduceIte, Bool.or_false, Bool.false_or]
    decide
  have hNeedL : v3HookNeedsList v3MiniLkSyntaxRawDecl vNameList v3NameArray .zero = true := by
    dsimp only [v3HookNeedsList, v3HookFieldsHaveKind, v3HookFieldKind, v3MiniLkSyntaxRawDecl,
      v3SyntaxFamilyRawDecl, v3SyntaxFamilyType, v3ContainerApp, v3IndApp,
      VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.bvars, VExpr.apps,
      List.any, List.map, List.length, List.foldl]
    simp only [List.range_zero, List.map_nil, hListNeArrE,
      (v3MiniLkSyntax_const_ne_app v3NameMiniSourceInfo).1,
      (v3MiniLkSyntax_const_ne_app v3NameMiniSourceInfo).2,
      (v3MiniLkSyntax_const_ne_app v3NameMiniName).1,
      (v3MiniLkSyntax_const_ne_app v3NameMiniName).2,
      (v3MiniLkSyntax_const_ne_app v3NameMiniString).1,
      (v3MiniLkSyntax_const_ne_app v3NameMiniString).2,
      (v3MiniLkSyntax_const_ne_app v3NameMiniPreresolved).1,
      (v3MiniLkSyntax_const_ne_app v3NameMiniPreresolved).2,
      beq_self_eq_true, ↓reduceIte, Bool.or_false, Bool.false_or]
    decide
  have hTr : v3HookTranslateDecl v3MiniLkSyntaxRawDecl vNameList v3NameArray
      v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero = v3MiniLkSyntaxAuxDecl := by
    simp only [v3HookTranslateDecl, hNeedA, hNeedL]; rfl
  have hNeAux : v3NameMiniLkSyntaxArrAux ≠ v3NameMiniLkSyntaxListAux := by decide
  have hNeMkNil :
      v3NameMiniLkSyntaxListAux.appendStr "nil" ≠ v3NameMiniLkSyntaxArrAux.appendStr "mk" :=
    fun h => by simp only [VName.appendStr] at h; injection h with hp _; exact hNeAux hp.symm
  have hNeMkCons :
      v3NameMiniLkSyntaxListAux.appendStr "cons" ≠ v3NameMiniLkSyntaxArrAux.appendStr "mk" :=
    fun h => by simp only [VName.appendStr] at h; injection h with hp _; exact hNeAux hp.symm
  have hNeConsNil :
      v3NameMiniLkSyntaxListAux.appendStr "cons" ≠ v3NameMiniLkSyntaxListAux.appendStr "nil" :=
    VName.appendStr_ne_of_ne (by decide)
  have hNeNodeP : ∀ (p : VName) (s : String), v3NameMiniLkSyntax ≠ p →
      (v3NameMiniLkSyntax.appendStr "node" == p.appendStr s) = false := fun _ _ hp =>
    beq_false_of_ne fun he => by
      simp only [VName.appendStr] at he; injection he with h1 _; exact hp h1
  refine ⟨hNeedA, hNeedL, hTr, fun F hF => ?_,
    by simp [v3RestoreCtorName, beq_false_of_ne hNeMkNil],
    by simp [v3RestoreCtorName, beq_false_of_ne hNeMkCons, beq_false_of_ne hNeConsNil],
    by simp [v3RestoreCtorName,
         hNeNodeP v3NameMiniLkSyntaxArrAux "mk" (by decide),
         hNeNodeP v3NameMiniLkSyntaxListAux "nil" (by decide),
         hNeNodeP v3NameMiniLkSyntaxListAux "cons" (by decide)],
    rfl, rfl⟩
  have hno : F.hasConst (fun n => n == v3NameMiniLkSyntaxArrAux || n == v3NameMiniLkSyntaxListAux) =
      false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · simp only [v3ContainerApp, VExpr.hasConst, Bool.or_eq_false_iff]
      refine ⟨⟨beq_false_of_ne (fun h => by cases h), beq_false_of_ne (fun h => by cases h)⟩,
        by decide⟩
    · decide
    · decide
  exact v3RestoreExpr_elimField_id v3MiniLkSyntaxRawDecl v3NameMiniLkSyntax vNameList v3NameArray
    v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero false true rfl hNeAux 0 F hno

/-- Combined environment containing `False + Payloads + MiniSyntax (Array-nested, 3-type) +
MiniLkSyntax (List-nested, 2-type)` simultaneously. -/
@[expose] def v3CombinedSyntaxEnv : Spec.VEnv :=
  v3MiniLkSyntaxAuxDecl.addInduct (v3MiniSyntaxAuxDecl.addInduct v3BaseEnv)

/-- Combined `Sort 0..8` budget for `v3CombinedSyntaxEnv`. -/
@[expose] def v3CombinedSyntaxBud : VBudget :=
  addInductBudget (InBound := fun k => k ≤ 8)
    (addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v3MiniSyntaxAuxDecl (fun _ => True))
    v3MiniLkSyntaxAuxDecl (fun _ => True)

/-- **Combined `0`-Hyp Consistency Witness**: BOTH `Array`-nested `MiniSyntax` (`Lean.Syntax`) AND
`List`-nested `MiniLkSyntax` (`LkSyntax`) coexist simultaneously in ONE `WFStd3CastB` env
with full 5-part `SemHierarchy` `EnvModel` and unconditional `Sort 0..8` consistency. -/
theorem v3CombinedSyntaxEnv_wfStd3CastB_and_consistent :
    ∃ ocC,
      WFStd3CastB (fun k => k ≤ 8) v3CombinedSyntaxBud v3CombinedSyntaxBud
        v3CombinedSyntaxEnv ocC ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
        DefEqSubtermOk boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
        HasAllStdHooks boundedHierarchy8 v3CombinedSyntaxEnv M ∧
        DefEqSemHasType boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
        OneCtorProjSem boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ocC) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) v3CombinedSyntaxBud v3CombinedSyntaxEnv ocC 0
        (fun _ => 0) [] t (.const stdFalseName []) := by
  obtain ⟨_, hwfBase, hFalseB, hLkSI, hLkNm, hLkStr, hLkPre, hOkSI, hOkNm, hOkStr, hOkPre⟩ :=
    v3BaseEnv_wfStd3CastB
  obtain ⟨_, ocS, hIndS, hwfS, _, _⟩ := v3MiniSyntax_wfStd3CastB_and_consistent_zero_hyp
  let budS := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v3MiniSyntaxAuxDecl
    (fun _ => True)
  let envS := v3MiniSyntaxAuxDecl.addInduct v3BaseEnv
  have hLeS : v3BaseEnv.LE envS := VInductDecl.le_addInduct hIndS.1
  have hRootLk : ∀ nm ∈ v3MiniLkSyntaxAuxDecl.allDeclaredNames,
      ∃ t, 20 ≤ t ∧ v3NameRoot nm = .num .anonymous t := by
    intro nm hm; change nm ∈ v3MiniLkSyntaxAuxDecl.allDeclaredNames at hm
    rw [v3MiniLkSyntaxAuxDecl_nf] at hm
    simp only [VInductDecl.allDeclaredNames, v3SyntaxFamilyType, v3ListAuxType, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, by decide, rfl⟩
  have hFreshLkS : ∀ nm ∈ v3MiniLkSyntaxAuxDecl.allDeclaredNames, envS.constants nm = none := by
    intro nm hm
    obtain ⟨t, ht, hrt⟩ := hRootLk nm hm
    have hNoneB : v3BaseEnv.constants nm = none :=
      v3BaseEnv_const_none_of_tag_ge10 hrt (by omega)
    have hNotS : nm ∉ v3MiniSyntaxAuxDecl.allDeclaredNames :=
      v3NotMem_of_root fun x hx => by
        rw [v3MiniSyntaxAuxDecl_nf] at hx
        simp only [VInductDecl.allDeclaredNames, v3SyntaxFamilyType, v3ArrayAuxType,
          v3ListAuxType, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rw [hrt]
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> (intro h; injection h with _ hn; omega)
    exact v3AddInduct_const_none_of_not_mem hNoneB hNotS
  have hNdLk : v3MiniLkSyntaxAuxDecl.allDeclaredNames.Nodup := by
    rw [v3MiniLkSyntaxAuxDecl_nf]
    refine v3AllDeclaredNames_nodup_of_tags (by decide) (fun it hit => ?_) (fun it hit _ => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact ⟨["missing", "node", "atom", "ident"], rfl, by decide⟩
      · exact ⟨["nil", "cons"], rfl, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl
  have hSynthLk : v3MiniLkSyntaxAuxDecl.SynthClosed := by
    rw [v3MiniLkSyntaxAuxDecl_nf]; exact VInductDecl.synthClosed_of_bool (by decide)
  have hNotPayS : ∀ {nm : VName} {t : Nat}, v3NameRoot nm = .num .anonymous t → t < 10 →
      nm ∉ v3MiniSyntaxAuxDecl.allDeclaredNames := fun hrt ht =>
    v3NotMem_of_root fun x hx => by
      rw [v3MiniSyntaxAuxDecl_nf] at hx
      simp only [VInductDecl.allDeclaredNames, v3SyntaxFamilyType, v3ArrayAuxType,
        v3ListAuxType, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rw [hrt]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> (intro h; injection h with _ hn; omega)
  have hNestedLk := v3SyntaxFamily_nestedWFB (bud := budS) (env := envS)
    (iNm := v3NameMiniLkSyntax) (containerNm := vNameList)
    (listAuxNm := v3NameMiniLkSyntaxListAux) (arrayAuxNm := v3NameMiniLkSyntaxArrAux)
    (useArray := false) (useList := true) (Or.inr ⟨rfl, rfl⟩)
    hFreshLkS hNdLk hSynthLk ⟨20, 21, 22, by decide, by decide, by decide, rfl, rfl, rfl⟩
    (hLeS.1 _ _ hLkSI) (hLeS.1 _ _ hLkNm) (hLeS.1 _ _ hLkStr) (hLeS.1 _ _ hLkPre)
    (v3AddInductBudget_okConst_pres (hNotPayS rfl (by decide)) hOkSI)
    (v3AddInductBudget_okConst_pres (hNotPayS rfl (by decide)) hOkNm)
    (v3AddInductBudget_okConst_pres (hNotPayS rfl (by decide)) hOkStr)
    (v3AddInductBudget_okConst_pres (hNotPayS rfl (by decide)) hOkPre)
  have hStdLk : RespectsStdHooks (.induct v3MiniLkSyntaxAuxDecl) :=
    v3RespectsStdHooks_of_numRoot fun nm hm => by
      obtain ⟨t, _, hrt⟩ := hRootLk nm hm; exact ⟨t, hrt⟩
  have hSpecLk : v3HookAcceptSpec budS envS v3MiniLkSyntaxRawDecl (fun _ => True)
      vNameList v3NameArray v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero := by
    have ⟨hA, hL, hTr, _⟩ := v3MiniLkSyntax_hook_detect_and_restore
    refine ⟨?_, by simpa [hTr] using hStdLk, hLeS.1 _ _ hFalseB⟩
    rw [hA, hL]; exact hNestedLk
  have hSound := (v3Hook_sound_wfStd3CastB_model_consistent_and_restore hwfS hSpecLk
    (by decide)).2.2.2.1
  have ⟨_, _, hTr, _⟩ := v3MiniLkSyntax_hook_detect_and_restore
  simpa [v3CombinedSyntaxEnv, v3CombinedSyntaxBud, budS, envS, hTr] using hSound

/-! ## 3. Master `0`-Hyp (`isForall = false`) Witness -/

/-- **Master `0`-Hyp (`isForall = false`) Witness for Stage-3 Phase-2 `List`/`Array`-Nested
Inductives**: simultaneously proves hook detection, translation (`nmut ≤ 3`), per-field
restoration round-trips, ctor/recursor name restoration, standalone `MiniSyntax` (`Lean.Syntax`)
and `MiniLkSyntax` (`LkSyntax`) `WFStd3CastB` + `EnvModel` + `Sort 0..8` consistency, AND their
combined coexistence in `v3CombinedSyntaxEnv` — with ZERO hypotheses (`isForall = false`), ZERO
ISA imports, and `<= std3`. -/
theorem nv_univV3NestedInd_zero_hyp :
    (v3MiniSyntaxAuxDecl.types.length = 3 ∧
      v3HookNeedsArray v3MiniSyntaxRawDecl vNameList v3NameArray .zero = true ∧
      v3HookNeedsList v3MiniSyntaxRawDecl vNameList v3NameArray .zero = false ∧
      v3HookTranslateDecl v3MiniSyntaxRawDecl vNameList v3NameArray
        v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero = v3MiniSyntaxAuxDecl ∧
      (∀ (F : VExpr),
        F ∈ [VExpr.const v3NameMiniSourceInfo [], VExpr.const v3NameMiniName [],
          v3ContainerApp v3NameArray .zero (.const v3NameMiniSyntax []),
          VExpr.const v3NameMiniString [], VExpr.const v3NameMiniPreresolved []] →
        v3RestoreExpr v3MiniSyntaxRawDecl v3NameMiniSyntax vNameList v3NameArray
          v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero true false
          (v3ElimField v3MiniSyntaxRawDecl v3NameMiniSyntax vNameList v3NameArray
            v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux .zero true false 0 F) = F) ∧
      v3RestoreCtorName vNameList v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux
        (v3NameMiniSyntaxArrAux.appendStr "mk") = v3NameArrayMk ∧
      v3RestoreCtorName vNameList v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux
        (v3NameMiniSyntaxListAux.appendStr "nil") = vNameList.appendStr "nil" ∧
      v3RestoreCtorName vNameList v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux
        (v3NameMiniSyntaxListAux.appendStr "cons") = vNameList.appendStr "cons" ∧
      v3RestoreCtorName vNameList v3NameArray v3NameMiniSyntaxListAux v3NameMiniSyntaxArrAux
        (v3NameMiniSyntax.appendStr "node") = v3NameMiniSyntax.appendStr "node" ∧
      v3RestoreRecName v3NameMiniSyntax 0 = v3NameMiniSyntax.mkRec ∧
      v3RestoreRecName v3NameMiniSyntax 1 = v3NameMiniSyntax.appendStr "rec_1" ∧
      v3RestoreRecName v3NameMiniSyntax 2 = v3NameMiniSyntax.appendStr "rec_2") ∧
    (v3MiniLkSyntaxAuxDecl.types.length = 2 ∧
      v3HookNeedsArray v3MiniLkSyntaxRawDecl vNameList v3NameArray .zero = false ∧
      v3HookNeedsList v3MiniLkSyntaxRawDecl vNameList v3NameArray .zero = true ∧
      v3HookTranslateDecl v3MiniLkSyntaxRawDecl vNameList v3NameArray
        v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero = v3MiniLkSyntaxAuxDecl ∧
      (∀ (F : VExpr),
        F ∈ [VExpr.const v3NameMiniSourceInfo [], VExpr.const v3NameMiniName [],
          v3ContainerApp vNameList .zero (.const v3NameMiniLkSyntax []),
          VExpr.const v3NameMiniString [], VExpr.const v3NameMiniPreresolved []] →
        v3RestoreExpr v3MiniLkSyntaxRawDecl v3NameMiniLkSyntax vNameList v3NameArray
          v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero false true
          (v3ElimField v3MiniLkSyntaxRawDecl v3NameMiniLkSyntax vNameList v3NameArray
            v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux .zero false true 0 F) = F) ∧
      v3RestoreCtorName vNameList v3NameArray v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux
        (v3NameMiniLkSyntaxListAux.appendStr "nil") = vNameList.appendStr "nil" ∧
      v3RestoreCtorName vNameList v3NameArray v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux
        (v3NameMiniLkSyntaxListAux.appendStr "cons") = vNameList.appendStr "cons" ∧
      v3RestoreCtorName vNameList v3NameArray v3NameMiniLkSyntaxListAux v3NameMiniLkSyntaxArrAux
        (v3NameMiniLkSyntax.appendStr "node") = v3NameMiniLkSyntax.appendStr "node" ∧
      v3RestoreRecName v3NameMiniLkSyntax 0 = v3NameMiniLkSyntax.mkRec ∧
      v3RestoreRecName v3NameMiniLkSyntax 1 = v3NameMiniLkSyntax.appendStr "rec_1") ∧
    (∃ ocS,
      let budS := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v3MiniSyntaxAuxDecl
        (fun _ => True)
      let envS := v3MiniSyntaxAuxDecl.addInduct v3BaseEnv
      WFStd3CastB (fun k => k ≤ 8) budS budS envS ocS ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 budS envS M ∧ DefEqSubtermOk boundedHierarchy8 budS envS M ∧
        HasAllStdHooks boundedHierarchy8 envS M ∧ DefEqSemHasType boundedHierarchy8 budS envS M ∧
        OneCtorProjSem boundedHierarchy8 budS envS M ocS) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budS envS ocS 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
    (∃ ocL,
      let budL := addInductBudget (InBound := fun k => k ≤ 8) v3BaseBud v3MiniLkSyntaxAuxDecl
        (fun _ => True)
      let envL := v3MiniLkSyntaxAuxDecl.addInduct v3BaseEnv
      WFStd3CastB (fun k => k ≤ 8) budL budL envL ocL ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 budL envL M ∧ DefEqSubtermOk boundedHierarchy8 budL envL M ∧
        HasAllStdHooks boundedHierarchy8 envL M ∧ DefEqSemHasType boundedHierarchy8 budL envL M ∧
        OneCtorProjSem boundedHierarchy8 budL envL M ocL) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) budL envL ocL 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
    (∃ ocC,
      WFStd3CastB (fun k => k ≤ 8) v3CombinedSyntaxBud v3CombinedSyntaxBud
        v3CombinedSyntaxEnv ocC ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
        DefEqSubtermOk boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
        HasAllStdHooks boundedHierarchy8 v3CombinedSyntaxEnv M ∧
        DefEqSemHasType boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ∧
        OneCtorProjSem boundedHierarchy8 v3CombinedSyntaxBud v3CombinedSyntaxEnv M ocC) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) v3CombinedSyntaxBud v3CombinedSyntaxEnv ocC 0
        (fun _ => 0) [] t (.const stdFalseName [])) := by
  have ⟨hSLen, ocS, _, hwfS, hModS, hConsS⟩ := v3MiniSyntax_wfStd3CastB_and_consistent_zero_hyp
  have ⟨hLLen, ocL, _, hwfL, hModL, hConsL⟩ := v3MiniLkSyntax_wfStd3CastB_and_consistent_zero_hyp
  exact ⟨⟨hSLen, v3MiniSyntax_hook_detect_and_restore⟩,
    ⟨hLLen, v3MiniLkSyntax_hook_detect_and_restore⟩,
    ⟨ocS, hwfS, hModS, hConsS⟩, ⟨ocL, hwfL, hModL, hConsL⟩,
    v3CombinedSyntaxEnv_wfStd3CastB_and_consistent⟩

end

/-! ## 4. Compile-Time `isForall = false` & `100%` Direct `#assert_std3` Guards -/

#eval show Lean.MetaM Unit from do
  for nm in [``nv_univV3NestedInd_zero_hyp, ``v3CombinedSyntaxEnv_wfStd3CastB_and_consistent,
      ``v3MiniSyntax_wfStd3CastB_and_consistent_zero_hyp,
      ``v3MiniLkSyntax_wfStd3CastB_and_consistent_zero_hyp] do
    let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
    if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
      throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 v3HookFieldKind
#assert_std3 v3HookFieldsHaveKind
#assert_std3 v3HookNeedsArray
#assert_std3 v3HookNeedsList
#assert_std3 v3HookAuxTypeCount
#assert_std3 v3HookTranslateDecl
#assert_std3 v3HookAcceptSpec
#assert_std3 v3Hook_translate_typeCount
#assert_std3 v3Hook_sound_wfStd3CastB_model_consistent_and_restore
#assert_std3 v3MiniSyntax_hook_detect_and_restore
#assert_std3 v3MiniLkSyntax_hook_detect_and_restore
#assert_std3 v3CombinedSyntaxEnv
#assert_std3 v3CombinedSyntaxBud
#assert_std3 v3CombinedSyntaxEnv_wfStd3CastB_and_consistent
#assert_std3 nv_univV3NestedInd_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWitness
