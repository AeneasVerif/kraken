/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-4 2-Type Mutual Inductive Semantics & Soundness (`SingleFile/UnivV4Mutual2IndSem`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) semantic specification
and model soundness for non-nested 2-type mutual inductives — covering all `5` 2-type mutual
inductive shapes in the `BvSolveInKernelBridge` stack (`SigTrie`/`SigTrieList`, `Expr`/`Blocks`,
`TFlat`/`TBlocks`, `Wf`/`WfB`, `Wf.below`/`WfB.below`):

1. Exact `SimpleInductV4` 2-type mutual strict-positivity (`v4Mut2HasOcc`, `v4Mut2IsPosField`,
   `v4Mut2IsPosField_iff_isPosField`, `v4Mut2ParseRecField_spec`), `CanLargeElim`/`IsKTarget`
   characterizations (`v4Mut2_not_isKTarget`, `v4Mut2_canLargeElim_iff`), and Lean `4.38.0`
   `InductiveVal`/`ConstructorVal`/mutual `RecursorVal` (`I_0.rec` & `I_1.rec`) shapes
   (`v4Mut2LkEnvSpec`, `v4Mut2_lkAddInduct_shapes`, `v4Mut2_addInduct_const_shapes`).
2. General universe-polymorphic `V4Mut2IndSpecOk` validity predicate and soundness theorems:
   - `v4Mut2Ind_inductWFB`: any valid 2-type mutual `VInductDecl` satisfies `InductWFB`.
   - `v4Mut2Ind_wfStd3CastB_model_and_consistent`: adding a valid 2-type mutual `VInductDecl` to
     any `WFStd3CastB` env preserves `WFStd3CastB`, yields a 5-part `EnvModel boundedHierarchy8`,
     installs `I_0`, `I_1`, `I_0.rec`, `I_1.rec`, and proves BOTH `HasTypeCastB` and `HasTypeB`
     `Sort 0..8` `False`-consistency.
3. Explicit negative-occurrence rejection gate (`v4Mut2Ind_rejects_neg_mutual`): proves the
   mutually-negative pair (`A | mk : (B → Prop) → A`, `B | mk : A → B`) is rejected by
   `v4Mut2IsPosField`, `VInductDecl.IsPosField`, `VInductDecl.WF`, and `V4Mut2IndSpecOk`.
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
    throwError "architecture-specific import leaked into UnivV4Mutual2IndSem: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndSem

open LeanQbe.T.Examples.LeanKernel LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem

public section

/-! ## 1. 2-Type Mutual Strict-Positivity & Kernel Recursor/Declaration Shapes -/

/-- Whether expression `e` mentions either mutual inductive type `it0` or `it1`. -/
@[expose] def v4Mut2HasOcc (it0 it1 : VInductType) (e : VExpr) : Bool :=
  e.hasConst (fun nm => nm == it0.name || nm == it1.name)

/-- Exact equivalence between `decl.hasIndOcc` and `v4Mut2HasOcc` when `decl.types = [it0, it1]`. -/
theorem v4Mut2HasOcc_eq_hasIndOcc {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) (e : VExpr) :
    decl.hasIndOcc e = v4Mut2HasOcc it0 it1 e := by
  have hpred : (fun nm => decl.indNames.contains nm) =
      (fun nm => nm == it0.name || nm == it1.name) := by
    funext nm
    simp only [VInductDecl.indNames, hT, List.map, List.contains_cons, List.contains_nil,
      Bool.or_false]
  simp only [VInductDecl.hasIndOcc, v4Mut2HasOcc, hpred]

/-- Strict positivity predicate on constructor field `fi` of type `e` across BOTH mutual types
`it0` (`I_0`) and `it1` (`I_1`): either neither `I_0` nor `I_1` occurs in `e`, or `e` peels
strictly-positively to `∀ (xs : recArgs), I_j params recIdxs` (`j ∈ {0, 1}`) with no occurrence
of `I_0` or `I_1` in any domain of `xs` or any index of `recIdxs`. -/
@[expose] def v4Mut2IsPosField (decl : VInductDecl) (it0 it1 : VInductType)
    (fi : Nat) (e : VExpr) : Prop :=
  v4Mut2HasOcc it0 it1 e = false ∨ (decl.parseRecField fi e).isSome = true

/-- Exact equivalence between `v4Mut2IsPosField` and `decl.IsPosField` for 2-type mutuals. -/
theorem v4Mut2IsPosField_iff_isPosField {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) (fi : Nat) (e : VExpr) :
    v4Mut2IsPosField decl it0 it1 fi e ↔ decl.IsPosField fi e := by
  simp only [v4Mut2IsPosField, VInductDecl.IsPosField, v4Mut2HasOcc_eq_hasIndOcc hT]

private theorem v4Mut2FindIndIdx_bounds {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) {nm : VName} {j : Nat}
    (hFind : decl.findIndIdx nm = some j) :
    (j = 0 ∧ nm = it0.name) ∨ (j = 1 ∧ nm = it1.name ∧ nm ≠ it0.name) := by
  unfold VInductDecl.findIndIdx at hFind
  rw [hT] at hFind
  dsimp only [VInductDecl.findIndIdx.go] at hFind
  cases h0 : (it0.name == nm) with
  | true =>
    rw [h0] at hFind
    simp only [↓reduceIte, Option.some.injEq] at hFind
    exact Or.inl ⟨hFind.symm, (beq_iff_eq.mp h0).symm⟩
  | false =>
    rw [h0] at hFind
    simp only [Bool.false_eq_true, ↓reduceIte] at hFind
    cases h1 : (it1.name == nm) with
    | true =>
      rw [h1] at hFind
      simp only [↓reduceIte, Option.some.injEq] at hFind
      have hne : nm ≠ it0.name := fun heq => by
        rw [heq, beq_self_eq_true] at h0; exact Bool.noConfusion h0
      exact Or.inr ⟨hFind.symm, (beq_iff_eq.mp h1).symm, hne⟩
    | false =>
      rw [h1] at hFind
      simp at hFind

private theorem v4Mut2ParseValidIndApp_spec {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) {depth : Nat} {t : VExpr} {j : Nat} {recIdxs : List VExpr}
    (hp : decl.parseValidIndApp depth t = some (j, recIdxs)) :
    (j = 0 ∨ j = 1) ∧
    (∀ idx ∈ recIdxs, v4Mut2HasOcc it0 it1 idx = false) := by
  unfold VInductDecl.parseValidIndApp at hp
  cases hFn : t.getAppFn with
  | const nm ls =>
    rw [hFn] at hp
    dsimp only at hp
    split at hp
    · cases hFind : decl.findIndIdx nm with
      | none => rw [hFind] at hp; simp at hp
      | some j' =>
        rw [hFind] at hp
        dsimp only at hp
        cases hGet : decl.types[j']? with
        | none => rw [hGet] at hp; simp at hp
        | some it =>
          rw [hGet] at hp
          dsimp only at hp
          split at hp
          · rename_i hCond
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            obtain ⟨hjEq, hIdxsEq⟩ := hp
            subst hjEq; subst hIdxsEq
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hCond
            have hIdxOcc : ∀ idx ∈ t.getAppArgs.drop decl.numParams,
                v4Mut2HasOcc it0 it1 idx = false := fun idx hmem => by
              rw [← v4Mut2HasOcc_eq_hasIndOcc hT]
              exact hCond.2 idx hmem
            rcases v4Mut2FindIndIdx_bounds hT hFind with ⟨rfl, _⟩ | ⟨rfl, _, _⟩
            · exact ⟨Or.inl rfl, hIdxOcc⟩
            · exact ⟨Or.inr rfl, hIdxOcc⟩
          · simp at hp
    · simp at hp
  | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ =>
    rw [hFn] at hp; simp at hp

private theorem v4Mut2ParseRecFieldAux_spec {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) (fi : Nat) :
    ∀ (e : VExpr) (accArgs recArgs : List VExpr) (j : Nat) (recIdxs : List VExpr),
      (∀ a ∈ accArgs, v4Mut2HasOcc it0 it1 a = false) →
      decl.parseRecFieldAux fi accArgs e = some (recArgs, j, recIdxs) →
      (j = 0 ∨ j = 1) ∧
      (∀ a ∈ recArgs, v4Mut2HasOcc it0 it1 a = false) ∧
      (∀ idx ∈ recIdxs, v4Mut2HasOcc it0 it1 idx = false)
  | .forallE dom body, accArgs, recArgs, j, recIdxs, hAcc, hp => by
    unfold VInductDecl.parseRecFieldAux at hp
    cases hOcc : decl.hasIndOcc dom with
    | true =>
      rw [hOcc] at hp
      simp at hp
    | false =>
      rw [hOcc] at hp
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      have hDom : v4Mut2HasOcc it0 it1 dom = false := by
        rw [← v4Mut2HasOcc_eq_hasIndOcc hT]; exact hOcc
      have hAcc' : ∀ a ∈ accArgs ++ [dom], v4Mut2HasOcc it0 it1 a = false := by
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact hAcc a h1
        · simp only [List.mem_singleton] at h2; rw [h2]; exact hDom
      exact v4Mut2ParseRecFieldAux_spec hT fi body (accArgs ++ [dom]) recArgs j recIdxs hAcc' hp
  | .bvar _, accArgs, recArgs, j, recIdxs, hAcc, hp
  | .sort _, accArgs, recArgs, j, recIdxs, hAcc, hp
  | .const _ _, accArgs, recArgs, j, recIdxs, hAcc, hp
  | .app _ _, accArgs, recArgs, j, recIdxs, hAcc, hp
  | .lam _ _, accArgs, recArgs, j, recIdxs, hAcc, hp => by
    unfold VInductDecl.parseRecFieldAux at hp
    cases hApp : decl.parseValidIndApp (fi + accArgs.length) _ with
    | none => rw [hApp] at hp; simp at hp
    | some p =>
      rcases p with ⟨j', recIdxs'⟩
      rw [hApp] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      subst h1; subst h2; subst h3
      obtain ⟨hj, hIdx⟩ := v4Mut2ParseValidIndApp_spec hT hApp
      exact ⟨hj, hAcc, hIdx⟩

/-- Structural guarantee of strict positivity across BOTH mutual types: any parsed recursive field
targets `j ∈ {0, 1}` (`I_0` or `I_1`) with ZERO occurrences of `I_0` or `I_1` in any higher-order
argument domain `recArgs` or any recursive index `recIdxs`. -/
theorem v4Mut2ParseRecField_spec {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) {fi : Nat} {e : VExpr}
    {recArgs : List VExpr} {j : Nat} {recIdxs : List VExpr}
    (hp : decl.parseRecField fi e = some (recArgs, j, recIdxs)) :
    (j = 0 ∨ j = 1) ∧
    (∀ a ∈ recArgs, v4Mut2HasOcc it0 it1 a = false) ∧
    (∀ idx ∈ recIdxs, v4Mut2HasOcc it0 it1 idx = false) :=
  v4Mut2ParseRecFieldAux_spec hT fi e [] recArgs j recIdxs
    (fun _ hm => False.elim (List.not_mem_nil hm)) hp

/-- Every 2-type mutual inductive declaration is NEVER a K-target (`isK = false`). -/
theorem v4Mut2_not_isKTarget {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) : ¬ decl.IsKTarget := by
  intro hK
  unfold VInductDecl.IsKTarget at hK
  rw [hT] at hK
  exact hK.2

/-- For every 2-type mutual inductive declaration, large elimination holds iff `decl.level` is
not universe zero (`Type u`, e.g. `SigTrie`/`Expr`/`TFlat`/`Wf.below`; `Prop` mutuals like
`Wf`/`WfB` have `largeElim = false`). -/
theorem v4Mut2_canLargeElim_iff {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) :
    decl.CanLargeElim ↔ decl.level.IsNotZero := by
  unfold VInductDecl.CanLargeElim
  rw [hT]
  exact ⟨fun h => h.elim id False.elim, Or.inl⟩

/-- Exact total constructor count and minor-premise index offsets for a 2-type mutual inductive:
`I_0`'s constructors occupy minor indices `0 .. it0.ctors.length - 1`, and `I_1`'s constructors
occupy minor indices `it0.ctors.length .. it0.ctors.length + it1.ctors.length - 1`. -/
theorem v4Mut2_minorIdxOf {decl : VInductDecl} {it0 it1 : VInductType}
    (hT : decl.types = [it0, it1]) (ci : Nat) :
    decl.allCtors.length = it0.ctors.length + it1.ctors.length ∧
    decl.minorIdxOf 0 ci = ci ∧
    decl.minorIdxOf 1 ci = it0.ctors.length + ci := by
  refine ⟨?_, ?_, ?_⟩
  · unfold VInductDecl.allCtors
    rw [hT]
    simp only [VInductDecl.allCtors.go, List.length_append, List.length_map, List.length_nil,
      Nat.add_zero]
  · simp [VInductDecl.minorIdxOf, hT]
  · simp [VInductDecl.minorIdxOf, hT]

/-- Type former expression for one mutual type `it` at explicit universe `Sort u`. -/
@[expose] def v4Mut2IndTypeExpr (decl : VInductDecl) (it : VInductType) (u : VLevel) : VExpr :=
  VExpr.foralls (decl.params ++ it.indices) (.sort u)

/-- Exact Lean `4.38.0` `LkInductiveVal` entry shape installed for one type `it` in a 2-type
mutual block `[lkI0, lkI1]` (`numNested = 0`, `isUnsafe = false`, `all = [lkI0, lkI1]`). -/
@[expose] def v4Mut2LkIndValShape (decl : VInductDecl) (lps : List LkName)
    (lkI0 lkI1 : LkName) (it : VInductType) (lkIt : LkInductiveType)
    (env' : Spec.VEnv) (lkenv' : LkEnv) : Prop :=
  lkNameToVName lkIt.name = it.name ∧
  lkIt.ctors.length = it.ctors.length ∧
  ∃ iv : LkInductiveVal,
    lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
    iv.toConstantVal.name = lkIt.name ∧
    iv.toConstantVal.levelParams = lps ∧
    iv.numParams = decl.numParams ∧
    iv.numIndices = it.indices.length ∧
    iv.all = [lkI0, lkI1] ∧
    iv.ctors = lkIt.ctors.map LkConstructor.name ∧
    iv.numNested = 0 ∧
    iv.isRec = decl.isRec ∧
    iv.isUnsafe = false ∧
    iv.isReflexive = decl.isReflexive ∧
    TrConstVal env' lkenv' iv.toConstantVal ⟨decl.uvars, decl.indTypeExpr it⟩

/-- Exact Lean `4.38.0` `LkConstructorVal` entry shapes installed for every constructor of `it`. -/
@[expose] def v4Mut2LkCtorValShape (decl : VInductDecl) (lps : List LkName)
    (it : VInductType) (lkIt : LkInductiveType)
    (env' : Spec.VEnv) (lkenv' : LkEnv) : Prop :=
  ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
    lkIt.ctors[ci]? = some lkC → it.ctors[ci]? = some vC →
    lkNameToVName lkC.name = vC.name ∧
    ∃ cv : LkConstructorVal,
      lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
      cv.toConstantVal.name = lkC.name ∧
      cv.toConstantVal.levelParams = lps ∧
      cv.induct = lkIt.name ∧
      cv.cidx = ci ∧
      cv.numParams = decl.numParams ∧
      cv.numFields = vC.fields.length ∧
      cv.isUnsafe = false ∧
      TrConstVal env' lkenv' cv.toConstantVal ⟨decl.uvars, decl.ctorTypeExpr it vC⟩

/-- Exact Lean `4.38.0` mutual `LkRecursorVal` entry shape installed for `I_d.rec` (`d ∈ {0, 1}`):
`all = [lkI0, lkI1]`, `numMotives = 2`, `numMinors = it0.ctors.length + it1.ctors.length`,
`k = false`, `isUnsafe = false`, exact iota rules at minor index `ci` (`d = 0`) or
`it0.ctors.length + ci` (`d = 1`), and `TrConstVal` matching `decl.recTypeExpr d it`. -/
@[expose] def v4Mut2LkRecValShape (decl : VInductDecl) (lkI0 lkI1 : LkName)
    (d : Nat) (it0 it1 it : VInductType) (lkIt : LkInductiveType)
    (env' : Spec.VEnv) (lkenv' : LkEnv) : Prop :=
  ∃ rv : LkRecursorVal,
    lkenv'.find? (vNameToLkName it.name.mkRec) = some (.recInfo rv) ∧
    rv.all = [lkI0, lkI1] ∧
    rv.numParams = decl.numParams ∧
    rv.numIndices = it.indices.length ∧
    rv.numMotives = 2 ∧
    rv.numMinors = it0.ctors.length + it1.ctors.length ∧
    rv.k = false ∧
    rv.isUnsafe = false ∧
    rv.rules.length = it.ctors.length ∧
    (∀ (ci : Nat) (lkRule : LkRecursorRule) (lkC : LkConstructor) (vC : VInductCtor),
      rv.rules[ci]? = some lkRule →
      lkIt.ctors[ci]? = some lkC →
      it.ctors[ci]? = some vC →
      let minorIdx := if d = 0 then ci else it0.ctors.length + ci
      let vRule := decl.mkRecRule minorIdx vC
      lkRule.ctor = lkC.name ∧
      lkRule.nfields = vRule.nfields ∧
      ∃ (rhs' rhsTy : VExpr),
        TrExprS env' lkenv' rv.toConstantVal.levelParams .empty lkRule.rhs rhs' ∧
        env'.IsDefEq decl.recUvars [] rhs' vRule.rhs rhsTy) ∧
    TrConstVal env' lkenv' rv.toConstantVal ⟨decl.recUvars, decl.recTypeExpr d it⟩

/-- Complete Lean `4.38.0` environment layout installed by adding a 2-type mutual inductive
`[it0, it1]`: both `InductiveVal`s, all `ConstructorVal`s, and both mutual `RecursorVal`s
(`I_0.rec` and `I_1.rec`). -/
@[expose] def v4Mut2LkEnvSpec (decl : VInductDecl) (it0 it1 : VInductType)
    (lps : List LkName) (lkIt0 lkIt1 : LkInductiveType)
    (env' : Spec.VEnv) (lkenv' : LkEnv) : Prop :=
  v4Mut2LkIndValShape decl lps lkIt0.name lkIt1.name it0 lkIt0 env' lkenv' ∧
  v4Mut2LkIndValShape decl lps lkIt0.name lkIt1.name it1 lkIt1 env' lkenv' ∧
  v4Mut2LkCtorValShape decl lps it0 lkIt0 env' lkenv' ∧
  v4Mut2LkCtorValShape decl lps it1 lkIt1 env' lkenv' ∧
  v4Mut2LkRecValShape decl lkIt0.name lkIt1.name 0 it0 it1 it0 lkIt0 env' lkenv' ∧
  v4Mut2LkRecValShape decl lkIt0.name lkIt1.name 1 it0 it1 it1 lkIt1 env' lkenv'

/-- Any Lean `4.38.0` `AddInduct` step for a 2-type mutual declaration `[lkIt0, lkIt1]` guarantees
`isUnsafe = false`, `isK = false`, `largeElim = true ↔ level.IsNotZero`, and exact
`v4Mut2LkEnvSpec` (`InductiveVal` + `ConstructorVal` + mutual `I_0.rec` & `I_1.rec`). -/
theorem v4Mut2_lkAddInduct_shapes {lkenv lkenv' : LkEnv} {env env' : Spec.VEnv}
    {lps : List LkName} {np : Nat} {lkIt0 lkIt1 : LkInductiveType} {isUnsafe : Bool}
    (hAdd : AddInduct lkenv env lps np [lkIt0, lkIt1] isUnsafe lkenv' env') :
    isUnsafe = false ∧
    lps.Nodup ∧
    ∃ (vd : VInductDecl) (it0 it1 : VInductType),
      vd.types = [it0, it1] ∧
      vd.uvars = lps.length ∧
      vd.numParams = np ∧
      vd.isK = false ∧
      (vd.largeElim = true ↔ vd.level.IsNotZero) ∧
      VEnv.AddDecl env (.induct vd) env' ∧
      v4Mut2LkEnvSpec vd it0 it1 lps lkIt0 lkIt1 env' lkenv' := by
  obtain ⟨hUnsafe, hNodup, vd, hUvars, hNp, hLen, hDecl, _, _, _, hTypes⟩ := hAdd
  cases hT : vd.types with
  | nil => rw [hT] at hLen; simp at hLen
  | cons it0 rest =>
    cases rest with
    | nil => rw [hT] at hLen; simp at hLen
    | cons it1 rest2 =>
      cases rest2 with
      | cons _ _ => rw [hT] at hLen; simp at hLen
      | nil =>
        have hWF : vd.WF env := by cases hDecl; assumption
        have hNotK : vd.isK = false := by
          cases hK : vd.isK with
          | false => rfl
          | true => exact False.elim ((v4Mut2_not_isKTarget hT) (hWF.isK_iff.mp hK))
        have hLE : vd.largeElim = true ↔ vd.level.IsNotZero :=
          hWF.largeElim_iff.trans (v4Mut2_canLargeElim_iff hT)
        have h0 := hTypes 0 lkIt0 it0 rfl (by simp [hT])
        have h1 := hTypes 1 lkIt1 it1 rfl (by simp [hT])
        obtain ⟨hNm0, hCLen0, _, ⟨iv0, hIv0⟩, hCtor0, ⟨rv0, hRv0⟩⟩ := h0
        obtain ⟨hNm1, hCLen1, _, ⟨iv1, hIv1⟩, hCtor1, ⟨rv1, hRv1⟩⟩ := h1
        have hAllC := (v4Mut2_minorIdxOf hT 0).1
        refine ⟨hUnsafe, hNodup, vd, it0, it1, hT, hUvars, hNp, hNotK, hLE, hDecl, ?_, ?_,
          ?_, ?_, ?_, ?_⟩
        · refine ⟨hNm0, hCLen0, iv0, hIv0.1, hIv0.2.1, hIv0.2.2.1,
            hIv0.2.2.2.1.trans hNp.symm, hIv0.2.2.2.2.1, ?_, hIv0.2.2.2.2.2.2.1,
            hIv0.2.2.2.2.2.2.2.1, hIv0.2.2.2.2.2.2.2.2.1, hIv0.2.2.2.2.2.2.2.2.2.1,
            hIv0.2.2.2.2.2.2.2.2.2.2.1, hIv0.2.2.2.2.2.2.2.2.2.2.2⟩
          simpa using hIv0.2.2.2.2.2.1
        · refine ⟨hNm1, hCLen1, iv1, hIv1.1, hIv1.2.1, hIv1.2.2.1,
            hIv1.2.2.2.1.trans hNp.symm, hIv1.2.2.2.2.1, ?_, hIv1.2.2.2.2.2.2.1,
            hIv1.2.2.2.2.2.2.2.1, hIv1.2.2.2.2.2.2.2.2.1, hIv1.2.2.2.2.2.2.2.2.2.1,
            hIv1.2.2.2.2.2.2.2.2.2.2.1, hIv1.2.2.2.2.2.2.2.2.2.2.2⟩
          simpa using hIv1.2.2.2.2.2.1
        · intro ci lkC vC hlk hv
          obtain ⟨hCNm, _, cv, hCv⟩ := hCtor0 ci lkC vC hlk hv
          exact ⟨hCNm, cv, hCv.1, hCv.2.1, hCv.2.2.1, hCv.2.2.2.1, hCv.2.2.2.2.1,
            hCv.2.2.2.2.2.1.trans hNp.symm, hCv.2.2.2.2.2.2.1, hCv.2.2.2.2.2.2.2.1,
            hCv.2.2.2.2.2.2.2.2⟩
        · intro ci lkC vC hlk hv
          obtain ⟨hCNm, _, cv, hCv⟩ := hCtor1 ci lkC vC hlk hv
          exact ⟨hCNm, cv, hCv.1, hCv.2.1, hCv.2.2.1, hCv.2.2.2.1, hCv.2.2.2.2.1,
            hCv.2.2.2.2.2.1.trans hNp.symm, hCv.2.2.2.2.2.2.1, hCv.2.2.2.2.2.2.2.1,
            hCv.2.2.2.2.2.2.2.2⟩
        · rcases hRv0 with ⟨rFind, rAll, rNp, rNi, rMot, rMin, rK, rUns, rRLen, rRules, rTr⟩
          refine ⟨rv0, rFind, ?_, rNp.trans hNp.symm, rNi, ?_, ?_, ?_, rUns, rRLen, ?_, rTr⟩
          · simpa using rAll
          · simpa [hT] using rMot
          · simpa [hAllC] using rMin
          · simpa [hNotK] using rK
          · intro ci lkRule lkC vC hR hlk hv
            have hRule := rRules ci lkRule lkC vC hR hlk hv
            have hm0 := (v4Mut2_minorIdxOf hT ci).2.1
            simpa [hm0] using hRule
        · rcases hRv1 with ⟨rFind, rAll, rNp, rNi, rMot, rMin, rK, rUns, rRLen, rRules, rTr⟩
          refine ⟨rv1, rFind, ?_, rNp.trans hNp.symm, rNi, ?_, ?_, ?_, rUns, rRLen, ?_, rTr⟩
          · simpa using rAll
          · simpa [hT] using rMot
          · simpa [hAllC] using rMin
          · simpa [hNotK] using rK
          · intro ci lkRule lkC vC hR hlk hv
            have hRule := rRules ci lkRule lkC vC hR hlk hv
            have hm1 := (v4Mut2_minorIdxOf hT ci).2.2
            simpa [hm1] using hRule

/-- Exact Layer-1A constant table installed by `decl.addInduct env` for any WF 2-type mutual
declaration: `I_0`, `I_1`, all constructors of `it0` and `it1`, and BOTH mutual recursors
`I_0.rec` and `I_1.rec`. -/
theorem v4Mut2_addInduct_const_shapes {env : Spec.VEnv} {decl : VInductDecl}
    {it0 it1 : VInductType} (hT : decl.types = [it0, it1]) (hwf : decl.WF env) :
    (decl.addInduct env).constants it0.name = some ⟨decl.uvars, decl.indTypeExpr it0⟩ ∧
    (decl.addInduct env).constants it1.name = some ⟨decl.uvars, decl.indTypeExpr it1⟩ ∧
    (∀ ci (hci : ci < it0.ctors.length),
      (decl.addInduct env).constants it0.ctors[ci].name =
        some ⟨decl.uvars, decl.ctorTypeExpr it0 it0.ctors[ci]⟩) ∧
    (∀ ci (hci : ci < it1.ctors.length),
      (decl.addInduct env).constants it1.ctors[ci].name =
        some ⟨decl.uvars, decl.ctorTypeExpr it1 it1.ctors[ci]⟩) ∧
    (decl.addInduct env).constants it0.name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr 0 it0⟩ ∧
    (decl.addInduct env).constants it1.name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr 1 it1⟩ := by
  obtain ⟨hInd, hCtor, hRec⟩ := addInduct_const_lookup hwf
  have hd0 : 0 < decl.types.length := by simp [hT]
  have hd1 : 1 < decl.types.length := by simp [hT]
  have hElem0 : decl.types[0]'hd0 = it0 := by simp [hT]
  have hElem1 : decl.types[1]'hd1 = it1 := by simp [hT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hElem0] using hInd 0 hd0
  · simpa [hElem1] using hInd 1 hd1
  · intro ci hci
    have hci' : ci < (decl.types[0]'hd0).ctors.length := by simpa [hElem0] using hci
    simpa [hElem0] using hCtor 0 hd0 ci hci'
  · intro ci hci
    have hci' : ci < (decl.types[1]'hd1).ctors.length := by simpa [hElem1] using hci
    simpa [hElem1] using hCtor 1 hd1 ci hci'
  · simpa [hElem0] using hRec 0 hd0
  · simpa [hElem1] using hRec 1 hd1

/-! ## 2. `V4Mut2IndSpecOk` Validity Predicate & General Soundness Theorems -/

/-- Recursive `Prop` predicate (ZERO new `inductive`/`structure`!) for well-typedness, universe
constraints, and 2-type mutual strict positivity of a constructor's field telescope. -/
@[expose] def v4Mut2CtorFieldsWF (decl : VInductDecl) (it0 it1 : VInductType)
    (envInd : Spec.VEnv) : Nat → List VExpr → List VExpr → List VLevel → Prop
  | _, _, [], [] => True
  | fi, Γ, F :: Fs, u :: us =>
    u.WF decl.uvars ∧
    (u.LE decl.level ∨ decl.level.IsZero) ∧
    envInd.HasType decl.uvars Γ F (.sort u) ∧
    v4Mut2IsPosField decl it0 it1 fi F ∧
    v4Mut2CtorFieldsWF decl it0 it1 envInd (fi + 1) (F :: Γ) Fs us
  | _, _, _, _ => False

/-- Universe-bounded (`InBound`) recursive `Prop` predicate for constructor fields of a 2-type
mutual inductive at universe valuation `v`. -/
@[expose] def v4Mut2CtorFieldsWFB (InBound : Nat → Prop) (bud : VBudget) (decl : VInductDecl)
    (it0 it1 : VInductType) (envInd : Spec.VEnv) (v : Nat → Nat) :
    Nat → List VExpr → List VExpr → List VLevel → Prop
  | _, _, [], [] => True
  | fi, Γ, F :: Fs, u :: us =>
    u.WF decl.uvars ∧
    (u.LE decl.level ∨ decl.level.IsZero) ∧
    InBound (u.eval v) ∧
    HasTypeB InBound bud envInd decl.uvars v Γ F (.sort u) ∧
    v4Mut2IsPosField decl it0 it1 fi F ∧
    v4Mut2CtorFieldsWFB InBound bud decl it0 it1 envInd v (fi + 1) (F :: Γ) Fs us
  | _, _, _, _ => False

/-- Convert `v4Mut2CtorFieldsWF` to kernel `VCtorFieldsWF`. -/
theorem v4Mut2CtorFieldsWF_to_spec {decl : VInductDecl} {it0 it1 : VInductType}
    {envInd : Spec.VEnv} (hT : decl.types = [it0, it1]) :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      v4Mut2CtorFieldsWF decl it0 it1 envInd fi Γ fs us →
      VCtorFieldsWF decl envInd fi Γ fs us
  | _, _, [], [], _ => .nil
  | fi, _, F :: _, _ :: _, ⟨huWF, huLE, hTy, hPos, hRest⟩ =>
    .cons huWF huLE hTy ((v4Mut2IsPosField_iff_isPosField hT fi F).mp hPos)
      (v4Mut2CtorFieldsWF_to_spec hT hRest)
  | _, _, [], _ :: _, h => False.elim h
  | _, _, _ :: _, [], h => False.elim h

/-- Convert `v4Mut2CtorFieldsWFB` to universe-bounded kernel `VCtorFieldsWFB`. -/
theorem v4Mut2CtorFieldsWFB_to_spec {InBound : Nat → Prop} {bud : VBudget} {decl : VInductDecl}
    {it0 it1 : VInductType} {envInd : Spec.VEnv} {v : Nat → Nat}
    (hT : decl.types = [it0, it1]) :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      v4Mut2CtorFieldsWFB InBound bud decl it0 it1 envInd v fi Γ fs us →
      VCtorFieldsWFB InBound bud decl envInd v fi Γ fs us
  | _, _, [], [], _ => .nil
  | fi, _, F :: _, _ :: _, ⟨huWF, huLE, huB, hTy, hPos, hRest⟩ =>
    .cons huWF huLE huB hTy ((v4Mut2IsPosField_iff_isPosField hT fi F).mp hPos)
      (v4Mut2CtorFieldsWFB_to_spec hT hRest)
  | _, _, [], _ :: _, h => False.elim h
  | _, _, _ :: _, [], h => False.elim h

/-- Exact `SimpleInductV4` 2-type mutual inductive validity predicate (ZERO new open structures!):
- `numTypes = 2` (`decl.types = [it0, it1]`), `numNested = 0`, `isUnsafe = false`,
- shared `np = decl.numParams` parameter telescope (`decl.params`),
- explicit universe bounds `Sort u0` / `Sort u1` (`u0 = u1 = decl.level`, `InBound`),
- exact 2-type mutual elimination & K-target gates (`largeElim ↔ level.IsNotZero`, `isK = false`),
- strict positivity across BOTH `I_0` and `I_1` in every constructor field of both `it0` and `it1`,
- synthesized types, ctors, and mutual recursors `I_0.rec` & `I_1.rec` closed (`decl.SynthClosed`),
- universe-bounded (`InBound`) telescope, field, and index well-typedness for all valid `okInd`
  universe valuations. -/
@[expose] def V4Mut2IndSpecOk (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (decl : VInductDecl) (it0 it1 : VInductType) (u0 u1 : VLevel)
    (numNested : Nat) (isUnsafe : Bool) (okInd : List Nat → Prop) : Prop :=
  decl.types = [it0, it1] ∧
  numNested = 0 ∧
  isUnsafe = false ∧
  u0 = decl.level ∧
  u1 = decl.level ∧
  u0.WF decl.uvars ∧
  u1.WF decl.uvars ∧
  (decl.largeElim = true ↔ decl.level.IsNotZero) ∧
  decl.isK = false ∧
  decl.allDeclaredNames.Nodup ∧
  (∀ nm ∈ decl.allDeclaredNames, env.constants nm = none) ∧
  VTelescopeWF env decl.uvars [] decl.params ∧
  VTelescopeWF env decl.uvars decl.params.reverse it0.indices ∧
  VTelescopeWF env decl.uvars decl.params.reverse it1.indices ∧
  (∀ c ∈ it0.ctors,
    v4Mut2CtorFieldsWF decl it0 it1 (decl.addIndTypes env) 0 decl.params.reverse
      c.fields c.fieldSorts ∧
    (∀ idx ∈ c.indices, v4Mut2HasOcc it0 it1 idx = false) ∧
    VIndexArgsWF (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
      (c.fields.reverse ++ decl.params.reverse) [] c.indices it0.indices) ∧
  (∀ c ∈ it1.ctors,
    v4Mut2CtorFieldsWF decl it0 it1 (decl.addIndTypes env) 0 decl.params.reverse
      c.fields c.fieldSorts ∧
    (∀ idx ∈ c.indices, v4Mut2HasOcc it0 it1 idx = false) ∧
    VIndexArgsWF (decl.addIndTypes env) decl.uvars decl.numParams c.fields.length
      (c.fields.reverse ++ decl.params.reverse) [] c.indices it1.indices) ∧
  decl.SynthClosed ∧
  (∀ us, us.length = decl.uvars → okInd us →
    let v := fun i => us.getD i 0
    let budInd := addIndTypesBudget bud decl okInd
    InBound (u0.eval v) ∧ InBound (u1.eval v) ∧
    VTelescopeWFB InBound bud env decl.uvars v [] decl.params ∧
    VTelescopeWFB InBound bud env decl.uvars v decl.params.reverse it0.indices ∧
    VTelescopeWFB InBound bud env decl.uvars v decl.params.reverse it1.indices ∧
    (∀ c ∈ it0.ctors,
      v4Mut2CtorFieldsWFB InBound budInd decl it0 it1 (decl.addIndTypes env) v 0
        decl.params.reverse c.fields c.fieldSorts ∧
      VIndexArgsWFB InBound budInd (decl.addIndTypes env) decl.uvars decl.numParams
        c.fields.length v (c.fields.reverse ++ decl.params.reverse) [] c.indices it0.indices) ∧
    (∀ c ∈ it1.ctors,
      v4Mut2CtorFieldsWFB InBound budInd decl it0 it1 (decl.addIndTypes env) v 0
        decl.params.reverse c.fields c.fieldSorts ∧
      VIndexArgsWFB InBound budInd (decl.addIndTypes env) decl.uvars decl.numParams
        c.fields.length v (c.fields.reverse ++ decl.params.reverse) [] c.indices it1.indices))

/-- **General 2-Type Mutual `InductWFB` Soundness**: any `VInductDecl` satisfying
`V4Mut2IndSpecOk` satisfies kernel `InductWFB` (with `0` edits to `Spec/`). -/
theorem v4Mut2Ind_inductWFB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {decl : VInductDecl} {it0 it1 : VInductType} {u0 u1 : VLevel}
    {numNested : Nat} {isUnsafe : Bool} {okInd : List Nat → Prop}
    (hSpec : V4Mut2IndSpecOk InBound bud env decl it0 it1 u0 u1 numNested isUnsafe okInd) :
    InductWFB InBound bud env decl okInd := by
  obtain ⟨hT, _, _, hu0Eq, _, hu0WF, _, hLE, hIsK, hNodup, hFresh, hParams,
    hIdx0, hIdx1, hCt0, hCt1, hSynth, hBounded⟩ := hSpec
  have hLvlWF : decl.level.WF decl.uvars := hu0Eq ▸ hu0WF
  have hWF : decl.WF env := {
    nonempty := by rw [hT]; exact List.cons_ne_nil _ _
    level_wf := hLvlWF
    names_nodup := hNodup
    names_fresh := hFresh
    params_wf := hParams
    indices_wf := by
      intro it hit
      rw [hT] at hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact hIdx0
      · exact hIdx1
    ctors_wf := by
      intro it hit c hc
      rw [hT] at hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · obtain ⟨hFs, hNoOcc, hIArgs⟩ := hCt0 c hc
        exact ⟨v4Mut2CtorFieldsWF_to_spec hT hFs,
          fun idx hmem => by rw [v4Mut2HasOcc_eq_hasIndOcc hT]; exact hNoOcc idx hmem, hIArgs⟩
      · obtain ⟨hFs, hNoOcc, hIArgs⟩ := hCt1 c hc
        exact ⟨v4Mut2CtorFieldsWF_to_spec hT hFs,
          fun idx hmem => by rw [v4Mut2HasOcc_eq_hasIndOcc hT]; exact hNoOcc idx hmem, hIArgs⟩
    largeElim_iff := hLE.trans (v4Mut2_canLargeElim_iff hT).symm
    isK_iff := ⟨fun h => by rw [hIsK] at h; exact Bool.noConfusion h,
      fun h => False.elim ((v4Mut2_not_isKTarget hT) h)⟩
    synth_closed := hSynth
  }
  refine ⟨hWF, fun us hus hOk => ?_⟩
  obtain ⟨hu0B, _, hParamsB, hIdx0B, hIdx1B, hCt0B, hCt1B⟩ := hBounded us hus hOk
  refine ⟨hu0Eq ▸ hu0B, hParamsB, ?_, ?_⟩
  · intro it hit
    rw [hT] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact hIdx0B
    · exact hIdx1B
  · intro it hit c hc
    rw [hT] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · obtain ⟨hFsB, hIArgsB⟩ := hCt0B c hc
      exact ⟨v4Mut2CtorFieldsWFB_to_spec hT hFsB, hIArgsB⟩
    · obtain ⟨hFsB, hIArgsB⟩ := hCt1B c hc
      exact ⟨v4Mut2CtorFieldsWFB_to_spec hT hFsB, hIArgsB⟩

/-- Direct `HasTypeB` `Sort 0..8` consistency from `WFStd3CastB` via the `boundedHierarchy8`
`EnvModel` (`0` `OmegaInaccessible`, `<= std3`). -/
theorem v4Mut2_wfStd3CastB_hasTypeB_consistent {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  rintro ⟨t, ht⟩
  obtain ⟨hcl, _, _, M, hM, _, hhooks, _, _⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwf
  have hsd := ht.sound hcl hM .nil
  have hCanF : M.val stdFalseName [] = boundedHierarchy8.propFalse :=
    hhooks.2.2.2.2 (by rw [hFalse]; rfl)
  have hTyEq : evalExpr boundedHierarchy8 M (fun _ => 0) [] (.const stdFalseName []) =
      boundedHierarchy8.propFalse := by
    simp only [evalExpr, List.map_nil, hCanF]
  rw [hTyEq] at hsd
  have hmem := boundedHierarchy8.isSetoid_propFalse.sEq_mem_left hsd.2.2
  rw [SemHierarchy.propFalse, SemHierarchy.sDisc, boundedHierarchy8.car_mkSetoid] at hmem
  exact boundedHierarchy8.not_mem_empty _ hmem

/-- **Master General Soundness Theorem for 2-Type Mutual Inductives** (`0` `OmegaInaccessible`,
`<= std3`): adding ANY `V4Mut2IndSpecOk` 2-type mutual `VInductDecl` to ANY `WFStd3CastB` env:
1. proves `InductWFB`,
2. preserves `WFStd3CastB (fun k => k ≤ 8)`,
3. yields a full 5-part `EnvModel boundedHierarchy8`,
4. proves BOTH `HasTypeCastB` and `HasTypeB` `Sort 0..8` `False`-consistency, and
5. installs exact `I_0`, `I_1`, `I_0.rec`, and `I_1.rec` constants in `env'`. -/
theorem v4Mut2Ind_wfStd3CastB_model_and_consistent
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {decl : VInductDecl} {it0 it1 : VInductType} {u0 u1 : VLevel}
    {numNested : Nat} {isUnsafe : Bool} {okInd : List Nat → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hSpec : V4Mut2IndSpecOk (fun k => k ≤ 8) budSub env decl it0 it1 u0 u1
      numNested isUnsafe okInd)
    (hStd : RespectsStdHooks (.induct decl))
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub decl okInd
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud decl okInd
    let env' := decl.addInduct env
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx
    InductWFB (fun k => k ≤ 8) budSub env decl okInd ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 bud' env' M ∧ DefEqSubtermOk boundedHierarchy8 budSub' env' M ∧
      HasAllStdHooks boundedHierarchy8 env' M ∧ DefEqSemHasType boundedHierarchy8 bud' env' M ∧
      OneCtorProjSem boundedHierarchy8 bud' env' M oc') ∧
    (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    env'.constants it0.name = some ⟨decl.uvars, v4Mut2IndTypeExpr decl it0 u0⟩ ∧
    env'.constants it1.name = some ⟨decl.uvars, v4Mut2IndTypeExpr decl it1 u1⟩ ∧
    env'.constants it0.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr 0 it0⟩ ∧
    env'.constants it1.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr 1 it1⟩ := by
  have hwfb := v4Mut2Ind_inductWFB hSpec
  have hT : decl.types = [it0, it1] := hSpec.1
  have hu0 : u0 = decl.level := hSpec.2.2.2.1
  have hu1 : u1 = decl.level := hSpec.2.2.2.2.1
  have hwf' : WFStd3CastB (fun k => k ≤ 8)
      (addInductBudget (InBound := fun k => k ≤ 8) budSub decl okInd)
      (addInductBudget (InBound := fun k => k ≤ 8) bud decl okInd)
      (decl.addInduct env) _ := .decl hwf (.induct hwfb hStd)
  have hFalse' := (VInductDecl.le_addInduct hwfb.wf).1 stdFalseName _ hFalse
  obtain ⟨_, _, _, M, hM, hSub, hHooks, hDef, h1c⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwf'
  obtain ⟨hI0, hI1, _, _, hR0, hR1⟩ := v4Mut2_addInduct_const_shapes hT hwfb.wf
  refine ⟨hwfb, hwf', ⟨M, hM, hSub, hHooks, hDef, h1c⟩,
    wfStd3CastB_consistent_bounded hwf' hFalse',
    v4Mut2_wfStd3CastB_hasTypeB_consistent hwf' hFalse',
    ?_, ?_, hR0, hR1⟩
  · rw [hu0]; exact hI0
  · rw [hu1]; exact hI1

/-! ## 3. Negative-Occurrence Rejection Gate (`A | mk : (B → Prop) → A`, `B | mk : A → B`) -/

/-- Fresh tag-90 name for negative-occurrence counterexample type `A`. -/
@[expose] def v4NameNegA : VName := v3TagName 90 [78, 101, 103, 65]

/-- Fresh tag-91 name for negative-occurrence counterexample type `B`. -/
@[expose] def v4NameNegB : VName := v3TagName 91 [78, 101, 103, 66]

/-- Counterexample type `A : Prop` with mutually-negative constructor `A.mk : (B → Prop) → A`. -/
@[expose] def v4NegAType : VInductType :=
  { name := v4NameNegA, indices := []
  , ctors :=
    [ { name := v4NameNegA.appendStr "mk"
      , fields := [.forallE (.const v4NameNegB []) (.sort .zero)]
      , fieldSorts := [.succ .zero]
      , indices := [] } ] }

/-- Counterexample type `B : Prop` with positive constructor `B.mk : A → B`. -/
@[expose] def v4NegBType : VInductType :=
  { name := v4NameNegB, indices := []
  , ctors :=
    [ { name := v4NameNegB.appendStr "mk"
      , fields := [.const v4NameNegA []]
      , fieldSorts := [.zero]
      , indices := [] } ] }

/-- Mutually-negative 2-type inductive pair (`A | mk : (B → Prop) → A`, `B | mk : A → B`) in
`Prop` — universe constraints pass impredicatively, so ONLY strict positivity blocks the
Russell/Girard paradox! -/
@[expose] def v4Mut2NegMutualDecl : VInductDecl :=
  { uvars := 0, params := [], level := .zero, largeElim := false, isK := false
  , types := [v4NegAType, v4NegBType] }

/-- **Negative-Occurrence Rejection Lemma** (`isForall = false`, `0` hypotheses): explicitly proves
that the mutually-negative pair (`A | mk : (B → Prop) → A`, `B | mk : A → B`) is rejected by
`v4Mut2IsPosField`, `VInductDecl.IsPosField`, `VInductDecl.WF`, and `V4Mut2IndSpecOk` in EVERY
environment and EVERY universe bound! -/
theorem v4Mut2Ind_rejects_neg_mutual :
    v4Mut2HasOcc v4NegAType v4NegBType (.forallE (.const v4NameNegB []) (.sort .zero)) = true ∧
    v4Mut2NegMutualDecl.parseRecField 0 (.forallE (.const v4NameNegB []) (.sort .zero)) = none ∧
    ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
        (.forallE (.const v4NameNegB []) (.sort .zero)) ∧
    ¬ v4Mut2NegMutualDecl.IsPosField 0 (.forallE (.const v4NameNegB []) (.sort .zero)) ∧
    (∀ env, ¬ v4Mut2NegMutualDecl.WF env) ∧
    (∀ (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (okInd : List Nat → Prop),
      ¬ V4Mut2IndSpecOk InBound bud env v4Mut2NegMutualDecl v4NegAType v4NegBType
          .zero .zero 0 false okInd) := by
  have hOcc : v4Mut2HasOcc v4NegAType v4NegBType
      (.forallE (.const v4NameNegB []) (.sort .zero)) = true := by decide
  have hParse : v4Mut2NegMutualDecl.parseRecField 0
      (.forallE (.const v4NameNegB []) (.sort .zero)) = none := by decide
  have hNotPosV4 : ¬ v4Mut2IsPosField v4Mut2NegMutualDecl v4NegAType v4NegBType 0
      (.forallE (.const v4NameNegB []) (.sort .zero)) := by
    intro h
    rcases h with h1 | h2
    · rw [hOcc] at h1; exact Bool.noConfusion h1
    · rw [hParse] at h2; exact Bool.noConfusion h2
  have hNotPos : ¬ v4Mut2NegMutualDecl.IsPosField 0
      (.forallE (.const v4NameNegB []) (.sort .zero)) :=
    fun h => hNotPosV4 ((v4Mut2IsPosField_iff_isPosField rfl 0 _).mpr h)
  have hNotWF : ∀ env, ¬ v4Mut2NegMutualDecl.WF env := by
    intro env hwf
    have hCt := (hwf.ctors_wf v4NegAType (by simp [v4Mut2NegMutualDecl])
      { name := v4NameNegA.appendStr "mk"
      , fields := [.forallE (.const v4NameNegB []) (.sort .zero)]
      , fieldSorts := [.succ .zero]
      , indices := [] } (by simp [v4NegAType])).1
    cases hCt with
    | cons _ _ _ hPos _ => exact hNotPos hPos
  have hNotSpec : ∀ (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
      (okInd : List Nat → Prop),
      ¬ V4Mut2IndSpecOk InBound bud env v4Mut2NegMutualDecl v4NegAType v4NegBType
          .zero .zero 0 false okInd :=
    fun _ _ env _ hSpec => hNotWF env (v4Mut2Ind_inductWFB hSpec).wf
  exact ⟨hOcc, hParse, hNotPosV4, hNotPos, hNotWF, hNotSpec⟩

/-! ## 4. Reusable Helper Lemmas for Concrete 2-Type Mutual Witnesses -/

/-- Lookup of a `0`-universe constant in `env` yields `HasTypeB` at any `Γ` when budgeted. -/
theorem v4Mut2_hasTypeB_const0 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {v : Nat → Nat} {Γ : List VExpr} {nm : VName} {ty : VExpr}
    (hLk : env.constants nm = some ⟨0, ty⟩)
    (hOk : bud.okConst nm []) :
    HasTypeB InBound bud env 0 v Γ (.const nm []) (ty.instL []) :=
  IsDefEqB.constDF (InBound := InBound) (bud := bud) (env := env) (U := 0) (v := v)
    (Γ := Γ) (c := nm) (ci := ⟨0, ty⟩) (ls1 := []) (ls2 := [])
    hLk rfl rfl (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun _ hm => False.elim (List.not_mem_nil hm)) .nil (by simpa using hOk)

/-- Exact lookup of `I_0` and `I_1` inside `decl.addIndTypes env` when `it0.name ≠ it1.name`. -/
theorem v4Mut2_addIndTypes_lookup {env : Spec.VEnv} {decl : VInductDecl}
    {it0 it1 : VInductType} (hT : decl.types = [it0, it1]) (hne : it0.name ≠ it1.name) :
    (decl.addIndTypes env).constants it0.name = some ⟨decl.uvars, decl.indTypeExpr it0⟩ ∧
    (decl.addIndTypes env).constants it1.name = some ⟨decl.uvars, decl.indTypeExpr it1⟩ := by
  refine ⟨?_, ?_⟩
  · simp [VInductDecl.addIndTypes, hT, Spec.VEnv.addConstRaw, hne]
  · simp [VInductDecl.addIndTypes, hT, Spec.VEnv.addConstRaw]

/-- Preservation of any existing `env` constant lookup in `decl.addIndTypes env` when its name is
neither `it0.name` nor `it1.name`. -/
theorem v4Mut2_addIndTypes_lookup_old {env : Spec.VEnv} {decl : VInductDecl}
    {it0 it1 : VInductType} (hT : decl.types = [it0, it1]) {nm : VName} {ci : VConstant}
    (hLk : env.constants nm = some ci) (hne0 : nm ≠ it0.name) (hne1 : nm ≠ it1.name) :
    (decl.addIndTypes env).constants nm = some ci := by
  simp [VInductDecl.addIndTypes, hT, Spec.VEnv.addConstRaw, hne0, hne1, hLk]

/-- Budget membership inside `addIndTypesBudget bud decl okInd` for `I_0`, `I_1`, and old names. -/
theorem v4Mut2_addIndTypesBudget_ok {bud : VBudget} {decl : VInductDecl}
    {it0 it1 : VInductType} {okInd : List Nat → Prop} (hT : decl.types = [it0, it1]) :
    (∀ us, okInd us → (addIndTypesBudget bud decl okInd).okConst it0.name us) ∧
    (∀ us, okInd us → (addIndTypesBudget bud decl okInd).okConst it1.name us) ∧
    (∀ nm us, nm ≠ it0.name → nm ≠ it1.name → bud.okConst nm us →
      (addIndTypesBudget bud decl okInd).okConst nm us) := by
  refine ⟨?_, ?_, ?_⟩
  · intro us hOk
    simp [addIndTypesBudget, VInductDecl.indNames, hT, hOk]
  · intro us hOk
    simp [addIndTypesBudget, VInductDecl.indNames, hT, hOk]
  · intro nm us h0 h1 hOk
    have hn : (decl.indNames.contains nm) = false := by
      simp [VInductDecl.indNames, hT, h0, h1]
    dsimp only [addIndTypesBudget]
    rw [hn]
    exact hOk

/-- General `VLookup` helper for bound variable `0` in a context telescope. -/
theorem v4Mut2_hasTypeB_bvar0 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {A : VExpr} {Γ : List VExpr} :
    HasTypeB InBound bud env U v (A :: Γ) (.bvar 0) A.lift :=
  .bvar .zero

/-- Bound variable `1` typing helper (`(A1 :: A0 :: Γ)`). -/
theorem v4Mut2_hasTypeB_bvar1 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {A1 A0 : VExpr} {Γ : List VExpr} :
    HasTypeB InBound bud env U v (A1 :: A0 :: Γ) (.bvar 1) A0.lift.lift :=
  .bvar (.succ .zero)

/-- Bound variable `2` typing helper (`(A2 :: A1 :: A0 :: Γ)`). -/
theorem v4Mut2_hasTypeB_bvar2 {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {A2 A1 A0 : VExpr} {Γ : List VExpr} :
    HasTypeB InBound bud env U v (A2 :: A1 :: A0 :: Γ) (.bvar 2) A0.lift.lift.lift :=
  .bvar (.succ (.succ .zero))

/-- Canonical nullary constructor name `MiniName.mk` used as a concrete index value. -/
@[expose] def v4NameMiniNameMk : VName := v3NameMiniName.appendStr "mk"

/-- Disjointness of a numeric-root name `nm` from `decl.allDeclaredNames` by tag inequality. -/
theorem v4NotMem_of_tag_ne {decl : VInductDecl} {nm : VName} {tag : Nat}
    (hNm : v3NameRoot nm = .num .anonymous tag)
    (hDecl : ∀ x ∈ decl.allDeclaredNames, ∃ t, v3NameRoot x = .num .anonymous t ∧ t ≠ tag) :
    nm ∉ decl.allDeclaredNames :=
  v3NotMem_of_root fun x hx => by
    obtain ⟨t, hxt, hne⟩ := hDecl x hx
    rw [hNm, hxt]
    intro hEq
    exact hne (by injection hEq with _ h1; exact h1.symm)

/-- Generic `allDeclaredNames.Nodup` helper for 2-type mutuals with distinct root tags `t0 ≠ t1`. -/
theorem v4Mut2_nodup_of_tags {decl : VInductDecl} {it0 it1 : VInductType}
    {t0 t1 : Nat} {s0 s1 : List String}
    (hT : decl.types = [it0, it1]) (hne : t0 ≠ t1)
    (hr0 : v3NameRoot it0.name = .num .anonymous t0)
    (hr1 : v3NameRoot it1.name = .num .anonymous t1)
    (ha0 : ∀ s, v3NameRoot (it0.name.appendStr s) = v3NameRoot it0.name)
    (ha1 : ∀ s, v3NameRoot (it1.name.appendStr s) = v3NameRoot it1.name)
    (hc0 : it0.ctors.map VInductCtor.name = s0.map it0.name.appendStr)
    (hc1 : it1.ctors.map VInductCtor.name = s1.map it1.name.appendStr)
    (hd0 : ("rec" :: s0).Nodup) (hd1 : ("rec" :: s1).Nodup) :
    decl.allDeclaredNames.Nodup :=
  v3AllDeclaredNames_nodup_of_tags
    (by simp [hT, hr0, hr1, hne])
    (fun it hit => by
      rw [hT] at hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact ⟨s0, hc0, hd0⟩
      · exact ⟨s1, hc1, hd1⟩)
    (fun it hit s => by
      rw [hT] at hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact ha0 s
      · exact ha1 s)

/-- Root-tag classification of all declared names of a 2-type mutual declaration. -/
theorem v4Mut2_roots_of_tags {decl : VInductDecl} {it0 it1 : VInductType} {t0 t1 : Nat}
    (hT : decl.types = [it0, it1])
    (hr0 : v3NameRoot it0.name = .num .anonymous t0)
    (hr1 : v3NameRoot it1.name = .num .anonymous t1)
    (hc0 : ∀ c ∈ it0.ctors, v3NameRoot c.name = .num .anonymous t0)
    (hc1 : ∀ c ∈ it1.ctors, v3NameRoot c.name = .num .anonymous t1)
    (hrec0 : v3NameRoot it0.name.mkRec = .num .anonymous t0)
    (hrec1 : v3NameRoot it1.name.mkRec = .num .anonymous t1) :
    ∀ nm ∈ decl.allDeclaredNames,
      v3NameRoot nm = .num .anonymous t0 ∨ v3NameRoot nm = .num .anonymous t1 := by
  intro nm hnm
  simp only [VInductDecl.allDeclaredNames, hT, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with ((⟨it, (rfl | rfl), rfl⟩ | ⟨it, (rfl | rfl), c, hc, rfl⟩) |
      ⟨it, (rfl | rfl), rfl⟩)
  · exact Or.inl hr0
  · exact Or.inr hr1
  · exact Or.inl (hc0 c hc)
  · exact Or.inr (hc1 c hc)
  · exact Or.inl hrec0
  · exact Or.inr hrec1

/-- Exact lookup and budget membership for `MiniName.mk : MiniName` in `v3BaseEnv` / `v3BaseBud`. -/
theorem v4BaseEnv_miniNameMk_lookup :
    v3BaseEnv.constants v4NameMiniNameMk = some ⟨0, .const v3NameMiniName []⟩ ∧
    v3BaseBud.okConst v4NameMiniNameMk [] := by
  refine ⟨?_, ?_⟩
  · have hNotF : ∀ nm ∈ v3PayloadsDecl.allDeclaredNames,
        (canonFalseDecl.addInduct Spec.VEnv.empty).constants nm = none := by
      intro nm hnm
      have hr : ∃ tag, v3NameRoot nm = .num .anonymous tag := by
        simp only [VInductDecl.allDeclaredNames, v3PayloadsDecl, List.mem_append, List.mem_map,
          List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with ((⟨_, ⟨_, (rfl | rfl | rfl | rfl), rfl⟩, rfl⟩ |
            ⟨_, ⟨_, (rfl | rfl | rfl | rfl), rfl⟩, _, hc, rfl⟩) |
            ⟨_, ⟨_, (rfl | rfl | rfl | rfl), rfl⟩, rfl⟩)
        all_goals
          try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc)
          exact ⟨_, rfl⟩
      obtain ⟨_, hr⟩ := hr
      apply v3AddInduct_const_none_of_not_mem rfl
      exact v3NotMem_of_root fun x hx => by
        simp [VInductDecl.allDeclaredNames, canonFalseDecl] at hx
        rw [hr]; rcases hx with rfl | rfl <;> (intro h; cases h)
    have hPWF : v3PayloadsDecl.WF (canonFalseDecl.addInduct Spec.VEnv.empty) :=
      { nonempty := by decide
      , level_wf := trivial
      , names_fresh := hNotF
      , params_wf := .nil
      , names_nodup := v3AllDeclaredNames_nodup_of_tags (by simp [v3PayloadsDecl, v3NameRoot,
          v3NameMiniSourceInfo, v3NameMiniName, v3NameMiniString, v3NameMiniPreresolved, v3TagName])
          (fun it hit => by
            simp only [v3PayloadsDecl, List.mem_map, List.mem_cons, List.not_mem_nil,
              or_false] at hit
            rcases hit with ⟨_, (rfl | rfl | rfl | rfl), rfl⟩ <;> exact ⟨["mk"], rfl, by decide⟩)
          (fun it hit _ => by
            simp only [v3PayloadsDecl, List.mem_map, List.mem_cons, List.not_mem_nil,
              or_false] at hit
            rcases hit with ⟨_, (rfl | rfl | rfl | rfl), rfl⟩ <;> rfl)
      , indices_wf := fun it hit => by
          simp only [v3PayloadsDecl, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with ⟨_, (rfl | rfl | rfl | rfl), rfl⟩ <;> exact .nil
      , ctors_wf := fun it hit c hc => by
          simp only [v3PayloadsDecl, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with ⟨_, (rfl | rfl | rfl | rfl), rfl⟩ <;>
            (simp at hc; subst hc; exact ⟨.nil, fun _ h => False.elim (List.not_mem_nil h), .nil⟩)
      , largeElim_iff := ⟨fun _ => Or.inl (fun _ => Nat.zero_lt_succ 0), fun _ => rfl⟩
      , isK_iff := ⟨fun h => Bool.noConfusion h,
          fun h => False.elim (Nat.succ_ne_zero 0 (h.1 (fun _ => 0)))⟩
      , synth_closed := VInductDecl.synthClosed_of_bool rfl }
    have hCtor := (addInduct_const_lookup hPWF).2.1 1 (by decide) 0 (by decide)
    exact hCtor
  · simp [v3BaseBud, addInductBudget, v3PayloadsDecl, v4NameMiniNameMk]

/-- Strict-positivity parser helper for a `0`-universe, `1`-parameter 2-type mutual recursive
field `I_0 (.bvar fi)` (`it0.indices = []`, avoiding opaque `BEq VExpr` reduction). -/
theorem v4Mut2_parseRecField_p1_i0_ni0 {decl : VInductDecl} {it0 it1 : VInductType} {fi : Nat}
    (hT : decl.types = [it0, it1]) (hU : decl.uvars = 0) (hP : decl.numParams = 1)
    (hIdx : it0.indices = []) :
    decl.parseRecField fi (.app (.const it0.name []) (.bvar fi)) = some ([], 0, []) := by
  simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
    VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indLvls, VLevel.params,
    VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, hT, hU, hP, hIdx]

/-- Strict-positivity parser helper for a `0`-universe, `1`-parameter 2-type mutual recursive
field `I_0 (.bvar fi) idx` (`it0.indices.length = 1`). -/
theorem v4Mut2_parseRecField_p1_i0_ni1 {decl : VInductDecl} {it0 it1 : VInductType} {fi : Nat}
    {idx : VExpr}
    (hT : decl.types = [it0, it1]) (hU : decl.uvars = 0) (hP : decl.numParams = 1)
    (hIdx : it0.indices.length = 1) (hNoOcc : v4Mut2HasOcc it0 it1 idx = false) :
    decl.parseRecField fi (.app (.app (.const it0.name []) (.bvar fi)) idx) =
      some ([], 0, [idx]) := by
  have hOcc : decl.hasIndOcc idx = false := by
    rw [v4Mut2HasOcc_eq_hasIndOcc hT]; exact hNoOcc
  simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
    VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indLvls, VLevel.params,
    VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, hT, hU, hP, hIdx,
    hOcc]

/-- Strict-positivity parser helper for a `0`-universe, `1`-parameter 2-type mutual recursive
field `I_1 (.bvar fi) idx` (`it1.indices.length = 1`, `it0.name ≠ it1.name`). -/
theorem v4Mut2_parseRecField_p1_i1_ni1 {decl : VInductDecl} {it0 it1 : VInductType} {fi : Nat}
    {idx : VExpr}
    (hT : decl.types = [it0, it1]) (hU : decl.uvars = 0) (hP : decl.numParams = 1)
    (hNe : it0.name ≠ it1.name) (hIdx : it1.indices.length = 1)
    (hNoOcc : v4Mut2HasOcc it0 it1 idx = false) :
    decl.parseRecField fi (.app (.app (.const it1.name []) (.bvar fi)) idx) =
      some ([], 1, [idx]) := by
  have hOcc : decl.hasIndOcc idx = false := by
    rw [v4Mut2HasOcc_eq_hasIndOcc hT]; exact hNoOcc
  have hBeqF : (it0.name == it1.name) = false := beq_eq_false_iff_ne.mpr hNe
  simp [VInductDecl.parseRecField, VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp,
    VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, VInductDecl.indLvls, VLevel.params,
    VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, hT, hU, hP, hIdx,
    hOcc, hBeqF]

/-- `recFieldsOf` helper for a 2-field constructor `[f0, f1]` with non-rec `f0` and rec `f1`. -/
theorem v4Mut2_recFieldsOf_2 {decl : VInductDecl} {c : VInductCtor} {f0 f1 : VExpr}
    {r1 : List VExpr × Nat × List VExpr}
    (hF : c.fields = [f0, f1]) (h0 : decl.hasIndOcc f0 = false) (h1 : decl.hasIndOcc f1 = true)
    (hp1 : decl.parseRecField 1 f1 = some r1) :
    decl.recFieldsOf c = [(1, r1.1, r1.2.1, r1.2.2)] := by
  simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hF, h0, h1, hp1]

/-- `recFieldsOf` helper for a 3-field constructor `[f0, f1, f2]` with non-rec `f0` and
recursive `f1, f2`. -/
theorem v4Mut2_recFieldsOf_3 {decl : VInductDecl} {c : VInductCtor} {f0 f1 f2 : VExpr}
    {r1 r2 : List VExpr × Nat × List VExpr}
    (hF : c.fields = [f0, f1, f2]) (h0 : decl.hasIndOcc f0 = false)
    (h1 : decl.hasIndOcc f1 = true) (h2 : decl.hasIndOcc f2 = true)
    (hp1 : decl.parseRecField 1 f1 = some r1) (hp2 : decl.parseRecField 2 f2 = some r2) :
    decl.recFieldsOf c = [(1, r1.1, r1.2.1, r1.2.2), (2, r2.1, r2.2.1, r2.2.2)] := by
  simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, hF, h0, h1, h2, hp1, hp2]

/-- Explicit-`recs` mirror of `VInductDecl.minorBase` (avoids opaque `BEq VExpr` during `rfl`). -/
@[expose] def v4Mut2MinorBaseOf (decl : VInductDecl) (d : Nat) (c : VInductCtor)
    (recs : List (Nat × List VExpr × Nat × List VExpr)) : VExpr :=
  let M := decl.types.length
  let P := decl.numParams
  let F := c.fields.length
  let shiftedFields := c.fields.mapIdx (fun i fi => (decl.shiftRec fi).liftN M i)
  let R := recs.length
  let ihs := recs.mapIdx (fun t entry =>
    let (r, recArgs, j, recIdxs) := entry
    (decl.ihBase F r recArgs j recIdxs).liftN t 0)
  let shiftedCtorIdxs := c.indices.map (fun idx =>
    ((decl.shiftRec idx).liftN M F).liftN R 0)
  let ctorApp := VExpr.apps (.const c.name decl.indLvlsInRec)
    (VExpr.bvars P (R + F + M) ++ VExpr.bvars F R)
  let ret := VExpr.apps (.bvar (R + F + (M - 1 - d))) (shiftedCtorIdxs ++ [ctorApp])
  VExpr.foralls (shiftedFields ++ ihs) ret

/-- Explicit-`minors` mirror of `VInductDecl.recTypeExpr`. -/
@[expose] def v4Mut2RecTypeOf (decl : VInductDecl) (d : Nat) (it : VInductType)
    (minors : List VExpr) : VExpr :=
  let P := decl.numParams
  let M := decl.types.length
  let N := decl.allCtors.length
  let J := it.indices.length
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let shiftedIdxs := it.indices.mapIdx (fun j idx => (decl.shiftRec idx).liftN (M + N) j)
  let majorTy := VExpr.apps (.const it.name decl.indLvlsInRec)
    (VExpr.bvars P (J + M + N) ++ VExpr.bvars J 0)
  let ret := VExpr.apps (.bvar (1 + J + N + (M - 1 - d))) (VExpr.bvars J 1 ++ [.bvar 0])
  VExpr.foralls (paramsRec ++ motives ++ minors ++ shiftedIdxs ++ [majorTy]) ret

/-- Explicit-`minors`/`recs` mirror of `VInductDecl.mkIotaDefEq`. -/
@[expose] def v4Mut2IotaOf (decl : VInductDecl) (d mi : Nat) (it : VInductType) (c : VInductCtor)
    (minors : List VExpr) (recs : List (Nat × List VExpr × Nat × List VExpr)) : VDefEq :=
  let P := decl.numParams
  let M := decl.types.length
  let N := decl.allCtors.length
  let F := c.fields.length
  let recLvls := VLevel.params decl.recUvars
  let paramsRec := decl.params.map decl.shiftRec
  let motives := decl.motiveTele
  let shiftedFields := c.fields.mapIdx (fun i fi => (decl.shiftRec fi).liftN (M + N) i)
  let tele := paramsRec ++ motives ++ minors ++ shiftedFields
  let paramsVars := VExpr.bvars P (F + N + M)
  let motivesVars := VExpr.bvars M (F + N)
  let minorsVars := VExpr.bvars N F
  let fieldsVars := VExpr.bvars F 0
  let ctorIdxs := c.indices.map (fun idx => (decl.shiftRec idx).liftN (M + N) F)
  let ctorApp := VExpr.apps (.const c.name decl.indLvlsInRec) (paramsVars ++ fieldsVars)
  let lhsBody := VExpr.apps (.const it.name.mkRec recLvls)
    (paramsVars ++ motivesVars ++ minorsVars ++ ctorIdxs ++ [ctorApp])
  let recCalls := recs.map (fun entry =>
    let (r, recArgs, j, recIdxs) := entry
    decl.mkRecCall F r recArgs j recIdxs)
  let rhsBody := VExpr.apps (.bvar (F + (N - 1 - mi))) (fieldsVars ++ recCalls)
  let tyBody := VExpr.apps (.bvar (F + N + (M - 1 - d))) (ctorIdxs ++ [ctorApp])
  ⟨decl.recUvars, VExpr.lams tele lhsBody, VExpr.lams tele rhsBody, VExpr.foralls tele tyBody⟩

/-- Explicit-`recs` 4-constructor minor telescope (`2 + 2` mutual ctors). -/
@[expose] def v4Mut2Minors2x2 (decl : VInductDecl) (c00 c01 c10 c11 : VInductCtor)
    (rf00 rf01 rf10 rf11 : List (Nat × List VExpr × Nat × List VExpr)) : List VExpr :=
  [(v4Mut2MinorBaseOf decl 0 c00 rf00).liftN 0 0,
   (v4Mut2MinorBaseOf decl 0 c01 rf01).liftN 1 0,
   (v4Mut2MinorBaseOf decl 1 c10 rf10).liftN 2 0,
   (v4Mut2MinorBaseOf decl 1 c11 rf11).liftN 3 0]

/-- Closedness & universe-WF boolean triple for a synthesized `VDefEq`. -/
@[expose] def v4Mut2DefEqWFBool (df : VDefEq) : Prop :=
  df.lhs.wfBool df.uvars 0 = true ∧ df.rhs.wfBool df.uvars 0 = true ∧
  df.type.wfBool df.uvars 0 = true

/-- Helper proving `v4NameMiniNameMk ≠ nm` whenever `v3NameRoot nm = .num .anonymous tag` with
`tag ≠ 2`. -/
theorem v4Mut2_miniNameMk_ne_of_tag {nm : VName} {tag : Nat}
    (hr : v3NameRoot nm = .num .anonymous tag) (hne : tag ≠ 2) :
    v4NameMiniNameMk ≠ nm := fun h => by
  have h1 := congrArg v3NameRoot h
  rw [hr] at h1
  change VName.num .anonymous 2 = VName.num .anonymous tag at h1
  exact hne (by injection h1 with _ ht; exact ht.symm)

/-- Factored `SynthClosed` helper for a 2-type mutual declaration (`it0` with ctors `[c00, c01]`,
`it1` with ctors `[c10, c11]`, `isK = false`), substituting pre-resolved `recFieldsOf` lists so
all `wfBool` obligations reduce by pure kernel `rfl` even when `numParams > 0`. -/
theorem v4Mut2_synthClosed_2x2 {decl : VInductDecl} {it0 it1 : VInductType}
    {c00 c01 c10 c11 : VInductCtor}
    {rf00 rf01 rf10 rf11 : List (Nat × List VExpr × Nat × List VExpr)}
    (hT : decl.types = [it0, it1]) (hK : decl.isK = false)
    (hC0 : it0.ctors = [c00, c01]) (hC1 : it1.ctors = [c10, c11])
    (hRf00 : decl.recFieldsOf c00 = rf00) (hRf01 : decl.recFieldsOf c01 = rf01)
    (hRf10 : decl.recFieldsOf c10 = rf10) (hRf11 : decl.recFieldsOf c11 = rf11)
    (hI0 : (decl.indTypeExpr it0).wfBool decl.uvars 0 = true)
    (hI1 : (decl.indTypeExpr it1).wfBool decl.uvars 0 = true)
    (hC00 : (decl.ctorTypeExpr it0 c00).wfBool decl.uvars 0 = true)
    (hC01 : (decl.ctorTypeExpr it0 c01).wfBool decl.uvars 0 = true)
    (hC10 : (decl.ctorTypeExpr it1 c10).wfBool decl.uvars 0 = true)
    (hC11 : (decl.ctorTypeExpr it1 c11).wfBool decl.uvars 0 = true)
    (hR0 : (v4Mut2RecTypeOf decl 0 it0
      (v4Mut2Minors2x2 decl c00 c01 c10 c11 rf00 rf01 rf10 rf11)).wfBool decl.recUvars 0 = true)
    (hR1 : (v4Mut2RecTypeOf decl 1 it1
      (v4Mut2Minors2x2 decl c00 c01 c10 c11 rf00 rf01 rf10 rf11)).wfBool decl.recUvars 0 = true)
    (hD0 : v4Mut2DefEqWFBool (v4Mut2IotaOf decl 0 0 it0 c00
      (v4Mut2Minors2x2 decl c00 c01 c10 c11 rf00 rf01 rf10 rf11) rf00))
    (hD1 : v4Mut2DefEqWFBool (v4Mut2IotaOf decl 0 1 it0 c01
      (v4Mut2Minors2x2 decl c00 c01 c10 c11 rf00 rf01 rf10 rf11) rf01))
    (hD2 : v4Mut2DefEqWFBool (v4Mut2IotaOf decl 1 2 it1 c10
      (v4Mut2Minors2x2 decl c00 c01 c10 c11 rf00 rf01 rf10 rf11) rf10))
    (hD3 : v4Mut2DefEqWFBool (v4Mut2IotaOf decl 1 3 it1 c11
      (v4Mut2Minors2x2 decl c00 c01 c10 c11 rf00 rf01 rf10 rf11) rf11)) :
    decl.SynthClosed := by
  have hMB : ∀ d c rf, decl.recFieldsOf c = rf →
      decl.minorBase d c = v4Mut2MinorBaseOf decl d c rf := fun d c rf h => by
    unfold VInductDecl.minorBase v4Mut2MinorBaseOf; rw [h]
  let minors := v4Mut2Minors2x2 decl c00 c01 c10 c11 rf00 rf01 rf10 rf11
  have hMin : decl.minorTele = minors := by
    have hAC : decl.allCtors = [(0, c00), (0, c01), (1, c10), (1, c11)] := by
      simp [VInductDecl.allCtors, VInductDecl.allCtors.go, hT, hC0, hC1]
    unfold VInductDecl.minorTele
    rw [hAC]
    simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add,
      hMB 0 c00 rf00 hRf00, hMB 0 c01 rf01 hRf01, hMB 1 c10 rf10 hRf10, hMB 1 c11 rf11 hRf11]
    rfl
  have hRecEq : ∀ d it, decl.recTypeExpr d it = v4Mut2RecTypeOf decl d it minors := fun d it => by
    unfold VInductDecl.recTypeExpr v4Mut2RecTypeOf; rw [hMin]
  have hIotaEq : ∀ d mi it c rf, decl.recFieldsOf c = rf →
      decl.mkIotaDefEq d mi it c = v4Mut2IotaOf decl d mi it c minors rf := fun d mi it c rf h => by
    unfold VInductDecl.mkIotaDefEq v4Mut2IotaOf; rw [hMin, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro it hit
    rw [hT] at hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact VExpr.wf_of_wfBool hI0
    · exact VExpr.wf_of_wfBool hI1
  · intro it hit c hc
    rw [hT] at hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · rw [hC0] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact VExpr.wf_of_wfBool hC00
      · exact VExpr.wf_of_wfBool hC01
    · rw [hC1] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact VExpr.wf_of_wfBool hC10
      · exact VExpr.wf_of_wfBool hC11
  · intro d hd
    have hd' : d = 0 ∨ d = 1 := by rw [hT] at hd; simp at hd; omega
    rcases hd' with rfl | rfl
    · have hEq : decl.types[0]'hd = it0 := by simp [hT]
      rw [hEq, hRecEq 0 it0]; exact VExpr.wf_of_wfBool hR0
    · have hEq : decl.types[1]'hd = it1 := by simp [hT]
      rw [hEq, hRecEq 1 it1]; exact VExpr.wf_of_wfBool hR1
  · intro df hdf
    have hAll : decl.allDefEqs =
        [decl.mkIotaDefEq 0 0 it0 c00, decl.mkIotaDefEq 0 1 it0 c01,
         decl.mkIotaDefEq 1 2 it1 c10, decl.mkIotaDefEq 1 3 it1 c11] := by
      simp [VInductDecl.allDefEqs, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
        VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isNonRecStruct,
        VInductDecl.isUnitStruct, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
        VInductDecl.allCtors, VInductDecl.allCtors.go, hT, hK, hC0, hC1]
    rw [hAll] at hdf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
    rcases hdf with rfl | rfl | rfl | rfl
    · rw [hIotaEq 0 0 it0 c00 rf00 hRf00]
      exact ⟨VExpr.wf_of_wfBool hD0.1, VExpr.wf_of_wfBool hD0.2.1, VExpr.wf_of_wfBool hD0.2.2⟩
    · rw [hIotaEq 0 1 it0 c01 rf01 hRf01]
      exact ⟨VExpr.wf_of_wfBool hD1.1, VExpr.wf_of_wfBool hD1.2.1, VExpr.wf_of_wfBool hD1.2.2⟩
    · rw [hIotaEq 1 2 it1 c10 rf10 hRf10]
      exact ⟨VExpr.wf_of_wfBool hD2.1, VExpr.wf_of_wfBool hD2.2.1, VExpr.wf_of_wfBool hD2.2.2⟩
    · rw [hIotaEq 1 3 it1 c11 rf11 hRf11]
      exact ⟨VExpr.wf_of_wfBool hD3.1, VExpr.wf_of_wfBool hD3.2.1, VExpr.wf_of_wfBool hD3.2.2⟩

end

/-! ## 5. Compile-Time `isForall = false` & `100%` Direct `#assert_std3` Guards -/

#eval show Lean.MetaM Unit from do
  let some ci := (← Lean.getEnv).find? ``v4Mut2Ind_rejects_neg_mutual
    | throwError "missing v4Mut2Ind_rejects_neg_mutual"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "v4Mut2Ind_rejects_neg_mutual must be 0-hypothesis (isForall = false)"

#assert_std3 v4Mut2HasOcc
#assert_std3 v4Mut2HasOcc_eq_hasIndOcc
#assert_std3 v4Mut2IsPosField
#assert_std3 v4Mut2IsPosField_iff_isPosField
#assert_std3 v4Mut2ParseRecField_spec
#assert_std3 v4Mut2_not_isKTarget
#assert_std3 v4Mut2_canLargeElim_iff
#assert_std3 v4Mut2_minorIdxOf
#assert_std3 v4Mut2IndTypeExpr
#assert_std3 v4Mut2LkIndValShape
#assert_std3 v4Mut2LkCtorValShape
#assert_std3 v4Mut2LkRecValShape
#assert_std3 v4Mut2LkEnvSpec
#assert_std3 v4Mut2_lkAddInduct_shapes
#assert_std3 v4Mut2_addInduct_const_shapes
#assert_std3 v4Mut2CtorFieldsWF
#assert_std3 v4Mut2CtorFieldsWFB
#assert_std3 v4Mut2CtorFieldsWF_to_spec
#assert_std3 v4Mut2CtorFieldsWFB_to_spec
#assert_std3 V4Mut2IndSpecOk
#assert_std3 v4Mut2Ind_inductWFB
#assert_std3 v4Mut2_wfStd3CastB_hasTypeB_consistent
#assert_std3 v4Mut2Ind_wfStd3CastB_model_and_consistent
#assert_std3 v4NameNegA
#assert_std3 v4NameNegB
#assert_std3 v4NegAType
#assert_std3 v4NegBType
#assert_std3 v4Mut2NegMutualDecl
#assert_std3 v4Mut2Ind_rejects_neg_mutual
#assert_std3 v4Mut2_hasTypeB_const0
#assert_std3 v4Mut2_addIndTypes_lookup
#assert_std3 v4Mut2_addIndTypes_lookup_old
#assert_std3 v4Mut2_addIndTypesBudget_ok
#assert_std3 v4Mut2_hasTypeB_bvar0
#assert_std3 v4Mut2_hasTypeB_bvar1
#assert_std3 v4Mut2_hasTypeB_bvar2
#assert_std3 v4NameMiniNameMk
#assert_std3 v4NotMem_of_tag_ne
#assert_std3 v4Mut2_nodup_of_tags
#assert_std3 v4Mut2_roots_of_tags
#assert_std3 v4BaseEnv_miniNameMk_lookup
#assert_std3 v4Mut2_parseRecField_p1_i0_ni0
#assert_std3 v4Mut2_parseRecField_p1_i0_ni1
#assert_std3 v4Mut2_parseRecField_p1_i1_ni1
#assert_std3 v4Mut2_recFieldsOf_2
#assert_std3 v4Mut2_recFieldsOf_3
#assert_std3 v4Mut2MinorBaseOf
#assert_std3 v4Mut2RecTypeOf
#assert_std3 v4Mut2IotaOf
#assert_std3 v4Mut2Minors2x2
#assert_std3 v4Mut2DefEqWFBool
#assert_std3 v4Mut2_miniNameMk_ne_of_tag
#assert_std3 v4Mut2_synthClosed_2x2

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndSem
