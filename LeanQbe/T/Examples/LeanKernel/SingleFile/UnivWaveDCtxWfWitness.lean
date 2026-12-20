/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfBind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete `0`-Hypothesis (`isForall = false`) `envBoolId` Witnesses
(`SingleFile/UnivWaveDCtxWfWitness`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `@[extern]`,
`0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of public declarations) concrete
**`0`-hypothesis** (`!ci.type.isForall`, compile-time `#eval`-verified!) witnesses jointly
inhabiting ALL upgraded Wave-D `CtxWfCastB`-guarded meta contracts (`Whnf`, `DefEqStruct`,
`DefEqDelta`, `Infer`, and `Bind`) on concrete non-empty `envBoolId` (`Bool`, `Bool.false`,
`Bool.true`, `Bool.rec.{u}` with BOTH iota rules, and universe-polymorphic `def myId.{u}`)
directly via `SF-E5-CicCrNorm`'s `gEnvModel_boolId`:

1. **`wit_waveDCtxWf_boolId_bounded8_zero_hyp`** (`Sort 0..8`, `<= std3`, `0` hypotheses!):
   jointly inhabits `WhnfRecCicRulesCastBWf`, `BetaOneSoundCastBWf`,
   `TcDefEqStructCastBMetaCoreWf`, `TcDeltaCastMeta`, and `TcInferCastBMetaWf` on canonical
   `(envBoolId, budBoolId, lkenvBoolId, v := fun _ => 1)`, PLUS live positive exercises:
   - non-empty `CtxWfCastB` context `[Bool]`,
   - live `BetaOneSoundCastBWf` firing on `(λ x : Bool, x) Bool.true ≡ Bool.true : Bool`,
   - live `TcDefEqStructCastBMetaCoreWf.strengthen_lc` firing on `Bool.true` under `[Bool]`,
   - live `Bool.rec` iota rule `boolIotaFalseDfB` at `Sort 1`,
   - live `myId.{1}` delta unfolding,
   - live compiled `UnivWaveDCtxWfBind.isDefEqBinding_castB_coreWf_noLet_realizes` instantiation.
2. **`wit_waveDCtxWf_boolId_withRules_bounded8_zero_hyp`** (`Sort 0..8`, `<= std3`, `0` hyps!):
   same `(envBoolId, budBoolId)` with real non-empty `Bool.rec` recursor rules
   `lkenvBoolIdRules` (`[lkBoolRuleFalse, lkBoolRuleTrue]`), inhabiting ALL 5 `CtxWfCastB`-guarded
   meta contracts so `WhnfRecCicRulesCastBWf.induct_iota_sound` fires non-vacuously on BOTH
   constructors (`Bool.false` and `Bool.true`)!
3. **`wit_waveDCtxWf_boolId_regimeB_unbounded`** (Regime B over ANY
   `H : SemHierarchy (fun _ => True)` at `VBudget.top`, NO `Sort 8` ceiling!):
   jointly inhabits **FULL `TcDefEqStructCastBMetaFullWf`** (including unrestricted `.letE`
   strengthening!) + `WhnfRecCicRulesCastBWf` + `BetaOneSoundCastBWf` + `TcDeltaCastMeta` +
   `TcInferCastBMetaWf` on `lkenvBoolIdRules`, AND directly wires into `UnivWaveDCtxWfBind`'s
   `15/15` verbatim `sfAssembly_tcLowerDefEqInvH_noEta_wf_of_compiled`!
-/

set_option autoImplicit false
set_option framecalc.check true

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWitness

open LeanQbe.T.FC
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfBind

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivWaveDCtxWfWitness leaked arch imports: {arch.toList}"

/-! ## 0. Public `lkenvBoolIdRules` Definition (Real Non-Empty `Bool.rec` Iota Rules) -/

public section

/-- `Bool.rec` rule for `Bool.false`: `λ motive mF mT => mF`. -/
@[expose] def lkBoolRuleFalse : LkRecursorRule where
  ctor := lkNmBoolFalse
  nfields := 0
  rhs := .lam .anonymous (.forallE .anonymous (.const lkNmBool []) (.sort (.param lkNmU)) .default)
    (.lam .anonymous (.app (.bvar 0) (.const lkNmBoolFalse []))
      (.lam .anonymous (.app (.bvar 1) (.const lkNmBoolTrue [])) (.bvar 1) .default) .default)
    .default

/-- `Bool.rec` rule for `Bool.true`: `λ motive mF mT => mT`. -/
@[expose] def lkBoolRuleTrue : LkRecursorRule where
  ctor := lkNmBoolTrue
  nfields := 0
  rhs := .lam .anonymous (.forallE .anonymous (.const lkNmBool []) (.sort (.param lkNmU)) .default)
    (.lam .anonymous (.app (.bvar 0) (.const lkNmBoolFalse []))
      (.lam .anonymous (.app (.bvar 1) (.const lkNmBoolTrue [])) (.bvar 0) .default) .default)
    .default

/-- Concrete `LkEnv` for `envBoolId` carrying BOTH real `Bool.rec` iota rules! -/
@[expose] def lkenvBoolIdRules : LkEnv :=
  { constants :=
      lkMyIdEntry ::
      [ lkBoolEntries[0]'(by decide)
      , lkBoolEntries[1]'(by decide)
      , lkBoolEntries[2]'(by decide)
      , (lkNmBoolRec, .recInfo
          { toConstantVal := ⟨lkNmBoolRec, [lkNmU], lkBoolRecTy⟩
            all := [lkNmBool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
            rules := [lkBoolRuleFalse, lkBoolRuleTrue], k := false, isUnsafe := false }) ] }

end

/-! ## 1. Private Helpers for `envBoolId`, `lkenvBoolId`, and `lkenvBoolIdRules` -/

private theorem vBoolDecl_hoc_false :
    (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vBoolDecl) I np ni nf nrecs curIdx) =
    (fun _ _ _ _ _ _ => False) := by
  funext I np ni nf nrecs curIdx
  simp only [false_or, eq_iff_iff, iff_false]
  rintro ⟨it, c, hts, hct, _⟩
  dsimp [vBoolDecl] at hts; injection hts with hiteq; subst hiteq; cases hct

private theorem lkenvBoolId_find_cases_w {nm : LkName} {ci : LkConstInfo}
    (hf : lkenvBoolId.find? nm = some ci) :
    (nm = lkNmMyId ∧ ci = lkMyIdEntry.2) ∨
    (nm = lkNmBool ∧ ci = (lkBoolEntries[0]'(by decide)).2) ∨
    (nm = lkNmBoolFalse ∧ ci = (lkBoolEntries[1]'(by decide)).2) ∨
    (nm = lkNmBoolTrue ∧ ci = (lkBoolEntries[2]'(by decide)).2) ∨
    (nm = lkNmBoolRec ∧ ci = (lkBoolEntries[3]'(by decide)).2) := by
  simp only [LkEnv.find?, lkenvBoolId, lkMyIdEntry, lkBoolEntries, List.find?_cons,
    List.find?_nil] at hf
  split at hf
  · rename_i heq; injection hf with h; subst h
    exact Or.inl ⟨(beq_iff_eq.mp heq).symm, rfl⟩
  · split at hf
    · rename_i heq; injection hf with h; subst h
      exact Or.inr (Or.inl ⟨(beq_iff_eq.mp heq).symm, rfl⟩)
    · split at hf
      · rename_i heq; injection hf with h; subst h
        exact Or.inr (Or.inr (Or.inl ⟨(beq_iff_eq.mp heq).symm, rfl⟩))
      · split at hf
        · rename_i heq; injection hf with h; subst h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(beq_iff_eq.mp heq).symm, rfl⟩)))
        · split at hf
          · rename_i heq; injection hf with h; subst h
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(beq_iff_eq.mp heq).symm, rfl⟩)))
          · cases hf

private def lkBoolRecInfoRules : LkRecursorVal :=
  { toConstantVal := ⟨lkNmBoolRec, [lkNmU], lkBoolRecTy⟩
    all := [lkNmBool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
    rules := [lkBoolRuleFalse, lkBoolRuleTrue], k := false, isUnsafe := false }

private theorem lkenvBoolIdRules_find_cases_w {nm : LkName} {ci : LkConstInfo}
    (hf : lkenvBoolIdRules.find? nm = some ci) :
    (nm = lkNmMyId ∧ ci = lkMyIdEntry.2) ∨
    (nm = lkNmBool ∧ ci = (lkBoolEntries[0]'(by decide)).2) ∨
    (nm = lkNmBoolFalse ∧ ci = (lkBoolEntries[1]'(by decide)).2) ∨
    (nm = lkNmBoolTrue ∧ ci = (lkBoolEntries[2]'(by decide)).2) ∨
    (nm = lkNmBoolRec ∧ ci = .recInfo lkBoolRecInfoRules) := by
  simp only [LkEnv.find?, lkenvBoolIdRules, lkMyIdEntry, lkBoolEntries,
    List.find?_cons, List.find?_nil] at hf
  split at hf
  · rename_i heq; injection hf with h; subst h
    exact Or.inl ⟨(beq_iff_eq.mp heq).symm, rfl⟩
  · split at hf
    · rename_i heq; injection hf with h; subst h
      exact Or.inr (Or.inl ⟨(beq_iff_eq.mp heq).symm, rfl⟩)
    · split at hf
      · rename_i heq; injection hf with h; subst h
        exact Or.inr (Or.inr (Or.inl ⟨(beq_iff_eq.mp heq).symm, rfl⟩))
      · split at hf
        · rename_i heq; injection hf with h; subst h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(beq_iff_eq.mp heq).symm, rfl⟩)))
        · split at hf
          · rename_i heq; injection hf with h; subst h
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(beq_iff_eq.mp heq).symm, rfl⟩)))
          · cases hf

private theorem lkNmBool_toVName_w : lkNameToVName lkNmBool = vNameBool := by
  dsimp only [lkNmBool, vNameBool]; rw [lkNameToVName_lkStrName1]

private theorem lkNmBoolFalse_toVName_w : lkNameToVName lkNmBoolFalse = vNameBoolFalse := by
  dsimp only [lkNmBoolFalse, vNameBoolFalse]; rw [lkNameToVName_lkStrName2]

private theorem lkNmBoolTrue_toVName_w : lkNameToVName lkNmBoolTrue = vNameBoolTrue := by
  dsimp only [lkNmBoolTrue, vNameBoolTrue]; rw [lkNameToVName_lkStrName2]

private theorem lkNmBoolRec_toVName_w : lkNameToVName lkNmBoolRec = vNameBool.mkRec := by
  dsimp only [lkNmBoolRec, vNameBool, VName.mkRec]; rw [lkNameToVName_lkStrName2]; rfl

private theorem lkNm_ne_facts_w :
    lkNmMyId ≠ lkNmBool ∧ lkNmMyId ≠ lkNmBoolFalse ∧ lkNmMyId ≠ lkNmBoolTrue ∧
    lkNmMyId ≠ lkNmBoolRec ∧ lkNmBool ≠ lkNmBoolFalse ∧ lkNmBool ≠ lkNmBoolTrue ∧
    lkNmBool ≠ lkNmBoolRec ∧ lkNmBoolFalse ≠ lkNmBoolTrue ∧
    lkNmBoolFalse ≠ lkNmBoolRec ∧ lkNmBoolTrue ≠ lkNmBoolRec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => VName.mkStr1_ne_of_ne (s1 := "myId") (s2 := "Bool") (by decide)
      (by simpa [lkNmMyId, lkNmBool, lkNameToVName_lkStrName1] using congrArg lkNameToVName h)
  · exact fun h => VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
      (by simpa [lkNmMyId, lkNmBoolFalse, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)
  · exact fun h => VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
      (by simpa [lkNmMyId, lkNmBoolTrue, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)
  · exact fun h => VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
      (by simpa [lkNmMyId, lkNmBoolRec, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)
  · exact fun h => VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
      (by simpa [lkNmBool, lkNmBoolFalse, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)
  · exact fun h => VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
      (by simpa [lkNmBool, lkNmBoolTrue, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)
  · exact fun h => VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
      (by simpa [lkNmBool, lkNmBoolRec, lkNameToVName_lkStrName1, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)
  · exact fun h => VName.mkStr2_ne_of_snd_ne (a1 := "Bool") (b1 := "false") (a2 := "Bool")
      (b2 := "true") (by decide)
      (by simpa [lkNmBoolFalse, lkNmBoolTrue, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)
  · exact fun h => VName.mkStr2_ne_of_snd_ne (a1 := "Bool") (b1 := "false") (a2 := "Bool")
      (b2 := "rec") (by decide)
      (by simpa [lkNmBoolFalse, lkNmBoolRec, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)
  · exact fun h => VName.mkStr2_ne_of_snd_ne (a1 := "Bool") (b1 := "true") (a2 := "Bool")
      (b2 := "rec") (by decide)
      (by simpa [lkNmBoolTrue, lkNmBoolRec, lkNameToVName_lkStrName2] using
        congrArg lkNameToVName h)

private theorem lkenvBoolId_find_entries_w :
    lkenvBoolId.find? lkNmMyId = some lkMyIdEntry.2 ∧
    lkenvBoolId.find? lkNmBool = some (lkBoolEntries[0]'(by decide)).2 ∧
    lkenvBoolId.find? lkNmBoolFalse = some (lkBoolEntries[1]'(by decide)).2 ∧
    lkenvBoolId.find? lkNmBoolTrue = some (lkBoolEntries[2]'(by decide)).2 ∧
    lkenvBoolId.find? lkNmBoolRec = some (lkBoolEntries[3]'(by decide)).2 := by
  obtain ⟨hIB, hIF, hIT, hIR, hBF, hBT, hBR, hFT, hFR, hTR⟩ := lkNm_ne_facts_w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LkEnv.find?, lkenvBoolId, lkMyIdEntry, lkBoolEntries,
      hIB, hIF, hIT, hIR, hBF, hBT, hBR, hFT, hFR, hTR]

private theorem lkenvBoolIdRules_find_entries_w :
    lkenvBoolIdRules.find? lkNmMyId = some lkMyIdEntry.2 ∧
    lkenvBoolIdRules.find? lkNmBool = some (lkBoolEntries[0]'(by decide)).2 ∧
    lkenvBoolIdRules.find? lkNmBoolFalse = some (lkBoolEntries[1]'(by decide)).2 ∧
    lkenvBoolIdRules.find? lkNmBoolTrue = some (lkBoolEntries[2]'(by decide)).2 ∧
    lkenvBoolIdRules.find? lkNmBoolRec = some (.recInfo lkBoolRecInfoRules) := by
  obtain ⟨hIB, hIF, hIT, hIR, hBF, hBT, hBR, hFT, hFR, hTR⟩ := lkNm_ne_facts_w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LkEnv.find?, lkenvBoolIdRules, lkMyIdEntry, lkBoolEntries, lkBoolRecInfoRules,
      hIB, hIF, hIT, hIR, hBF, hBT, hBR, hFT, hFR, hTR]

private theorem lkRecMajorInductName_boolRec_w :
    UnivTcWhnfDeepWpBase.lkRecMajorInductName lkBoolRecInfoRules = lkNmBool := by
  simp [UnivTcWhnfDeepWpBase.lkRecMajorInductName, lkBoolRecInfoRules, lkBoolRecTy,
    UnivTcWhnfDeepWpBase.lkPeelBindersPure, UnivTcWhnfDeepWpBase.lkAppHeadConstNamePure]

private theorem lkenvBoolId_noMultiFieldStruct_w : NoMultiFieldStruct lkenvBoolId := by
  intro sn iv cNm cv hf hct _
  rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with h1; subst h1; cases hct
  · cases h
  · cases h
  · cases h

private theorem lkenvBoolIdRules_noMultiFieldStruct_w : NoMultiFieldStruct lkenvBoolIdRules := by
  intro sn iv cNm cv hf hct _
  rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with h1; subst h1; cases hct
  · cases h
  · cases h
  · cases h

private theorem lkenvBoolId_noEta_w :
    ∀ sn iv, lkenvBoolId.find? sn = some (.inductInfo iv) → iv.hasEta = false := by
  intro sn iv hf
  rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with h1; subst h1; rfl
  · cases h
  · cases h
  · cases h

private theorem lkenvBoolIdRules_noEta_w :
    ∀ sn iv, lkenvBoolIdRules.find? sn = some (.inductInfo iv) → iv.hasEta = false := by
  intro sn iv hf
  rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with h1; subst h1; rfl
  · cases h
  · cases h
  · cases h

private theorem lkenvBoolId_no_oneCtor_w (ivVal : LkInductiveVal) (ctorNm : LkName)
    (hFind : lkenvBoolId.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hCtors : ivVal.ctors = [ctorNm]) : False := by
  rcases lkenvBoolId_find_cases_w hFind with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with h1; subst h1; cases hCtors
  · cases h
  · cases h
  · cases h

private theorem lkenvBoolIdRules_no_oneCtor_w (ivVal : LkInductiveVal) (ctorNm : LkName)
    (hFind : lkenvBoolIdRules.find? ivVal.toConstantVal.name = some (.inductInfo ivVal))
    (hCtors : ivVal.ctors = [ctorNm]) : False := by
  rcases lkenvBoolIdRules_find_cases_w hFind with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with h1; subst h1; cases hCtors
  · cases h
  · cases h
  · cases h

private theorem projArityOk_of_noMultiFieldStruct_w {env : Spec.VEnv} {lkenv : LkEnv}
    (hnm : NoMultiFieldStruct lkenv) : ProjArityOk env lkenv :=
  fun htr => False.elim (trProj_false_of_noMultiFieldStruct hnm htr)

private theorem trExprS_of_noProj_lkenv_congr {env : Spec.VEnv} {lkenv1 lkenv2 : LkEnv}
    {lps : List LkName} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (hnp : lkExprNoProj e) (htr : TrExprS env lkenv1 lps Δ e e') :
    TrExprS env lkenv2 lps Δ e e' := by
  induction htr with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h => exact .const h
  | app _ _ ihf iha => exact .app (ihf hnp.1) (iha hnp.2)
  | lam _ _ iht ihb => exact .lam (iht hnp.1) (ihb hnp.2)
  | forallE _ _ iht ihb => exact .forallE (iht hnp.1) (ihb hnp.2)
  | letE _ _ hTy hVal _ iht ihv ihb =>
      exact .letE (iht hnp.1) (ihv hnp.2.1) hTy hVal (ihb hnp.2.2)
  | lit => exact .lit
  | mdata _ ih => exact .mdata (ih hnp)
  | proj _ _ => exact False.elim hnp

private theorem envBoolId_const_eq_w (c : VName) :
    envBoolId.constants c =
      if c = vNameMyId then some ⟨1, vMyIdTy⟩
      else if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := rfl

private theorem envBoolId_defeqs_iff_w (df : VDefEq) :
    envBoolId.defeqs df ↔ df = boolIotaFalseDfB ∨ df = boolIotaTrueDfB ∨ df = vMyIdDf := by
  have hBase : (vBoolDecl.addRecs (vBoolDecl.addCtors
      (vBoolDecl.addIndTypes Spec.VEnv.empty))).defeqs df ↔ False := Iff.rfl
  have hL : vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  change ((Spec.VEnv.addDefEqList
    (vBoolDecl.addRecs (vBoolDecl.addCtors (vBoolDecl.addIndTypes Spec.VEnv.empty)))
    vBoolDecl.allDefEqs).defeqs df) ∨ df = vMyIdDf ↔ _
  rw [hL]
  simp only [Spec.VEnv.addDefEqList, hBase, List.mem_cons,
    List.not_mem_nil, or_false, false_or]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private def stripLamsW : VExpr → VExpr
  | .lam _ b => stripLamsW b
  | e => e

private theorem stripLamsW_lams (tele : List VExpr) (body : VExpr) :
    stripLamsW (VExpr.lams tele body) = stripLamsW body := by
  induction tele with
  | nil => rfl
  | cons _ rs ih => simpa [VExpr.lams, stripLamsW] using ih

private theorem stripLamsW_apps_snoc (f : VExpr) (xs : List VExpr) (last : VExpr) :
    stripLamsW (VExpr.apps f (xs ++ [last])) = .app (VExpr.apps f xs) last := by
  rw [VExpr.apps_append]; rfl

private theorem envBoolId_no_k_eta_w :
    (∀ {decl : VInductDecl} {df : VDefEq},
      envBoolId.defeqs df → decl.kDefEq? = some df → False) ∧
    (∀ {decl : VInductDecl} {df : VDefEq},
      envBoolId.defeqs df → decl.structEtaDefEq? = some df → False) := by
  refine ⟨fun {decl df} hdf hk => ?_, fun {decl df} hdf heta => ?_⟩
  · unfold VInductDecl.kDefEq? at hk
    cases hK : decl.isK with
    | false => simp [hK] at hk
    | true =>
      simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
      cases hts : decl.types with
      | nil => simp [hts] at hk
      | cons it rs =>
        cases rs with
        | cons _ _ => simp [hts] at hk
        | nil =>
          rw [hts] at hk; dsimp only at hk
          cases hcs : it.ctors with
          | nil => simp [hcs] at hk
          | cons c rc =>
            cases rc with
            | cons _ _ => simp [hcs] at hk
            | nil =>
              rw [hcs] at hk; dsimp only at hk
              injection hk with hEq; subst hEq
              obtain ⟨fK, hStrip⟩ : ∃ fK, stripLamsW (VExpr.lams
                  (decl.params.map decl.shiftRec ++ [decl.motiveBase it, decl.minorBase 0 c,
                    VExpr.apps (.const it.name decl.indLvlsInRec)
                      (VExpr.bvars decl.numParams 2 ++
                        c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))])
                  (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
                    (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++
                      (c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                        (fun idx => idx.liftN 1 0) ++ [.bvar 0]))) =
                  .app fK (.bvar 0) :=
                ⟨_, by rw [stripLamsW_lams, stripLamsW_apps_snoc]⟩
              rcases (envBoolId_defeqs_iff_w _).mp hdf with h | h | h
              · have h1 := congrArg (fun d => stripLamsW d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : stripLamsW boolIotaFalseDfB.lhs =
                    .app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
                      (.bvar 1)) (.bvar 0)) (.const vNameBoolFalse []) := rfl
                rw [h2] at h1; cases h1
              · have h1 := congrArg (fun d => stripLamsW d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : stripLamsW boolIotaTrueDfB.lhs =
                    .app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
                      (.bvar 1)) (.bvar 0)) (.const vNameBoolTrue []) := rfl
                rw [h2] at h1; cases h1
              · have h1 := congrArg (fun d => stripLamsW d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : stripLamsW vMyIdDf.lhs = .const vNameMyId [.param 0] := rfl
                rw [h2] at h1; cases h1
  · unfold VInductDecl.structEtaDefEq? at heta
    split at heta
    · cases heta
    · cases hts : decl.types with
      | nil => simp [hts] at heta
      | cons it rs =>
        cases rs with
        | cons _ _ => simp [hts] at heta
        | nil =>
          rw [hts] at heta; dsimp only at heta
          cases hcs : it.ctors with
          | nil => simp [hcs] at heta
          | cons c rc =>
            cases rc with
            | cons _ _ => simp [hcs] at heta
            | nil =>
              rw [hcs] at heta; dsimp only at heta
              injection heta with hEq; subst hEq
              have hStrip : stripLamsW (VExpr.lams
                  (decl.params ++ [VExpr.apps (.const it.name decl.indLvls)
                    (VExpr.bvars decl.numParams 0)]) (.bvar 0)) = .bvar 0 := by
                rw [stripLamsW_lams]; rfl
              rcases (envBoolId_defeqs_iff_w _).mp hdf with h | h | h
              · have h1 := congrArg (fun d => stripLamsW d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : stripLamsW boolIotaFalseDfB.lhs =
                    .app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
                      (.bvar 1)) (.bvar 0)) (.const vNameBoolFalse []) := rfl
                rw [h2] at h1; cases h1
              · have h1 := congrArg (fun d => stripLamsW d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : stripLamsW boolIotaTrueDfB.lhs =
                    .app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
                      (.bvar 1)) (.bvar 0)) (.const vNameBoolTrue []) := rfl
                rw [h2] at h1; cases h1
              · have h1 := congrArg (fun d => stripLamsW d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : stripLamsW vMyIdDf.lhs = .const vNameMyId [.param 0] := rfl
                rw [h2] at h1; cases h1

private theorem envBoolId_natOp_none_w {fnm : LkName}
    (h : (∃ op, LkNatBinOpMatch op fnm) ∨ fnm = lkStrName2 "Nat" "pow" ∨
         fnm = lkStrName2 "Nat" "shiftLeft" ∨ ∃ op, LkNatPredMatch op fnm) :
    envBoolId.constants (lkNameToVName fnm) = none := by
  have hStr2 : ∀ s : String, envBoolId.constants (VName.mkStr2 "Nat" s) = none := fun s => by
    have h1 : VName.mkStr2 "Nat" s ≠ vNameMyId :=
      (VName.mkStr1_ne_mkStr2 "myId" "Nat" s).symm
    have h2 : VName.mkStr2 "Nat" s ≠ vNameBool.mkRec :=
      VName.mkStr2_ne_of_fst_ne (by decide)
    have h3 : VName.mkStr2 "Nat" s ≠ vNameBoolTrue :=
      VName.mkStr2_ne_of_fst_ne (by decide)
    have h4 : VName.mkStr2 "Nat" s ≠ vNameBoolFalse :=
      VName.mkStr2_ne_of_fst_ne (by decide)
    have h5 : VName.mkStr2 "Nat" s ≠ vNameBool :=
      (VName.mkStr1_ne_mkStr2 "Bool" "Nat" s).symm
    rw [envBoolId_const_eq_w]; simp [h1, h2, h3, h4, h5]
  rcases h with ⟨op, hop⟩ | rfl | rfl | ⟨op, hop⟩
  · rcases hop with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simpa [lkNameToVName_lkStrName2] using hStr2 _
  · simpa [lkNameToVName_lkStrName2] using hStr2 "pow"
  · simpa [lkNameToVName_lkStrName2] using hStr2 "shiftLeft"
  · rcases hop with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simpa [lkNameToVName_lkStrName2] using hStr2 _

private theorem envBoolId_natOps_sound_w {InBound bud oc} :
    NatOpsEnvSoundCastB InBound bud envBoolId oc where
  nat_binop_closed0 := fun _ _ h hne _ => by
    rcases h with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (envBoolId_natOp_none_w (Or.inl ⟨_, h1⟩)) hne
    · exact absurd (envBoolId_natOp_none_w (Or.inr (Or.inl rfl))) hne
    · exact absurd (envBoolId_natOp_none_w (Or.inr (Or.inr (Or.inl rfl)))) hne
  nat_pred_closed0 := fun _ _ h hne _ =>
    absurd (envBoolId_natOp_none_w (Or.inr (Or.inr (Or.inr ⟨_, h⟩)))) hne

private theorem envBoolId_dEnvModel_budBoolId :
    ∃ M : VName → List Nat → boundedHierarchy8.Val,
      DEnvModel boundedHierarchy8 budBoolId envBoolId M := by
  have hneBR : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneFR : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneIB : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneIF : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneIT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hwfbB : InductWFB InBound8 VBudget.empty Spec.VEnv.empty vBoolDecl (fun _ => True) :=
    vBoolDecl_wfb_of_fresh (by simp [InBound8]) rfl rfl rfl rfl
  let bud1 := addInductBudget (InBound := InBound8) VBudget.empty vBoolDecl (fun _ => True)
  have hwf1 : WFStd3CastB InBound8 bud1 bud1 envBoolOnly (fun _ _ _ _ _ _ => False) :=
    vBoolDecl_hoc_false ▸ WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h))
      (AddDeclCastB.induct hwfbB vBoolDecl_respectsStdHooks)
  have hfreshId : envBoolOnly.constants vNameMyId = none := by
    have hEq : ∀ c, envBoolOnly.constants c =
        if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
        else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
        else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
        else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
        else none := fun _ => rfl
    rw [hEq]; simp [hneIR, hneIT, hneIF, hneIB]
  have hC1 : ∀ c us, c ≠ vNameMyId → budBoolId.okConst c us → bud1.okConst c us := by
    intro c us hne h
    rcases h with rfl | rfl | rfl | ⟨rfl, hu⟩ | ⟨hEq, _⟩
    · simp [bud1, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · simp [bud1, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · simp [bud1, addInductBudget, VInductDecl.indNames, vBoolDecl]
    · dsimp only [bud1, addInductBudget, VInductDecl.indNames, vBoolDecl]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        hneBR.symm, hneFR.symm, hneTR.symm, or_self, ↓reduceIte, elimUnivOfRec]
      exact ⟨trivial, by simpa [InBound8, List.getD] using Nat.le_trans hu (by decide)⟩
    · exact absurd hEq hne
  have hD1 : ∀ df us, df ≠ vMyIdDf → budBoolId.okDefEq df us → bud1.okDefEq df us := by
    intro df us hne h
    rcases h with ⟨hmem, hu⟩ | ⟨hEq, _⟩
    · dsimp only [bud1, addInductBudget]; rw [ite_eq_left (Or.inl hmem)]
      exact ⟨trivial, by
        simpa [InBound8, elimUnivOfRec, vBoolDecl, List.getD] using Nat.le_trans hu (by decide)⟩
    · exact absurd hEq hne
  have hIdValOk : ∀ us, us.length = 1 →
      (budBoolId.okConst vNameMyId us ∨ budBoolId.okDefEq vMyIdDf us) →
      HasTypeCastB InBound8 bud1 envBoolOnly (fun _ _ _ _ _ _ => False) 1
        (fun i => us.getD i 0) [] vMyIdVal vMyIdTy := by
    intro us hlen hor
    cases us with
    | nil => cases hlen
    | cons u rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hr
      have hu : u ≤ 6 := by
        rcases hor with hC | hD
        · rcases hC with h | h | h | ⟨h, _⟩ | ⟨_, hu⟩
          · exact absurd h hneIB
          · exact absurd h hneIF
          · exact absurd h hneIT
          · exact absurd h hneIR
          · simpa using hu
        · rcases hD with ⟨hmem, _⟩ | ⟨_, hu⟩
          · simp only [show vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl,
              List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h <;> (have := congrArg VDefEq.lhs h; cases this)
          · simpa using hu
      have hS : HasTypeB InBound8 bud1 envBoolOnly 1 (fun i => [u].getD i 0) []
          (.sort (.param 0)) (.sort (.succ (.param 0))) :=
        .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
          (by simp [InBound8, VLevel.eval]; omega)
      have hB0 : HasTypeB InBound8 bud1 envBoolOnly 1 (fun i => [u].getD i 0)
          [.sort (.param 0)] (.bvar 0) (.sort (.param 0)) := by
        have h1 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud1) (env := envBoolOnly)
            (U := 1) (v := fun i => [u].getD i 0) h1
      have hX0 : HasTypeB InBound8 bud1 envBoolOnly 1 (fun i => [u].getD i 0)
          [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 1) := by
        have h1 : VLookup [.bvar 0, .sort (.param 0)] 0 ((VExpr.bvar 0).liftN 1 0) := .zero
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound8) (bud := bud1) (env := envBoolOnly)
            (U := 1) (v := fun i => [u].getD i 0) h1
      exact isDefEqB_to_castB (.lamDF (by simp [InBound8, VLevel.eval]; omega) hS
        (.lamDF (by simp [InBound8, VLevel.eval]; omega) hB0 hX0))
  obtain ⟨M1, hM1, _⟩ := dEnvModel_addBool boundedHierarchy8 envUsesOnlyDeclared_empty
    (dEnvModel_empty boundedHierarchy8 VBudget.empty) rfl rfl rfl rfl (okInd := fun _ => True)
  exact ⟨_, dEnvModel_addDefn boundedHierarchy8 hwf1.closed (envUsesOnlyDeclared_addInduct
    envUsesOnlyDeclared_empty hwfbB.wf) hM1 hfreshId rfl rfl hC1 hD1 hIdValOk⟩

private theorem envBoolId_wfTop_and_dEnvModel (H : SemHierarchy (fun _ => True)) :
    WFStd3CastB (fun _ => True) VBudget.top VBudget.top envBoolId (fun _ _ _ _ _ _ => False) ∧
    ∃ M : VName → List Nat → H.Val, DEnvModel H VBudget.top envBoolId M := by
  have hneIB : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneIF : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneIT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hwfbB : InductWFB (fun _ => True) VBudget.top Spec.VEnv.empty vBoolDecl (fun _ => True) :=
    vBoolDecl_wfb_of_fresh trivial rfl rfl rfl rfl
  let bud1 := addInductBudget (InBound := fun _ => True) VBudget.top vBoolDecl (fun _ => True)
  have hwf1 : WFStd3CastB (fun _ => True) bud1 bud1 envBoolOnly (fun _ _ _ _ _ _ => False) :=
    vBoolDecl_hoc_false ▸ WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h))
      (AddDeclCastB.induct hwfbB vBoolDecl_respectsStdHooks)
  have hfreshId : envBoolOnly.constants vNameMyId = none := by
    have hEq : ∀ c, envBoolOnly.constants c =
        if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
        else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
        else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
        else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
        else none := fun _ => rfl
    rw [hEq]; simp [hneIR, hneIT, hneIF, hneIB]
  have hC1 : ∀ c us, c ≠ vNameMyId → VBudget.top.okConst c us → bud1.okConst c us := by
    intro c us _ _
    dsimp only [bud1, addInductBudget]
    split
    · exact trivial
    · split
      · exact ⟨trivial, trivial⟩
      · exact trivial
  have hD1 : ∀ df us, df ≠ vMyIdDf → VBudget.top.okDefEq df us → bud1.okDefEq df us := by
    intro df us _ _
    dsimp only [bud1, addInductBudget]
    split
    · exact ⟨trivial, trivial⟩
    · split
      · exact trivial
      · exact trivial
  have hIdValOkB : ∀ (us : List Nat), us.length = 1 →
      HasTypeB (fun _ => True) bud1 envBoolOnly 1 (fun i => us.getD i 0) [] vMyIdVal vMyIdTy := by
    intro us _
    have hS : HasTypeB (fun _ => True) bud1 envBoolOnly 1 (fun i => us.getD i 0) []
        (.sort (.param 0)) (.sort (.succ (.param 0))) :=
      .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) trivial
    have hB0 : HasTypeB (fun _ => True) bud1 envBoolOnly 1 (fun i => us.getD i 0)
        [.sort (.param 0)] (.bvar 0) (.sort (.param 0)) := by
      have h1 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := fun _ => True) (bud := bud1) (env := envBoolOnly)
          (U := 1) (v := fun i => us.getD i 0) h1
    have hX0 : HasTypeB (fun _ => True) bud1 envBoolOnly 1 (fun i => us.getD i 0)
        [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 1) := by
      have h1 : VLookup [.bvar 0, .sort (.param 0)] 0 ((VExpr.bvar 0).liftN 1 0) := .zero
      simpa [HasTypeB, VExpr.liftN] using
        IsDefEqB.bvar (InBound := fun _ => True) (bud := bud1) (env := envBoolOnly)
          (U := 1) (v := fun i => us.getD i 0) h1
    exact .lamDF trivial hS (.lamDF trivial hB0 hX0)
  have hRespId : RespectsStdHooks (.defn vNameMyId 1 vMyIdTy vMyIdVal) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm)
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_mkStr2 "myId" "Quot" "mk")
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
  have hwfTop : WFStd3CastB (fun _ => True) VBudget.top VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) := by
    have hD : AddDeclCastB (fun _ => True) bud1 bud1 envBoolOnly (fun _ _ _ _ _ _ => False)
        (.defn vNameMyId 1 vMyIdTy vMyIdVal) VBudget.top VBudget.top envBoolId :=
      AddDeclCastB.defn hfreshId hRespId
        (by simp [vMyIdTy, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF])
        (by simp [vMyIdVal, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF])
        rfl rfl rfl (fun _ _ h => h) hC1 hD1 hD1
        (fun us hlen _ =>
          isDefEqB_to_castB (oneCtor := fun _ _ _ _ _ _ => False) (hIdValOkB us hlen))
        (fun us hlen _ => hIdValOkB us hlen)
    have hOc : (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.defn vNameMyId 1 vMyIdTy vMyIdVal) I np ni nf nrecs curIdx) =
        (fun _ _ _ _ _ _ => False) := by
      funext _ _ _ _ _ _; simp [DeclOneCtorField]
    exact hOc ▸ WFStd3CastB.decl hwf1 hD
  obtain ⟨M1, hM1, _⟩ := dEnvModel_addBool H envUsesOnlyDeclared_empty
    (dEnvModel_empty H VBudget.top) rfl rfl rfl rfl (okInd := fun _ => True)
  exact ⟨hwfTop, _, dEnvModel_addDefn H hwf1.closed (envUsesOnlyDeclared_addInduct
    envUsesOnlyDeclared_empty hwfbB.wf) hM1 hfreshId rfl rfl hC1 hD1
    (fun us hlen _ => isDefEqB_to_castB (hIdValOkB us hlen))⟩

private theorem indBudSyncedFor_bool_budBoolId :
    IndBudSyncedFor InBound8 budBoolId envBoolId vBoolDecl := by
  have hneBR : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneFR : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneTR : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneIdR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hB1 : InBound8 1 := by simp [InBound8]
  refine ⟨fun it hit c hc us _ => ?_, fun it hit df hdf => ?_,
    fun it hit df hdf us hok => ?_, fun it hit us hok => ?_, fun it hit us _ _ => ?_⟩
  · simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    have hNil : vBoolDecl.structEtaDefEq?.toList ++ vBoolDecl.projRedDefEqs ++
        vBoolDecl.unitEqDefEq?.toList = [] := rfl
    rw [hNil] at hdf; cases hdf
  · simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    have hkNone : vBoolDecl.kDefEq? = none := rfl
    rw [hkNone] at hdf; simp only [Option.toList_none, List.append_nil] at hdf
    simp only [budBoolId, hneBR, hneFR, hneTR, hneIdR.symm, false_or, false_and, or_false,
      true_and] at hok ⊢
    exact Or.inl ⟨hdf, hok⟩
  · simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    simp only [budBoolId, hneBR, hneFR, hneTR, hneIdR.symm, false_or, false_and, or_false,
      true_and] at hok
    refine ⟨?_, Or.inl rfl⟩
    cases us with
    | nil => simp [InBound8, elimUnivOfRec, vBoolDecl]
    | cons u _ =>
      simp only [InBound8, elimUnivOfRec, vBoolDecl, ↓reduceIte, List.getD_cons_zero] at hok ⊢
      omega
  · exact ⟨VBudget.empty, Spec.VEnv.empty, fun _ => True,
      ⟨fun _ _ h => (by cases h), fun _ h => False.elim h⟩,
      fun _ _ hne _ => False.elim (hne rfl), fun _ _ h => False.elim h,
      vBoolDecl_wfb_of_fresh hB1 rfl rfl rfl rfl, trivial⟩

private theorem envBoolId_const_facts_w :
    envBoolId.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ ∧
    envBoolId.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ ∧
    envBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ ∧
    envBoolId.constants vNameBool.mkRec = some ⟨1, boolRecTyB⟩ ∧
    envBoolId.constants vNameMyId = some ⟨1, vMyIdTy⟩ := by
  have hneId_B : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneId_F : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneId_T : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneId_R : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hneR_B : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneR_F : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneR_T : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneT_B : vNameBoolTrue ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true").symm
  have hneT_F : vNameBoolTrue ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneF_B : vNameBoolFalse ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false").symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [envBoolId_const_eq_w] <;>
    simp [hneId_B.symm, hneId_F.symm, hneId_T.symm, hneId_R.symm,
      hneR_B.symm, hneR_F.symm, hneR_T.symm, hneT_B.symm, hneT_F.symm, hneF_B.symm]

private theorem envBoolId_declWf_w :
    ∃ env0, env0.LE envBoolId ∧ vBoolDecl.WF env0 :=
  ⟨Spec.VEnv.empty, ⟨fun _ _ h => (by cases h), fun _ h => False.elim h⟩,
    (vBoolDecl_wfb_of_fresh (InBound := InBound8) (bud := VBudget.empty) (okInd := fun _ => True)
      (by simp [InBound8]) rfl rfl rfl rfl).wf⟩

private theorem envBoolId_allDefEqs_w : ∀ df ∈ vBoolDecl.allDefEqs, envBoolId.defeqs df := by
  intro df h
  rw [show vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact (envBoolId_defeqs_iff_w df).mpr (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))

private theorem lkenvBoolId_recWf_gen {InBound bud oc}
    (hSync : IndBudSyncedFor InBound bud envBoolId vBoolDecl) :
    LkEnvRecWf InBound bud envBoolId oc lkenvBoolId := by
  obtain ⟨hCB, hCF, hCT, hCR, _⟩ := envBoolId_const_facts_w
  obtain ⟨_, _, hFindF, hFindT, _⟩ := lkenvBoolId_find_entries_w
  refine
    { rec_idx_lt := fun hf => by
        rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1; decide
      rec_lparams_len_lt := fun hf => by
        rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1; decide
      rec_rule_rhs_reduced := fun hf hmem => by
        rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1; cases hmem
      rec_rule_rhs_noProjNoLet := fun hf hmem => by
        rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1; cases hmem
      ctor_nfields_lt := fun hf => by
        rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · injection h with h1; subst h1; decide
        · injection h with h1; subst h1; decide
        · cases h
      induct_corr := fun hf => by
        rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · injection h with h1; subst h1
          refine ⟨vBoolDecl, 0, Nat.zero_lt_one, rfl, lkNmBool_toVName_w, rfl, rfl, rfl, rfl,
            (fun hc => by cases hc), envBoolId_declWf_w, envBoolId_allDefEqs_w, hCB, hCR, hSync,
            fun ci hci hci' => ?_⟩
          match ci, hci, hci' with
          | 0, _, _ => exact ⟨_, hFindF, lkNmBoolFalse_toVName_w, rfl, rfl, rfl, hCF⟩
          | 1, _, _ => exact ⟨_, hFindT, lkNmBoolTrue_toVName_w, rfl, rfl, rfl, hCT⟩
        · cases h
        · cases h
        · cases h
      ctor_in_induct := fun hfC hfI => by
        rcases lkenvBoolId_find_cases_w hfI with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · injection h with h1; subst h1
          rcases lkenvBoolId_find_cases_w hfC with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ |
            ⟨_, hc⟩
          · cases hc
          · cases hc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases hc
        · cases h
        · cases h
        · cases h
      rec_corr := fun hf => by
        rcases lkenvBoolId_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1
          have hMaj : UnivTcWhnfDeepWpBase.lkRecMajorInductName
              { toConstantVal := ⟨lkNmBoolRec, [lkNmU], lkBoolRecTy⟩
                all := [lkNmBool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
                rules := [], k := false, isUnsafe := false } = lkNmBool := by
            simp [UnivTcWhnfDeepWpBase.lkRecMajorInductName, lkBoolRecTy,
              UnivTcWhnfDeepWpBase.lkPeelBindersPure, UnivTcWhnfDeepWpBase.lkAppHeadConstNamePure]
          refine ⟨vBoolDecl, 0, Nat.zero_lt_one, lkNmBoolRec_toVName_w,
            (by rw [hMaj]; exact lkNmBool_toVName_w), rfl, rfl, rfl, rfl, rfl,
            envBoolId_declWf_w, envBoolId_allDefEqs_w, hCB, hCR, hSync,
            fun _ hmem => by cases hmem⟩ }

private theorem lkenvBoolIdRules_recWf_gen {InBound bud oc}
    (hSync : IndBudSyncedFor InBound bud envBoolId vBoolDecl) :
    LkEnvRecWf InBound bud envBoolId oc lkenvBoolIdRules := by
  obtain ⟨hCB, hCF, hCT, hCR, _⟩ := envBoolId_const_facts_w
  obtain ⟨_, _, hFindF, hFindT, _⟩ := lkenvBoolIdRules_find_entries_w
  have hTrRhs : ∀ (k : Nat), k < 3 →
      TrExprS envBoolId lkenvBoolIdRules [lkNmU] .empty
        (.lam .anonymous (.forallE .anonymous (.const lkNmBool []) (.sort (.param lkNmU)) .default)
          (.lam .anonymous (.app (.bvar 0) (.const lkNmBoolFalse []))
            (.lam .anonymous (.app (.bvar 1) (.const lkNmBoolTrue [])) (.bvar k) .default)
            .default) .default)
        (.lam (.forallE (.const vNameBool []) (.sort (.param 0)))
          (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
            (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar k)))) := by
    intro k hk
    have hBool : TrExprS envBoolId lkenvBoolIdRules [lkNmU] .empty
        (.const lkNmBool []) (.const vNameBool []) := by
      rw [← lkNmBool_toVName_w]; exact .const rfl
    have hSortU : TrExprS envBoolId lkenvBoolIdRules [lkNmU]
        (VLCtx.empty.pushLam none (.const vNameBool []))
        (.sort (.param lkNmU)) (.sort (.param 0)) :=
      .sort (by simp [lkLevelToVLevel, lkLookupParamIdx])
    have hMotive : TrExprS envBoolId lkenvBoolIdRules [lkNmU] .empty
        (.forallE .anonymous (.const lkNmBool []) (.sort (.param lkNmU)) .default)
        (.forallE (.const vNameBool []) (.sort (.param 0))) :=
      .forallE hBool hSortU
    have hF1 : TrExprS envBoolId lkenvBoolIdRules [lkNmU]
        (VLCtx.empty.pushLam none (.forallE (.const vNameBool []) (.sort (.param 0))))
        (.const lkNmBoolFalse []) (.const vNameBoolFalse []) := by
      rw [← lkNmBoolFalse_toVName_w]; exact .const rfl
    have hT2 : TrExprS envBoolId lkenvBoolIdRules [lkNmU]
        ((VLCtx.empty.pushLam none (.forallE (.const vNameBool []) (.sort (.param 0)))).pushLam
          none (.app (.bvar 0) (.const vNameBoolFalse [])))
        (.const lkNmBoolTrue []) (.const vNameBoolTrue []) := by
      rw [← lkNmBoolTrue_toVName_w]; exact .const rfl
    refine .lam hMotive (.lam (.app (.bvar rfl) hF1) (.lam (.app (.bvar rfl) hT2) (.bvar ?_)))
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  refine
    { rec_idx_lt := fun hf => by
        rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1; decide
      rec_lparams_len_lt := fun hf => by
        rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1; decide
      rec_rule_rhs_reduced := fun hf hmem => by
        rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1
          simp only [lkBoolRecInfoRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;>
            simp [lkBoolRuleFalse, lkBoolRuleTrue, lkExprLevelsReduced, LkLevel.IsReduced]
      rec_rule_rhs_noProjNoLet := fun hf hmem => by
        rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1
          simp only [lkBoolRecInfoRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;>
            simp [lkBoolRuleFalse, lkBoolRuleTrue, lkExprNoProjNoLet]
      ctor_nfields_lt := fun hf => by
        rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · injection h with h1; subst h1; decide
        · injection h with h1; subst h1; decide
        · cases h
      induct_corr := fun hf => by
        rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · injection h with h1; subst h1
          refine ⟨vBoolDecl, 0, Nat.zero_lt_one, rfl, lkNmBool_toVName_w, rfl, rfl, rfl, rfl,
            (fun hc => by cases hc), envBoolId_declWf_w, envBoolId_allDefEqs_w, hCB, hCR, hSync,
            fun ci hci hci' => ?_⟩
          match ci, hci, hci' with
          | 0, _, _ => exact ⟨_, hFindF, lkNmBoolFalse_toVName_w, rfl, rfl, rfl, hCF⟩
          | 1, _, _ => exact ⟨_, hFindT, lkNmBoolTrue_toVName_w, rfl, rfl, rfl, hCT⟩
        · cases h
        · cases h
        · cases h
      ctor_in_induct := fun hfC hfI => by
        rcases lkenvBoolIdRules_find_cases_w hfI with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · injection h with h1; subst h1
          rcases lkenvBoolIdRules_find_cases_w hfC with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨rfl, hc⟩ |
            ⟨rfl, hc⟩ | ⟨_, hc⟩
          · cases hc
          · cases hc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · cases hc
        · cases h
        · cases h
        · cases h
      rec_corr := fun hf => by
        rcases lkenvBoolIdRules_find_cases_w hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with h1; subst h1
          refine ⟨vBoolDecl, 0, Nat.zero_lt_one, lkNmBoolRec_toVName_w,
            (by rw [lkRecMajorInductName_boolRec_w]; exact lkNmBool_toVName_w),
            rfl, rfl, rfl, rfl, rfl, envBoolId_declWf_w, envBoolId_allDefEqs_w, hCB, hCR, hSync,
            fun rule hmem => ?_⟩
          simp only [lkBoolRecInfoRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact ⟨0, by decide, (vBoolDecl.mkRecRule 0
                ((vBoolDecl.types[0]'(by decide)).ctors[0]'(by decide))).rhs,
              lkNmBoolFalse_toVName_w, rfl, hCF, hTrRhs 1 (by decide), fun _ _ _ _ _ _ _ hT => hT⟩
          · exact ⟨1, by decide, (vBoolDecl.mkRecRule 1
                ((vBoolDecl.types[0]'(by decide)).ctors[1]'(by decide))).rhs,
              lkNmBoolTrue_toVName_w, rfl, hCT, hTrRhs 0 (by decide), fun _ _ _ _ _ _ _ hT => hT⟩ }

private theorem trEnvCastB_lkenvBoolIdRules {InBound budSub bud}
    (hwf : WFStd3CastB InBound budSub bud envBoolId (fun _ _ _ _ _ _ => False)) :
    TrEnvCastB InBound budSub bud envBoolId (fun _ _ _ _ _ _ => False) lkenvBoolIdRules := by
  obtain ⟨_, htrEnv, _, _, _, _, _, _, _, _, _, _⟩ := nv_all_meta_boolId_sort8
  obtain ⟨hFId, hFB, hFF, hFT, hFR⟩ := lkenvBoolId_find_entries_w
  refine ⟨hwf, fun nm ci hf => ?_, (fun h => by cases h), fun nm dv hf hsafe => ?_⟩
  · have hLift : ∀ {ci0 : LkConstInfo}, lkenvBoolId.find? nm = some ci0 →
        ci0.toConstantVal = ci.toConstantVal →
        ∃ vc : VConstant, envBoolId.constants (lkNameToVName nm) = some vc ∧
          ci.toConstantVal.levelParams.Nodup ∧ vc.uvars = ci.toConstantVal.levelParams.length ∧
          TrExprS envBoolId lkenvBoolIdRules ci.toConstantVal.levelParams .empty
            ci.toConstantVal.type vc.type := fun hf0 hEq => by
      obtain ⟨vc, hvc, hnd, hlen, htr⟩ := htrEnv.consts_tr nm _ hf0
      rw [hEq] at hnd hlen htr
      have hnp := trExprS_noProj_of_noMultiFieldStruct lkenvBoolId_noMultiFieldStruct_w htr
      exact ⟨vc, hvc, hnd, hlen, trExprS_of_noProj_lkenv_congr hnp htr⟩
    rcases lkenvBoolIdRules_find_cases_w hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hLift hFId rfl
    · exact hLift hFB rfl
    · exact hLift hFF rfl
    · exact hLift hFT rfl
    · exact hLift hFR rfl
  · have hf0 : lkenvBoolId.findDefn? nm = some dv := by
      simp only [LkEnv.findDefn?] at hf ⊢
      cases hF : lkenvBoolIdRules.find? nm with
      | none => rw [hF] at hf; cases hf
      | some ci =>
        rw [hF] at hf
        rcases lkenvBoolIdRules_find_cases_w hF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hFId]; exact hf
        · cases hf
        · cases hf
        · cases hf
        · cases hf
    obtain ⟨vc, val', hvc, htr, hdf⟩ := htrEnv.defns_tr nm dv hf0 hsafe
    have hnp := trExprS_noProj_of_noMultiFieldStruct lkenvBoolId_noMultiFieldStruct_w htr
    exact ⟨vc, val', hvc, trExprS_of_noProj_lkenv_congr hnp htr, hdf⟩

private theorem envBoolId_budBoolId_gModel_pack :
    (∀ U, GEnvModel boundedHierarchy8 budBoolId envBoolId U (fun _ => 1)
      (gBoolIdM boundedHierarchy8 budBoolId U (fun _ => 1))) ∧
    DefEqsSynInvB InBound8 budBoolId envBoolId ∧
    DefEqsLamInvCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) := by
  let hH := boundedHierarchy8
  have hIotaEq : vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  have hB2 : InBound8 2 := by simp [InBound8]
  have hokB : budBoolId.okConst vNameBool [] := Or.inl rfl
  have hokF : budBoolId.okConst vNameBoolFalse [] := Or.inr (Or.inl rfl)
  have hokT : budBoolId.okConst vNameBoolTrue [] := Or.inr (Or.inr (Or.inl rfl))
  have hneIdR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hneR_B : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneR_F : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneR_T : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneId_B : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneId_F : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneId_T : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIotaF_Id : boolIotaFalseDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hneIotaT_Id : boolIotaTrueDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hBRec : ∀ k, budBoolId.okConst vNameBool.mkRec [k] →
      InBound8 (k + 1) ∧ budBoolId.okDefEq boolIotaFalseDfB [k] ∧
      budBoolId.okDefEq boolIotaTrueDfB [k] := fun k h => by
    simp only [budBoolId, hneR_B, hneR_F, hneR_T, hneIdR.symm, false_or, false_and, or_false,
      true_and, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega,
      Or.inl ⟨by rw [hIotaEq]; exact List.mem_cons_self .., h⟩,
      Or.inl ⟨by rw [hIotaEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩⟩
  have hBIdC : ∀ k, budBoolId.okConst vNameMyId [k] →
      InBound8 (k + 1) ∧ budBoolId.okDefEq vMyIdDf [k] := fun k h => by
    simp only [budBoolId, hneId_B, hneId_F, hneId_T, hneIdR, false_or, false_and, true_and,
      List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr h⟩
  have hBIdD : ∀ k, budBoolId.okDefEq vMyIdDf [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameMyId [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false,
      hneIotaF_Id.symm, hneIotaT_Id.symm, false_and, false_or, true_and,
      List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
  have hBIotaF : ∀ k, budBoolId.okDefEq boolIotaFalseDfB [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameBool.mkRec [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false, hneIotaF_Id,
      true_or, true_and, false_and, or_false, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  have hBIotaT : ∀ k, budBoolId.okDefEq boolIotaTrueDfB [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameBool.mkRec [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false, hneIotaT_Id,
      or_true, true_and, false_and, or_false, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  exact
    ⟨fun U => gEnvModel_boolId hH (fun _ _ => Nat.le_refl 1) hB2 hokB hokF hokT
      hBRec hBIdC hBIdD (fun k h => (hBIotaF k h).1) (fun k h => (hBIotaT k h).1),
     defEqsSynInvB_boolId hH hB2 hokB hokF hokT (fun k h => (hBRec k h).1)
       (fun k h => (hBIdC k h).1) (fun k h => (hBIdD k h).1) hBIotaF hBIotaT,
     defEqsLamInvCastB_boolId hH (oc := fun _ _ _ _ _ _ => False) hB2 hokB hokF hokT
       (fun k h => (hBRec k h).1) (fun k h => (hBIdC k h).1) (fun k h => (hBIdD k h).1)
       hBIotaF hBIotaT⟩

private theorem envBoolId_budQuotSynced_w {bud} : BudQuotSynced bud envBoolId := fun hQ => by
  have hneIdQ : vNameQuot ≠ vNameMyId := VName.mkStr1_ne_of_ne (by decide)
  have hneRQ : vNameQuot ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "rec"
  have hneTQ : vNameQuot ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "true"
  have hneFQ : vNameQuot ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Quot" "Bool" "false"
  have hneBQ : vNameQuot ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hNone : envBoolId.constants vNameQuot = none := by
    rw [envBoolId_const_eq_w]; simp [hneIdQ, hneRQ, hneTQ, hneFQ, hneBQ]
  have hSome := hQ.1; rw [hNone] at hSome; cases hSome

private theorem envBoolId_budEtaSynced_w {bud} : BudEtaSynced bud envBoolId :=
  fun _ _ _ _ _ heta hdf => False.elim (envBoolId_no_k_eta_w.2 hdf heta)

private theorem envBoolId_defEqsConstInv_top : DefEqsConstInvB VBudget.top envBoolId := by
  intro df us hdf _ _
  have hneId : boolIotaFalseDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  rcases (envBoolId_defeqs_iff_w df).mp hdf with rfl | rfl | rfl
  · exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · obtain ⟨_, _, _, _, hCI⟩ := envBoolId_const_facts_w
    refine ⟨fun c ls h => ?_, fun _ _ h => (by cases h)⟩
    dsimp [vMyIdDf] at h; injection h with hc hls; subst hc; subst hls
    exact ⟨⟨1, vMyIdTy⟩, hCI, rfl, trivial⟩

/-! ## 2. Regime B Unbounded `StrengthenLcUninhWf` (Covers `.letE` Under Uninhabited Binders!) -/

private def liftPreDeclW (k : Nat) : VLocalDecl → VLocalDecl
  | .vlam T => .vlam (T.liftN 1 k)
  | .vlet T V => .vlet (T.liftN 1 k) (V.liftN 1 k)

private def liftPreW : List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (o, d) :: rs => (o, liftPreDeclW (vLCtxToVCtx rs).length d) :: liftPreW rs

private theorem vLCtxToVCtx_append_w :
    ∀ (pre rest : List (Option LkName × VLocalDecl)),
      vLCtxToVCtx (pre ++ rest) = vLCtxToVCtx pre ++ vLCtxToVCtx rest
  | [], _ => rfl
  | (_, .vlam _) :: rs, rest => by simp [vLCtxToVCtx, vLCtxToVCtx_append_w rs rest]
  | (_, .vlet _ _) :: rs, rest => by simp [vLCtxToVCtx, vLCtxToVCtx_append_w rs rest]

private theorem vLCtxToVCtx_liftPre_ctxLift_w (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ pre0 : List (Option LkName × VLocalDecl),
      CtxLift (vLCtxToVCtx pre0).length 1 (vLCtxToVCtx (pre0 ++ rest))
        (vLCtxToVCtx (liftPreW pre0 ++ (none, .vlam A) :: rest))
  | [] => by simpa [liftPreW, vLCtxToVCtx] using CtxLift.zero (Δ := [A]) (Γ := vLCtxToVCtx rest) rfl
  | (_, .vlam _) :: rs => by
      simp only [liftPreW, liftPreDeclW, List.cons_append, vLCtxToVCtx, List.length_cons]
      exact .succ (vLCtxToVCtx_liftPre_ctxLift_w A rest rs)
  | (_, .vlet _ _) :: rs => by
      simp only [liftPreW, liftPreDeclW, List.cons_append, vLCtxToVCtx]
      exact vLCtxToVCtx_liftPre_ctxLift_w A rest rs

private theorem vLCtxLookupBVar_liftPre_drop_w (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ (pre0 : List (Option LkName × VLocalDecl)) (i : Nat) (x' : VExpr),
      i ≠ pre0.length →
      vLCtxLookupBVar (liftPreW pre0 ++ (none, .vlam A) :: rest) i = some x' →
      ∃ x0', vLCtxLookupBVar (pre0 ++ rest) (if i < pre0.length then i else i - 1) = some x0' ∧
        x' = x0'.liftN 1 (vLCtxToVCtx pre0).length
  | [], i, x', hne, hlu => by
      cases i with
      | zero => exact absurd rfl hne
      | succ k =>
        simp only [liftPreW, List.nil_append, vLCtxLookupBVar, Option.map_eq_some_iff] at hlu
        obtain ⟨x0, hx0, rfl⟩ := hlu
        exact ⟨x0, by simpa [vLCtxToVCtx] using hx0, rfl⟩
  | (_, .vlam _) :: rs, i, x', hne, hlu => by
      cases i with
      | zero =>
        simp only [liftPreW, liftPreDeclW, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hlu
        subst hlu
        exact ⟨.bvar 0, by simp [vLCtxLookupBVar], by simp [vLCtxToVCtx, VExpr.liftN]⟩
      | succ k =>
        simp only [liftPreW, liftPreDeclW, List.cons_append, vLCtxLookupBVar,
          Option.map_eq_some_iff] at hlu
        obtain ⟨y', hy', rfl⟩ := hlu
        have hkne : k ≠ rs.length := fun h => hne (by simp [h])
        obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupBVar_liftPre_drop_w A rest rs k y' hkne hy'
        by_cases hklt : k < rs.length
        · have h1 : k + 1 < rs.length + 1 := by omega
          rw [ite_eq_left hklt] at hy0
          refine ⟨y0.liftN 1 0, by simp [List.length_cons, h1, vLCtxLookupBVar, hy0], ?_⟩
          have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
          simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
        · have h1 : ¬ (k + 1 < rs.length + 1) := by omega
          rw [ite_eq_right hklt] at hy0
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          subst hm
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hsub] at hy0
          refine ⟨y0.liftN 1 0, ?_, ?_⟩
          · simp only [List.length_cons, h1, ↓reduceIte, Nat.add_sub_cancel, List.cons_append,
              vLCtxLookupBVar, hy0, Option.map_some]
          · have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
            simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
  | (_, .vlet _ val) :: rs, i, x', hne, hlu => by
      cases i with
      | zero =>
        simp only [liftPreW, liftPreDeclW, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hlu
        subst hlu
        exact ⟨val, by simp [vLCtxLookupBVar], rfl⟩
      | succ k =>
        simp only [liftPreW, liftPreDeclW, List.cons_append, vLCtxLookupBVar] at hlu
        have hkne : k ≠ rs.length := fun h => hne (by simp [h])
        obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupBVar_liftPre_drop_w A rest rs k x' hkne hlu
        by_cases hklt : k < rs.length
        · have h1 : k + 1 < rs.length + 1 := by omega
          rw [ite_eq_left hklt] at hy0
          exact ⟨y0, by simp [List.length_cons, h1, vLCtxLookupBVar, hy0], rfl⟩
        · have h1 : ¬ (k + 1 < rs.length + 1) := by omega
          rw [ite_eq_right hklt] at hy0
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          subst hm
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hsub] at hy0
          exact ⟨y0, by
            simp only [List.length_cons, h1, ↓reduceIte, Nat.add_sub_cancel, List.cons_append,
              vLCtxLookupBVar, hy0], rfl⟩

private theorem vLCtxLookupFVar_liftPre_drop_w (A : VExpr)
    (rest : List (Option LkName × VLocalDecl)) :
    ∀ (pre0 : List (Option LkName × VLocalDecl)) (fid : LkName) (x' : VExpr),
      (∀ p ∈ pre0, p.1 = none) →
      vLCtxLookupFVar (liftPreW pre0 ++ (none, .vlam A) :: rest) fid = some x' →
      ∃ x0', vLCtxLookupFVar (pre0 ++ rest) fid = some x0' ∧
        x' = x0'.liftN 1 (vLCtxToVCtx pre0).length
  | [], fid, x', _, hlu => by
      simp only [liftPreW, List.nil_append, vLCtxLookupFVar, Option.map_eq_some_iff] at hlu
      obtain ⟨x0, hx0, rfl⟩ := hlu; exact ⟨x0, hx0, rfl⟩
  | (onm, .vlam B) :: rs, fid, x', hNoF, hlu => by
      have hnone : onm = none := hNoF (onm, .vlam B) List.mem_cons_self
      subst hnone
      simp only [liftPreW, liftPreDeclW, List.cons_append, vLCtxLookupFVar,
        Option.map_eq_some_iff] at hlu
      obtain ⟨y', hy', rfl⟩ := hlu
      obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupFVar_liftPre_drop_w A rest rs fid y'
        (fun q hq => hNoF q (List.mem_cons_of_mem _ hq)) hy'
      refine ⟨y0.liftN 1 0, by simp [vLCtxLookupFVar, hy0], ?_⟩
      have hc := VExpr.liftN_liftN_comm y0 1 1 0 (vLCtxToVCtx rs).length (Nat.zero_le _)
      simpa [vLCtxToVCtx, Nat.add_comm] using hc.symm
  | (onm, .vlet _ _) :: rs, fid, x', hNoF, hlu => by
      have hnone : onm = none := hNoF (onm, _) List.mem_cons_self
      subst hnone
      simp only [liftPreW, liftPreDeclW, List.cons_append, vLCtxLookupFVar] at hlu
      obtain ⟨y0, hy0, rfl⟩ := vLCtxLookupFVar_liftPre_drop_w A rest rs fid x'
        (fun q hq => hNoF q (List.mem_cons_of_mem _ hq)) hlu
      exact ⟨y0, by simp [vLCtxLookupFVar, hy0], rfl⟩

private theorem strengthenLcUninhWf_regimeB_of_gEnvModel
    (H : SemHierarchy (fun _ => True)) {env : Spec.VEnv} {lkenv : LkEnv} {v : Nat → Nat}
    (hcl : env.Closed) (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H VBudget.top env U v M)
    (hSyn : DefEqsSynInvB (fun _ => True) VBudget.top env)
    (hLam : DefEqsLamInvCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False))
    (hnm : NoMultiFieldStruct lkenv) :
    StrengthenLcUninhWf (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False) lkenv v := by
  intro lps Δ A e e' T hWf hlc _ htr hT
  obtain ⟨M, hMU⟩ := hM lps.length
  have h13 : CastBTypeTo13Wf (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False) v :=
    castBTypeTo13Wf_of_gEnvModel H hcl hvPos hM hSyn
  have hPi : DefEqsPiInvCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False) :=
    fun df _ hdf _ _ =>
      ⟨fun X Y h => False.elim ((hSyn.no_forallE df hdf).1 X Y h),
       fun X Y h => False.elim ((hSyn.no_forallE df hdf).2 X Y h)⟩
  have hApp : DefEqsAppInvCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False) :=
    fun df _ hdf _ _ =>
      ⟨fun f a h => False.elim ((hSyn.no_app df hdf).1 f a h),
       fun f a h => False.elim ((hSyn.no_app df hdf).2 f a h)⟩
  have hToCast : ∀ {Γ : List VExpr}, CtxWf13 env lps.length Γ →
      CtxWfCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False) lps.length v Γ := by
    intro Γ hw; induction hw with
    | nil => exact .nil
    | cons _ hA ih => exact .cons ih trivial (isDefEqB_to_castB (isDefEq_to_isDefEqB_unbounded hA))
  have hTo13 : ∀ {Γ : List VExpr},
      CtxWfCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False) lps.length v Γ →
      CtxWf13 env lps.length Γ := by
    intro Γ hw; induction hw with
    | nil => exact .nil
    | cons hTail _ hA ih =>
      exact .cons ih
        (isDefEqCastB_to_env_isDefEq_wf H hcl (fun i _ => hvPos i) hMU hSyn hTail hA)
  have hWf1_0 : CtxWf13 env lps.length (A :: Δ.toVCtx) := hTo13 hWf
  have hWf0_0 : CtxWf13 env lps.length Δ.toVCtx := by
    cases hWf1_0 with | cons h0 _ => exact h0
  have hnp : lkExprNoProj e := trExprS_noProj_of_noMultiFieldStruct hnm htr
  have hMain : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprS env lkenv lps Δ1 x x' → lkExprNoProj x →
      ∀ (pre0 : List (Option LkName × VLocalDecl)),
        Δ1 = ⟨liftPreW pre0 ++ (none, .vlam A) :: Δ.entries⟩ →
        (∀ p ∈ pre0, p.1 = none) →
        x.structLooseBVarRange ≤ pre0.length →
        CtxWf13 env lps.length (vLCtxToVCtx pre0 ++ Δ.toVCtx) →
        CtxWf13 env lps.length (vLCtxToVCtx (liftPreW pre0) ++ A :: Δ.toVCtx) →
        (∃ Tx, HasTypeCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False)
          lps.length v (vLCtxToVCtx (liftPreW pre0) ++ A :: Δ.toVCtx) x' Tx) →
        ∃ x0', TrExprS env lkenv lps ⟨pre0 ++ Δ.entries⟩ x x0' ∧
          x' = x0'.liftN 1 (vLCtxToVCtx pre0).length := by
    intro Δ1 x x' htrX; induction htrX with
    | @bvar _ i x' hlu =>
      intro _ pre0 hEq _ hRng _ _ _; subst hEq
      have hiLt : i < pre0.length := by simp only [LkExpr.structLooseBVarRange] at hRng; omega
      obtain ⟨x0', hx0', hlift⟩ :=
        vLCtxLookupBVar_liftPre_drop_w A Δ.entries pre0 i x' (Nat.ne_of_lt hiLt) hlu
      rw [ite_eq_left hiLt] at hx0'; exact ⟨x0', .bvar hx0', hlift⟩
    | @fvar _ fid x' hlu =>
      intro _ pre0 hEq hNoF _ _ _ _; subst hEq
      obtain ⟨x0', hx0', hlift⟩ := vLCtxLookupFVar_liftPre_drop_w A Δ.entries pre0 fid x' hNoF hlu
      exact ⟨x0', .fvar hx0', hlift⟩
    | sort hu => intro _ _ _ _ _ _ _ _; exact ⟨_, .sort hu, rfl⟩
    | const hus => intro _ _ _ _ _ _ _ _; exact ⟨_, .const hus, rfl⟩
    | app _ _ ihf iha =>
      intro hnpX pre0 hEq hNoF hRng hWf0 hWf1 hTx
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨_, hTx'⟩ := hTx
      obtain ⟨_, _, hf, ha⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) hTx'
      obtain ⟨f0, hf0, rfl⟩ :=
        ihf hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng) hWf0 hWf1 ⟨_, hf⟩
      obtain ⟨a0, ha0, rfl⟩ :=
        iha hnpX.2 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_right _ _) hRng) hWf0 hWf1 ⟨_, ha⟩
      exact ⟨.app f0 a0, .app hf0 ha0, rfl⟩
    | @lam _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 hEq hNoF hRng hWf0 hWf1 hTx
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨_, hTx'⟩ := hTx
      obtain ⟨uA, B, _, hA, hB⟩ := isDefEqCastB_lam_inv hcl hLam (fun hc => False.elim hc) hTx'
      obtain ⟨t0, ht0, rfl⟩ :=
        iht hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng) hWf0 hWf1 ⟨_, hA⟩
      have hA13 : env.HasType lps.length (vLCtxToVCtx (liftPreW pre0) ++ A :: Δ.toVCtx)
          (t0.liftN 1 (vLCtxToVCtx pre0).length)
          ((VExpr.sort uA).liftN 1 (vLCtxToVCtx pre0).length) :=
        isDefEqCastB_to_env_isDefEq_wf H hcl (fun i _ => hvPos i) hMU hSyn (hToCast hWf1) hA
      have hLift := vLCtxToVCtx_liftPre_ctxLift_w A Δ.entries pre0
      rw [vLCtxToVCtx_append_w, vLCtxToVCtx_append_w] at hLift; simp only [vLCtxToVCtx] at hLift
      have hA0 : env.HasType lps.length (vLCtxToVCtx pre0 ++ Δ.toVCtx) t0 (.sort uA) :=
        ctx_strengthen_env_hasType_unbounded_of_gEnvModel H hcl (fun i _ => hvPos i) hMU hSyn
          hWf0 hWf1 hLift hA13
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0) (by rw [hEq]; rfl) hNoFB hRngB
        (.cons hWf0 hA0) (.cons hWf1 hA13) ⟨B, hB⟩
      exact ⟨.lam t0 b0, .lam ht0 hb0, rfl⟩
    | @forallE _ _ _ body _ _ _ _ _ iht ihb =>
      intro hnpX pre0 hEq hNoF hRng hWf0 hWf1 hTx
      simp only [LkExpr.structLooseBVarRange] at hRng
      obtain ⟨_, hTx'⟩ := hTx
      obtain ⟨uA, _, hA⟩ := isDefEqCastB_pi_inv hcl hPi (fun hc => False.elim hc) hTx'
      obtain ⟨uB, _, hB⟩ := isDefEqCastB_pi_inv_cod hcl hPi (fun hc => False.elim hc) hTx'
      obtain ⟨t0, ht0, rfl⟩ :=
        iht hnpX.1 pre0 hEq hNoF (Nat.le_trans (Nat.le_max_left _ _) hRng) hWf0 hWf1 ⟨_, hA⟩
      have hA13 : env.HasType lps.length (vLCtxToVCtx (liftPreW pre0) ++ A :: Δ.toVCtx)
          (t0.liftN 1 (vLCtxToVCtx pre0).length)
          ((VExpr.sort uA).liftN 1 (vLCtxToVCtx pre0).length) :=
        isDefEqCastB_to_env_isDefEq_wf H hcl (fun i _ => hvPos i) hMU hSyn (hToCast hWf1) hA
      have hLift := vLCtxToVCtx_liftPre_ctxLift_w A Δ.entries pre0
      rw [vLCtxToVCtx_append_w, vLCtxToVCtx_append_w] at hLift; simp only [vLCtxToVCtx] at hLift
      have hA0 : env.HasType lps.length (vLCtxToVCtx pre0 ++ Δ.toVCtx) t0 (.sort uA) :=
        ctx_strengthen_env_hasType_unbounded_of_gEnvModel H hcl (fun i _ => hvPos i) hMU hSyn
          hWf0 hWf1 hLift hA13
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlam t0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlam t0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ := ihb hnpX.2 ((none, .vlam t0) :: pre0) (by rw [hEq]; rfl) hNoFB hRngB
        (.cons hWf0 hA0) (.cons hWf1 hA13) ⟨.sort uB, hB⟩
      exact ⟨.forallE t0 b0, .forallE ht0 hb0, rfl⟩
    | @letE _ _ _ _ body _ t1 v1 _ u _ _ hTy hVal _ iht ihv ihb =>
      intro hnpX pre0 hEq hNoF hRng hWf0 hWf1 hTx; subst hEq
      simp only [LkExpr.structLooseBVarRange] at hRng
      have h12 : max _ _ ≤ pre0.length := Nat.le_trans (Nat.le_max_left _ _) hRng
      have hTyC : HasTypeCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False)
          lps.length v (vLCtxToVCtx (liftPreW pre0) ++ A :: Δ.toVCtx) t1 (.sort u) := by
        simpa [HasTypeCastB, VLCtx.toVCtx, vLCtxToVCtx_append_w, vLCtxToVCtx] using
          isDefEqB_to_castB (oneCtor := fun _ _ _ _ _ _ => False)
            (isDefEq_to_isDefEqB_unbounded (v := v) hTy)
      have hValC : HasTypeCastB (fun _ => True) VBudget.top env (fun _ _ _ _ _ _ => False)
          lps.length v (vLCtxToVCtx (liftPreW pre0) ++ A :: Δ.toVCtx) v1 t1 := by
        simpa [HasTypeCastB, VLCtx.toVCtx, vLCtxToVCtx_append_w, vLCtxToVCtx] using
          isDefEqB_to_castB (oneCtor := fun _ _ _ _ _ _ => False)
            (isDefEq_to_isDefEqB_unbounded (v := v) hVal)
      obtain ⟨t0, ht0, rfl⟩ :=
        iht hnpX.1 pre0 rfl hNoF (Nat.le_trans (Nat.le_max_left _ _) h12) hWf0 hWf1 ⟨_, hTyC⟩
      obtain ⟨v0, hv0, rfl⟩ :=
        ihv hnpX.2.1 pre0 rfl hNoF (Nat.le_trans (Nat.le_max_right _ _) h12) hWf0 hWf1 ⟨_, hValC⟩
      have hLift := vLCtxToVCtx_liftPre_ctxLift_w A Δ.entries pre0
      rw [vLCtxToVCtx_append_w, vLCtxToVCtx_append_w] at hLift; simp only [vLCtxToVCtx] at hLift
      have hTy' : env.HasType lps.length (vLCtxToVCtx (liftPreW pre0) ++ A :: Δ.toVCtx)
          (t0.liftN 1 (vLCtxToVCtx pre0).length)
          ((VExpr.sort u).liftN 1 (vLCtxToVCtx pre0).length) := by
        simpa [VLCtx.toVCtx, vLCtxToVCtx_append_w, vLCtxToVCtx, VExpr.liftN] using hTy
      have hVal' : env.HasType lps.length (vLCtxToVCtx (liftPreW pre0) ++ A :: Δ.toVCtx)
          (v0.liftN 1 (vLCtxToVCtx pre0).length) (t0.liftN 1 (vLCtxToVCtx pre0).length) := by
        simpa [VLCtx.toVCtx, vLCtxToVCtx_append_w, vLCtxToVCtx] using hVal
      have hTy0 : env.HasType lps.length (VLCtx.toVCtx ⟨pre0 ++ Δ.entries⟩) t0 (.sort u) := by
        simpa [VLCtx.toVCtx, vLCtxToVCtx_append_w] using
          ctx_strengthen_env_hasType_unbounded_of_gEnvModel H hcl (fun i _ => hvPos i) hMU hSyn
            hWf0 hWf1 hLift hTy'
      have hVal0 : env.HasType lps.length (VLCtx.toVCtx ⟨pre0 ++ Δ.entries⟩) v0 t0 := by
        simpa [VLCtx.toVCtx, vLCtxToVCtx_append_w] using
          ctx_strengthen_env_hasType_unbounded_of_gEnvModel H hcl (fun i _ => hvPos i) hMU hSyn
            hWf0 hWf1 hLift hVal'
      have hRngB : body.structLooseBVarRange ≤ ((none, .vlet t0 v0) :: pre0).length := by
        have h1 := Nat.le_trans (Nat.le_max_right _ _) hRng; simp only [List.length_cons]; omega
      have hNoFB : ∀ p ∈ ((none, .vlet t0 v0) :: pre0), p.1 = none := fun p hp =>
        (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hNoF p)
      obtain ⟨b0, hb0, rfl⟩ :=
        ihb hnpX.2.2 ((none, .vlet t0 v0) :: pre0) rfl hNoFB hRngB hWf0 hWf1 hTx
      exact ⟨b0, .letE ht0 hv0 hTy0 hVal0 hb0, rfl⟩
    | @lit _ l =>
      intro _ _ _ _ _ _ _ _
      have hnat : ∀ n : Nat, (trNatLit n).ClosedN 0 := fun n => by
        induction n with | zero => trivial | succ _ ihn => exact ⟨trivial, ihn⟩
      have hclL : (trLit l).ClosedN 0 := by
        cases l with
        | natVal n => exact hnat n
        | strVal bs => exact (trStrLit_wf lps.length 0 bs).2
      exact ⟨trLit l, .lit, (VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le _) hclL)).symm⟩
    | mdata _ ih =>
      intro hnpX pre0 hEq hNoF hRng hWf0 hWf1 hTx
      obtain ⟨e0, he0, rfl⟩ := ih hnpX pre0 hEq hNoF hRng hWf0 hWf1 hTx
      exact ⟨e0, .mdata he0, rfl⟩
    | proj _ _ => intro hnpX _ _ _ _ _ _ _; exact False.elim hnpX
  obtain ⟨e0', htr0, rfl⟩ := hMain htr hnp [] rfl (fun _ h => nomatch h)
    (by simp [lkExprLC] at hlc; omega) hWf0_0 hWf1_0 ⟨T, hT⟩
  obtain ⟨T0, hT0⟩ :=
    ctx_strengthen_castB_wf_of_gEnvModel H VBudget.top env lps.length v hcl (fun i _ => hvPos i)
      hMU hSyn hWf hT
  exact ⟨e0', T0, htr0, hT0, hT⟩

/-! ## 3. Shared Assembly Helper for `envBoolId` at `Sort 0..8` (`budBoolId`) -/

private theorem envBoolId_bounded8_core_pack {lkenv : LkEnv}
    (htrEnv : TrEnvCastB InBound8 budBoolId budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenv)
    (hnm : NoMultiFieldStruct lkenv)
    (hNoEta : ∀ sn iv, lkenv.find? sn = some (.inductInfo iv) → iv.hasEta = false)
    (hNoOneCtor : ∀ ivVal ctorNm,
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      ivVal.ctors = [ctorNm] → False)
    (hRecWf : LkEnvRecWf InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenv) :
    WhnfRecCicRulesCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenv (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    TcDefEqStructCastBMetaCoreWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenv (fun _ => 1) ∧
    TcDeltaCastMeta InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenv ∧
    TcInferCastBMetaWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenv (fun _ => 1) := by
  have hIB : InBoundWf InBound8 := inBoundWf_le8
  obtain ⟨_, _, _, _, hDelta0, _, _, _, _, _, _, _⟩ := nv_all_meta_boolId_sort8
  obtain ⟨hMU, hSyn, hLam⟩ := envBoolId_budBoolId_gModel_pack
  obtain ⟨Md, hMd⟩ := envBoolId_dEnvModel_budBoolId
  have hM : ∀ U, ∃ M, GEnvModel boundedHierarchy8 budBoolId envBoolId U (fun _ => 1) M :=
    fun U => ⟨_, hMU U⟩
  have hPi : DefEqsPiInvCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) :=
    fun df _ hdf _ _ =>
      ⟨fun A B h => False.elim ((hSyn.no_forallE df hdf).1 A B h),
       fun A B h => False.elim ((hSyn.no_forallE df hdf).2 A B h)⟩
  have hApp : DefEqsAppInvCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) :=
    fun df _ hdf _ _ =>
      ⟨fun f a h => False.elim ((hSyn.no_app df hdf).1 f a h),
       fun f a h => False.elim ((hSyn.no_app df hdf).2 f a h)⟩
  have hSort : DefEqsSortInvCastB InBound8 budBoolId envBoolId :=
    fun df _ hdf _ _ =>
      ⟨fun l h => False.elim ((hSyn.no_sort df hdf).1 l h),
       fun l h => False.elim ((hSyn.no_sort df hdf).2 l h)⟩
  have hConst : DefEqsConstInvB budBoolId envBoolId := hDelta0.const_inv
  have hDelta : TcDeltaCastMeta InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenv :=
    tcDeltaCastMeta_of_noMultiFieldStruct_exact hIB htrEnv.wf_cast hPi hApp hConst hSort hnm
  have hCore : TcDefEqStructCastBMetaCore InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenv (fun _ => 1) :=
    tcDefEqStructCastBMetaCore_of_noEta_exact hIB htrEnv.wf_cast hPi hApp hConst hSort hLam
      hnm hNoEta
  have hWhnfBeta := whnfRecCicRulesCastBWf_and_betaOneWf_of_gEnvModel boundedHierarchy8 hIB htrEnv
    hDelta.castMeta hApp hConst envBoolId_budQuotSynced_w envBoolId_budEtaSynced_w
    envBoolId_natOps_sound_w hRecWf (projArityOk_of_noMultiFieldStruct_w hnm)
    (fun {_ decl df} _ _ hall hk =>
      False.elim (envBoolId_no_k_eta_w.1 (hall df (by simp [VInductDecl.allDefEqs, hk])) hk))
    (fun {decl df} hall heta =>
      envBoolId_no_k_eta_w.2 (hall df (by simp [VInductDecl.allDefEqs, heta])) heta)
    (fun _ => Nat.le_refl 1) hM hSyn hLam
    (fun {U _ _ _ _ _ _ _} hwf hInd hPiT hI =>
      pi_ind_disj_boolId boundedHierarchy8 (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hPiT hI)
    (fun {U _ _ _ _ _} hwf hInd hI =>
      sort_ind_disj_boolId boundedHierarchy8 (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hI)
    (fun _ hQ _ _ _ _ _ _ => quot_inj_boolId (_x := .sort .zero) hQ)
    (fun {U _ _ _ _ _ _ _ _ _ _ _} hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
      ind_inj_boolId boundedHierarchy8 (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hc hP1 hI1 hP2
        hI2 hx1 hx2)
    hNoOneCtor
  exact ⟨hWhnfBeta.1, hWhnfBeta.2,
    tcDefEqStructCastBMetaCoreWf_of_gEnvModel boundedHierarchy8 hCore hMd hnm
      (fun _ => Nat.le_refl 1) hM hSyn,
    hDelta,
    tcInferCastBMetaWf_of_gEnvModel boundedHierarchy8 hDelta.castMeta hConst hLam hnm
      (fun _ => Nat.le_refl 1) hM hSyn⟩

private theorem boolRec_app_typed_w (maj : VExpr)
    (hMaj : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] maj (.const vNameBool [])) :
    let m : VExpr := .lam (.const vNameBool []) (.const vNameBool [])
    HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) []
      (VExpr.apps (.const vNameBool.mkRec [.succ .zero])
        [m, .const vNameBoolTrue [], .const vNameBoolFalse [], maj])
      (.app m maj) := by
  intro m
  obtain ⟨hCB, hCF, hCT, hCR, _⟩ := envBoolId_const_facts_w
  have hBoolTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBool []) (.sort (.succ .zero)) :=
    .constDF hCB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (Or.inl rfl)
  have hBoolTy1 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.const vNameBool []] (.const vNameBool []) (.sort (.succ .zero)) := by
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.liftN envBoolId_closed (oneCtor := fun _ _ _ _ _ _ => False)
        (fun hc => False.elim hc) (CtxLift.zero (Δ := [.const vNameBool []]) rfl) hBoolTy
  have hFalseTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolFalse []) (.const vNameBool []) :=
    .constDF hCF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (Or.inr (Or.inl rfl))
  have hTrueTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF hCT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (Or.inr (Or.inr (Or.inl rfl)))
  have hmTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] m (.forallE (.const vNameBool []) (.sort (.succ .zero))) :=
    .lamDF (by simp [InBound8, VLevel.eval]) hBoolTy hBoolTy1
  have hmBeta : ∀ x, HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] x (.const vNameBool []) →
      IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        0 (fun _ => 1) [] (.app m x) (.const vNameBool []) (.sort (.succ .zero)) := fun x hx => by
    simpa [m, VExpr.inst] using
      IsDefEqCastB.beta (InBound := InBound8) (bud := budBoolId) (env := envBoolId)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := 0) (v := fun _ => 1)
        (by simp [InBound8, VLevel.eval]) hBoolTy hBoolTy1 hx
  have hRecTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBool.mkRec [.succ .zero])
      (boolRecTyB.instL [.succ .zero]) :=
    .constDF hCR rfl rfl (fun _ h => by simp at h; subst h; trivial)
      (fun _ h => by simp at h; subst h; trivial) (.cons (VLevel.equiv_refl _) .nil)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [VLevel.eval]⟩))))
  have h1 := IsDefEqCastB.appDF hRecTy hmTy
  have h1' : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.app (.const vNameBool.mkRec [.succ .zero]) m)
      (.forallE (.app m (.const vNameBoolFalse []))
        (.forallE (.app m (.const vNameBoolTrue []))
          (.forallE (.const vNameBool []) (.app m (.bvar 0))))) := by
    simpa [HasTypeCastB, boolRecTyB, m, VExpr.instL, VExpr.inst, VExpr.liftN] using h1
  have hT1 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolTrue []) (.app m (.const vNameBoolFalse [])) :=
    .defeq (by simp [InBound8, VLevel.eval]) (.symm (hmBeta _ hFalseTy)) hTrueTy
  have h2' : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) []
      (.app (.app (.const vNameBool.mkRec [.succ .zero]) m) (.const vNameBoolTrue []))
      (.forallE (.app m (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app m (.bvar 0)))) := by
    simpa [HasTypeCastB, m, VExpr.inst, VExpr.liftN] using IsDefEqCastB.appDF h1' hT1
  have hT2 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolFalse []) (.app m (.const vNameBoolTrue [])) :=
    .defeq (by simp [InBound8, VLevel.eval]) (.symm (hmBeta _ hTrueTy)) hFalseTy
  have h3' : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) []
      (.app (.app (.app (.const vNameBool.mkRec [.succ .zero]) m) (.const vNameBoolTrue []))
        (.const vNameBoolFalse []))
      (.forallE (.const vNameBool []) (.app m (.bvar 0))) := by
    simpa [HasTypeCastB, m, VExpr.inst, VExpr.liftN] using IsDefEqCastB.appDF h2' hT2
  simpa [HasTypeCastB, VExpr.apps, m, VExpr.inst, VExpr.liftN, VExpr.liftN_zero] using
    IsDefEqCastB.appDF h3' hMaj

public section

/-! ## 4. Zero-Hypothesis Concrete Witness 1 on Canonical `envBoolId` (`Sort 0..8`, `<= std3`) -/

/-- **Concrete `0`-Hypothesis (`isForall = false`, `<= std3`) Wave-E6 Witness 1 on `envBoolId`
(`budBoolId`, `lkenvBoolId`, `Sort 0..8`):**
UNCONDITIONALLY (**0** CR hypotheses, **0** `OmegaInaccessible`, **0** unguarded-`Γ` `→ False`!)
jointly inhabits ALL upgraded Wave-D `CtxWfCastB`-guarded meta contracts directly via
`SF-E5-CicCrNorm`'s `gEnvModel_boolId`:
1. `WhnfRecCicRulesCastBWf InBound8 budBoolId envBoolId False lkenvBoolId (fun _ => 1)`,
2. `BetaOneSoundCastBWf InBound8 budBoolId envBoolId False (fun _ => 1)`,
3. `TcDefEqStructCastBMetaCoreWf InBound8 budBoolId envBoolId False lkenvBoolId (fun _ => 1)`,
4. `TcDeltaCastMeta InBound8 budBoolId envBoolId False lkenvBoolId`,
5. `TcInferCastBMetaWf InBound8 budBoolId envBoolId False lkenvBoolId (fun _ => 1)`,
6. Live positive derivations exercising non-empty `CtxWfCastB` `[Bool]`, live `BetaOneSoundCastBWf`,
   live `TcDefEqStructCastBMetaCoreWf.strengthen_lc` under `[Bool]`, live `Bool.rec` iota rule at
   `Sort 1`, live `myId.{1}` delta unfolding, AND live `UnivWaveDCtxWfBind` `Bind` realization! -/
theorem wit_waveDCtxWf_boolId_bounded8_zero_hyp :
    WhnfRecCicRulesCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolId (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    TcDefEqStructCastBMetaCoreWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolId (fun _ => 1) ∧
    TcDeltaCastMeta InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolId ∧
    TcInferCastBMetaWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolId (fun _ => 1) ∧
    -- Live positive exercises (non-empty `CtxWfCastB`, β-step, `strengthen_lc`, iota, delta):
    (CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [.const vNameBool []] ∧
     IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [.const vNameBool []]
       (.app (.lam (.const vNameBool []) (.bvar 0)) (.const vNameBoolTrue []))
       (.const vNameBoolTrue []) (.const vNameBool []) ∧
     (∃ e0' T0,
       TrExprS envBoolId lkenvBoolId [] .empty (.const lkNmBoolTrue []) e0' ∧
       HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
         0 (fun _ => 1) [] e0' T0 ∧
       IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
         0 (fun _ => 1) [.const vNameBool []]
         (.const vNameBoolTrue []) (e0'.liftN 1 0) (.const vNameBool [])) ∧
     IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (boolIotaFalseDfB.lhs.instL [.succ .zero])
       (boolIotaFalseDfB.rhs.instL [.succ .zero])
       (boolIotaFalseDfB.type.instL [.succ .zero]) ∧
     IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
       0 (fun _ => 1) [] (.const vNameMyId [.succ .zero])
       (vMyIdVal.instL [.succ .zero]) (vMyIdTy.instL [.succ .zero])) ∧
    -- Live `UnivWaveDCtxWfBind` compiled `isDefEqBinding` realization on `envBoolId`:
    (∀ {Frame : Type} {tc rt st pool envP invH fops Γext Γc}
      (_hInvWf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
        CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
          lps.length (fun _ => 1) Δ.toVCtx)
      (_hl : TcDefEqStructCastBLowerH Frame InBound8 budBoolId envBoolId
        (fun _ _ _ _ _ _ => False) lkenvBoolId (fun _ => 1) tc rt st pool envP invH fops Γext)
      (_hext : ExtSub Γext Γc)
      {H S Fr k Δ lps t s tE sE t' s' A m Q} (_hinv : invH H Fr Δ lps k m)
      (_hS : LiveFootprint H S) (_hSt : S t) (_hSs : S s)
      (_hdT : LiveExprIn H t tE) (_hdS : LiveExprIn H s sE)
      (_hlcT : lkExprLC tE) (_hlcS : lkExprLC sE)
      (_hnlpT : lkExprNoLetProj tE) (_hnlpS : lkExprNoLetProj sE)
      (_hsameKind : ((∃ nm d b bi, tE = .lam nm d b bi) ∧ (∃ nm d b bi, sE = .lam nm d b bi)) ∨
        ((∃ nm d b bi, tE = .forallE nm d b bi) ∧ (∃ nm d b bi, sE = .forallE nm d b bi)))
      (_htrT : TrExprS envBoolId lkenvBoolId lps Δ tE t')
      (_htrS : TrExprS envBoolId lkenvBoolId lps Δ sE s')
      (_hpair : TcDefEqPairCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        lps (fun _ => 1) Δ tE sE t' s' A)
      (_hDefEq : TcCalleeDefEqH Frame InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
        lkenvBoolId rt tc invH Γc k lps (fun _ => 1))
      (_hQ : ∀ ok eq err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
        (ok = true → eq = true →
          IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
            lps.length (fun _ => 1) Δ.toVCtx t' s' A) →
        Q (ok, eq, err, ()) m'),
      leanTcIsDefEqBindingSpec Γc (rt, tc, t, s, ()) m Q (fun _ _ _ _ => False)) := by
  obtain ⟨_, htrEnv, _, _, _, _, _, _, _, _, _, _⟩ := nv_all_meta_boolId_sort8
  obtain ⟨hWhnf, hBeta, hStruct, hDelta, hInfer⟩ := envBoolId_bounded8_core_pack htrEnv
    lkenvBoolId_noMultiFieldStruct_w lkenvBoolId_noEta_w lkenvBoolId_no_oneCtor_w
    (lkenvBoolId_recWf_gen indBudSyncedFor_bool_budBoolId)
  obtain ⟨hCB, _, hCT, _, _⟩ := envBoolId_const_facts_w
  have hBoolTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBool []) (.sort (.succ .zero)) :=
    .constDF hCB rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (Or.inl rfl)
  have hCtxWf : CtxWfCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.const vNameBool []] :=
    .cons .nil (by simp [InBound8, VLevel.eval]) hBoolTy
  have hBoolTy1 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.const vNameBool []] (.const vNameBool []) (.sort (.succ .zero)) := by
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.liftN envBoolId_closed (oneCtor := fun _ _ _ _ _ _ => False)
        (fun hc => False.elim hc) (CtxLift.zero (Δ := [.const vNameBool []]) rfl) hBoolTy
  have hTrueTy0 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF hCT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (Or.inr (Or.inr (Or.inl rfl)))
  have hTrueTy1 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.const vNameBool []] (.const vNameBoolTrue []) (.const vNameBool []) := by
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.liftN envBoolId_closed (oneCtor := fun _ _ _ _ _ _ => False)
        (fun hc => False.elim hc) (CtxLift.zero (Δ := [.const vNameBool []]) rfl) hTrueTy0
  have hB0 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.const vNameBool [], .const vNameBool []]
      (.bvar 0) (.const vNameBool []) := by
    have hlu : VLookup [.const vNameBool [], .const vNameBool []] 0
        ((VExpr.const vNameBool []).liftN 1 0) := .zero
    simpa [HasTypeCastB, VExpr.liftN] using
      IsDefEqCastB.bvar (InBound := InBound8) (bud := budBoolId) (env := envBoolId)
        (oneCtor := fun _ _ _ _ _ _ => False) (U := 0) (v := fun _ => 1) hlu
  have hLamId : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.const vNameBool []]
      (.lam (.const vNameBool []) (.bvar 0))
      (.forallE (.const vNameBool []) (.const vNameBool [])) :=
    .lamDF (by simp [InBound8, VLevel.eval]) hBoolTy1 hB0
  have hAppTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.const vNameBool []]
      (.app (.lam (.const vNameBool []) (.bvar 0)) (.const vNameBoolTrue []))
      (.const vNameBool []) := by
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hLamId hTrueTy1
  have hBetaEx : IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [.const vNameBool []]
      (.app (.lam (.const vNameBool []) (.bvar 0)) (.const vNameBoolTrue []))
      (.const vNameBoolTrue []) (.const vNameBool []) := by
    simpa [VExpr.inst, VExpr.liftN, VLCtx.toVCtx, VLCtx.pushLam, VLCtx.empty, vLCtxToVCtx] using
      hBeta (lps := []) (Δ := VLCtx.empty.pushLam none (.const vNameBool [])) hCtxWf hAppTy
  have hTrT1 : TrExprS envBoolId lkenvBoolId []
      (VLCtx.empty.pushLam none (.const vNameBool []))
      (.const lkNmBoolTrue []) (.const vNameBoolTrue []) := by
    rw [← lkNmBoolTrue_toVName_w]; exact .const rfl
  have hStrEx := hStruct.strengthen_lc (lps := []) (Δ := .empty) (e := .const lkNmBoolTrue [])
    hCtxWf trivial (by simp [lkExprLC, LkExpr.structLooseBVarRange]) hTrT1 hTrueTy1
  have hMemIotaF : boolIotaFalseDfB ∈ vBoolDecl.iotaDefEqs := by
    rw [show vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl]
    exact List.mem_cons_self ..
  have hIotaEx : IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (boolIotaFalseDfB.lhs.instL [.succ .zero])
      (boolIotaFalseDfB.rhs.instL [.succ .zero])
      (boolIotaFalseDfB.type.instL [.succ .zero]) :=
    .extra ((envBoolId_defeqs_iff_w _).mpr (Or.inl rfl)) rfl
      (fun l hl => by simp at hl; subst hl; trivial)
      (Or.inl ⟨hMemIotaF, by simp [VLevel.eval]⟩)
  have hMyIdEx : IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameMyId [.succ .zero])
      (vMyIdVal.instL [.succ .zero]) (vMyIdTy.instL [.succ .zero]) := by
    have h1 := IsDefEqCastB.extra (InBound := InBound8) (bud := budBoolId) (env := envBoolId)
      (oneCtor := fun _ _ _ _ _ _ => False) (U := 0) (v := fun _ => 1) (Γ := [])
      ((envBoolId_defeqs_iff_w vMyIdDf).mpr (Or.inr (Or.inr rfl))) (ls := [.succ .zero]) rfl
      (fun l hl => by simp at hl; subst hl; trivial) (Or.inr ⟨rfl, by simp [VLevel.eval]⟩)
    simpa [vMyIdDf, VExpr.instL, VLevel.params, VLevel.inst] using h1
  exact ⟨hWhnf, hBeta, hStruct, hDelta, hInfer,
    ⟨hCtxWf, hBetaEx, hStrEx, hIotaEx, hMyIdEx⟩,
    fun hInvWf hl hext => isDefEqBinding_castB_coreWf_noLet_realizes hStruct hInvWf hl hext⟩

/-! ## 5. Zero-Hypothesis Concrete Witness 2 with Real `Bool.rec` Iota Rules (`lkenvBoolIdRules`) -/

/-- **Concrete `0`-Hypothesis (`isForall = false`, `<= std3`) Wave-E6 Witness 2 on `envBoolId`
with REAL Non-Empty `Bool.rec` Iota Rules (`lkenvBoolIdRules`):**
jointly inhabits ALL 5 `CtxWfCastB`-guarded meta contracts on `lkenvBoolIdRules` AND non-vacuously
fires `WhnfRecCicRulesCastBWf.induct_iota_sound` on BOTH constructors (`Bool.false` AND
`Bool.true`)! -/
theorem wit_waveDCtxWf_boolId_withRules_bounded8_zero_hyp :
    WhnfRecCicRulesCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    TcDefEqStructCastBMetaCoreWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) ∧
    TcDeltaCastMeta InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules ∧
    TcInferCastBMetaWf InBound8 budBoolId envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) ∧
    -- Live non-vacuous `induct_iota_sound` firing on BOTH `Bool.false` and `Bool.true`!
    (let m : VExpr := .lam (.const vNameBool []) (.const vNameBool [])
     (∃ rhsF',
       TrExprS envBoolId lkenvBoolIdRules [] .empty
         (lkBoolRuleFalse.rhs.instantiateLParamsPure [lkNmU] [.succ .zero]) rhsF' ∧
       IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
         0 (fun _ => 1) []
         (VExpr.apps (.const vNameBool.mkRec [.succ .zero])
           [m, .const vNameBoolTrue [], .const vNameBoolFalse [], .const vNameBoolFalse []])
         (VExpr.apps rhsF' [m, .const vNameBoolTrue [], .const vNameBoolFalse []])
         (.app m (.const vNameBoolFalse []))) ∧
     (∃ rhsT',
       TrExprS envBoolId lkenvBoolIdRules [] .empty
         (lkBoolRuleTrue.rhs.instantiateLParamsPure [lkNmU] [.succ .zero]) rhsT' ∧
       IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
         0 (fun _ => 1) []
         (VExpr.apps (.const vNameBool.mkRec [.succ .zero])
           [m, .const vNameBoolTrue [], .const vNameBoolFalse [], .const vNameBoolTrue []])
         (VExpr.apps rhsT' [m, .const vNameBoolTrue [], .const vNameBoolFalse []])
         (.app m (.const vNameBoolTrue [])))) := by
  obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, _⟩ := nv_all_meta_boolId_sort8
  have htrR := trEnvCastB_lkenvBoolIdRules hwf
  obtain ⟨hWhnf, hBeta, hStruct, hDelta, hInfer⟩ := envBoolId_bounded8_core_pack htrR
    lkenvBoolIdRules_noMultiFieldStruct_w lkenvBoolIdRules_noEta_w lkenvBoolIdRules_no_oneCtor_w
    (lkenvBoolIdRules_recWf_gen indBudSyncedFor_bool_budBoolId)
  obtain ⟨_, hCF, hCT, _, _⟩ := envBoolId_const_facts_w
  have hFalseTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolFalse []) (.const vNameBool []) :=
    .constDF hCF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (Or.inr (Or.inl rfl))
  have hTrueTy : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameBoolTrue []) (.const vNameBool []) :=
    .constDF hCT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (Or.inr (Or.inr (Or.inl rfl)))
  let m : VExpr := .lam (.const vNameBool []) (.const vNameBool [])
  obtain ⟨_, hFindBool, _, _, hFindRec⟩ := lkenvBoolIdRules_find_entries_w
  have hFindInd : lkenvBoolIdRules.find?
      (UnivTcWhnfDeepWpBase.lkRecMajorInductName lkBoolRecInfoRules) =
      some (lkBoolEntries[0]'(by decide)).2 := by
    rw [lkRecMajorInductName_boolRec_w]; exact hFindBool
  have hIotaF := hWhnf.induct_iota_sound (lps := []) (Δ := .empty)
    (recNm := lkNmBoolRec) (rv := lkBoolRecInfoRules) (rule := lkBoolRuleFalse)
    (recUs := [.succ .zero]) (recUs' := [.succ .zero])
    (recArgVs := [m, .const vNameBoolTrue [], .const vNameBoolFalse [], .const vNameBoolFalse []])
    (majUs' := []) (majArgVs := [])
    .nil hFindRec hFindInd List.mem_cons_self rfl rfl (by decide) (by decide)
    (by rw [lkNmBoolRec_toVName_w]; exact boolRec_app_typed_w (.const vNameBoolFalse []) hFalseTy)
    (by dsimp [lkBoolRuleFalse]; rw [lkNmBoolFalse_toVName_w]; exact hFalseTy)
  have hIotaT := hWhnf.induct_iota_sound (lps := []) (Δ := .empty)
    (recNm := lkNmBoolRec) (rv := lkBoolRecInfoRules) (rule := lkBoolRuleTrue)
    (recUs := [.succ .zero]) (recUs' := [.succ .zero])
    (recArgVs := [m, .const vNameBoolTrue [], .const vNameBoolFalse [], .const vNameBoolTrue []])
    (majUs' := []) (majArgVs := [])
    .nil hFindRec hFindInd (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl
    (by decide) (by decide)
    (by rw [lkNmBoolRec_toVName_w]; exact boolRec_app_typed_w (.const vNameBoolTrue []) hTrueTy)
    (by dsimp [lkBoolRuleTrue]; rw [lkNmBoolTrue_toVName_w]; exact hTrueTy)
  rw [lkNmBoolRec_toVName_w] at hIotaF hIotaT
  exact ⟨hWhnf, hBeta, hStruct, hDelta, hInfer, hIotaF, hIotaT⟩

/-! ## 6. Regime B Unbounded Witness (`FullWf` + 15/15 Verbatim `Bind` Lift, No `Sort 8` Cap!) -/

/-- **Regime B Unbounded Wave-E6 Witness (`envBoolId`, `lkenvBoolIdRules`, `VBudget.top`):**
over ANY unbounded Grothendieck hierarchy `H : SemHierarchy (fun _ => True)` (NO `Sort 8` ceiling!),
jointly inhabits ALL upgraded Wave-D `CtxWfCastB`-guarded meta contracts including **FULL
`TcDefEqStructCastBMetaFullWf`** (with unrestricted `.letE` strengthening under uninhabited binders)
AND directly discharges `UnivWaveDCtxWfBind`'s `15/15` verbatim
`sfAssembly_tcLowerDefEqInvH_noEta_wf_of_compiled`! -/
theorem wit_waveDCtxWf_boolId_regimeB_unbounded (H : SemHierarchy (fun _ => True)) :
    WhnfRecCicRulesCastBWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) ∧
    BetaOneSoundCastBWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    TcDefEqStructCastBMetaFullWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) ∧
    TcDeltaCastMeta (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules ∧
    TcInferCastBMetaWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) ∧
    -- Direct `15/15` verbatim `UnivWaveDCtxWfBind` `SfAssemblyInvH` lift on `envBoolId`:
    (∀ {okV : List LkName → Prop}
      (cfg : SfUnifiedTcCfg (fun _ => True) VBudget.top envBoolId
        (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) okV)
      (Ψ : CodeSpecEnv) (Γalg : Env),
      TcLowerCicInvH SfAssemblyFrame (fun _ => True) VBudget.top envBoolId
        (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) okV
        cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
        (sfAssemblyExtEnv Ψ Γalg) →
      SfAssemblyStructAlgExt cfg Ψ Γalg →
      SfAssemblyDeltaAlgExt cfg Ψ Γalg →
      TcLowerDefEqInvH SfAssemblyFrame (fun _ => True) VBudget.top envBoolId
        (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) okV
        cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
        (sfAssemblyExtEnv Ψ Γalg)) := by
  have hIB : InBoundWf (fun _ => True) := ⟨trivial, trivial, fun _ _ => trivial⟩
  obtain ⟨hwfTop, Md, hMd⟩ := envBoolId_wfTop_and_dEnvModel H
  have htrR := trEnvCastB_lkenvBoolIdRules hwfTop
  have hMU : ∀ U, GEnvModel H VBudget.top envBoolId U (fun _ => 1)
      (gBoolIdM H VBudget.top U (fun _ => 1)) := fun U =>
    gEnvModel_boolId H (fun _ _ => Nat.le_refl 1) trivial trivial trivial trivial
      (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => trivial) (fun _ _ => trivial)
  have hM : ∀ U, ∃ M, GEnvModel H VBudget.top envBoolId U (fun _ => 1) M := fun U => ⟨_, hMU U⟩
  have hSyn := defEqsSynInvB_boolId H (bud := VBudget.top) trivial trivial trivial trivial
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
  have hLam := defEqsLamInvCastB_boolId H (bud := VBudget.top) (oc := fun _ _ _ _ _ _ => False)
    trivial trivial trivial trivial (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)
  have hPi : DefEqsPiInvCastB (fun _ => True) VBudget.top envBoolId (fun _ _ _ _ _ _ => False) :=
    fun df _ hdf _ _ =>
      ⟨fun A B h => False.elim ((hSyn.no_forallE df hdf).1 A B h),
       fun A B h => False.elim ((hSyn.no_forallE df hdf).2 A B h)⟩
  have hApp : DefEqsAppInvCastB (fun _ => True) VBudget.top envBoolId (fun _ _ _ _ _ _ => False) :=
    fun df _ hdf _ _ =>
      ⟨fun f a h => False.elim ((hSyn.no_app df hdf).1 f a h),
       fun f a h => False.elim ((hSyn.no_app df hdf).2 f a h)⟩
  have hSort : DefEqsSortInvCastB (fun _ => True) VBudget.top envBoolId :=
    fun df _ hdf _ _ =>
      ⟨fun l h => False.elim ((hSyn.no_sort df hdf).1 l h),
       fun l h => False.elim ((hSyn.no_sort df hdf).2 l h)⟩
  have hConst : DefEqsConstInvB VBudget.top envBoolId := envBoolId_defEqsConstInv_top
  have hDelta : TcDeltaCastMeta (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules :=
    tcDeltaCastMeta_of_noMultiFieldStruct_exact hIB hwfTop hPi hApp hConst hSort
      lkenvBoolIdRules_noMultiFieldStruct_w
  have hCore : TcDefEqStructCastBMetaCore (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) :=
    tcDefEqStructCastBMetaCore_of_noEta_exact hIB hwfTop hPi hApp hConst hSort hLam
      lkenvBoolIdRules_noMultiFieldStruct_w lkenvBoolIdRules_noEta_w
  have h13Wf : CastBTypeTo13Wf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) (fun _ => 1) :=
    castBTypeTo13Wf_of_gEnvModel H envBoolId_closed (fun _ => Nat.le_refl 1) hM hSyn
  have hUninhWf : StrengthenLcUninhWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) :=
    strengthenLcUninhWf_regimeB_of_gEnvModel H envBoolId_closed (fun _ => Nat.le_refl 1)
      hM hSyn hLam lkenvBoolIdRules_noMultiFieldStruct_w
  have hFull : TcDefEqStructCastBMetaFullWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) :=
    tcDefEqStructCastBMetaFullWf_of_dEnvModel H hCore hMd lkenvBoolIdRules_noMultiFieldStruct_w
      h13Wf hUninhWf
  have hRecWf : LkEnvRecWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules :=
    lkenvBoolIdRules_recWf_gen (indBudSyncedFor_top envBoolId_declWf_w)
  have hWhnfBeta := whnfRecCicRulesCastBWf_and_betaOneWf_of_gEnvModel H hIB htrR hDelta.castMeta
    hApp hConst (budQuotSynced_top envBoolId) (budEtaSynced_top envBoolId)
    envBoolId_natOps_sound_w hRecWf
    (projArityOk_of_noMultiFieldStruct_w lkenvBoolIdRules_noMultiFieldStruct_w)
    (fun {_ decl df} _ _ hall hk =>
      False.elim (envBoolId_no_k_eta_w.1 (hall df (by simp [VInductDecl.allDefEqs, hk])) hk))
    (fun {decl df} hall heta =>
      envBoolId_no_k_eta_w.2 (hall df (by simp [VInductDecl.allDefEqs, heta])) heta)
    (fun _ => Nat.le_refl 1) hM hSyn hLam
    (fun {U _ _ _ _ _ _ _} hwf hInd hPiT hI =>
      pi_ind_disj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hPiT hI)
    (fun {U _ _ _ _ _} hwf hInd hI =>
      sort_ind_disj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hInd hI)
    (fun _ hQ _ _ _ _ _ _ => quot_inj_boolId (_x := .sort .zero) hQ)
    (fun {U _ _ _ _ _ _ _ _ _ _ _} hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
      ind_inj_boolId H (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf hc hP1 hI1 hP2 hI2 hx1 hx2)
    lkenvBoolIdRules_no_oneCtor_w
  have hInfer : TcInferCastBMetaWf (fun _ => True) VBudget.top envBoolId
      (fun _ _ _ _ _ _ => False) lkenvBoolIdRules (fun _ => 1) :=
    tcInferCastBMetaWf_of_gEnvModel H hDelta.castMeta hConst hLam
      lkenvBoolIdRules_noMultiFieldStruct_w (fun _ => Nat.le_refl 1) hM hSyn
  exact ⟨hWhnfBeta.1, hWhnfBeta.2, hFull, hDelta, hInfer,
    fun cfg Ψ Γalg hcic haS haD =>
      sfAssembly_tcLowerDefEqInvH_noEta_wf_of_compiled cfg Ψ Γalg hFull hDelta hcic haS haD
        lkenvBoolIdRules_noEta_w⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nms := [
    ``wit_waveDCtxWf_boolId_bounded8_zero_hyp,
    ``wit_waveDCtxWf_boolId_withRules_bounded8_zero_hyp
  ]
  for nm in nms do
    let some ci := env.find? nm
      | throwError "missing witness declaration {nm}"
    if ci.type.isForall then
      throwError "witness {nm} MUST have 0 hypotheses (`isForall = false`), got: {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 lkBoolRuleFalse
#assert_std3 lkBoolRuleTrue
#assert_std3 lkenvBoolIdRules
#assert_std3 wit_waveDCtxWf_boolId_bounded8_zero_hyp
#assert_std3 wit_waveDCtxWf_boolId_withRules_bounded8_zero_hyp
#assert_std3 wit_waveDCtxWf_boolId_regimeB_unbounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWitness
