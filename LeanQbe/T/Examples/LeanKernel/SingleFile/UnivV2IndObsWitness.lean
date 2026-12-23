/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `SimpleInductV2` Full 6-Stage Observation Extraction `0`-Hypothesis Witness
(`SingleFile/UnivV2IndObsWitness`)

Compile-time `#eval`-verified **`0`-hypothesis (`isForall = false`, both raw and `Meta.whnf`)**
non-vacuity witness `nv_univV2IndObsFull_zero_hyp` exercising the ENTIRE compiled `SimpleInductV2`
6-stage observation extraction stack (`UnivV2IndObs{Base,Header,Stage1*,Stage12,Stage3*,Stage4,
Stage56,Top}`):

1. **Real 778-Fn Compiled `sfV2IndCanonPreEnv` + Non-Null `ctxRaw` `lk_sf_v2_ad_add_inductive`**
   (inherited from `nv_univV2IndObsStage12_zero_hyp` at `M = 0, fl = 128`, `maxB = 3354`).
2. **Stage 3 (`v2Obs_assemble_stage3_ok`, `v2Stage3CheckOkCastB`, `V2IndObsSt3Sem`)**:
   constructively proves `v2Stage3CheckOkCastB` and `V2IndObsSt3Sem` on concrete `witMyEmptyLkIt`
   (`MyEmpty : Prop`, 0 params, 0 indices, 0 ctors) via `v2Obs_assemble_stage3_ok` with `0` open
   hypotheses.
3. **Stages 4–6 (`v2Stage6DeclOk`, `V2IndObsSt5`, `v2Obs_stage6_check_rec`)**:
   constructs concrete `lkenvF` with `.inductInfo` + `.recInfo` for `False : Prop`, proves ALL 6
   conjuncts of `v2Stage6DeclOk`, proves `V2IndObsSt5`, and fires `v2Obs_stage6_check_rec` on real
   compiled `sfV2IndCanonPreEnv`!
4. **End-to-End `v2Ind_extract_sound_all_regimes` + `Sort 0..8` Consistency**:
   feeds the concrete `False : Prop` Stage-1/2/3/6 witnesses into `v2Ind_extract_sound_all_regimes`
   and `v2IndExtractOutcome_consistent_sort8`, extracting `v2IndExtractOutcome` AND unconditional
   `Sort 0..8` consistency (`¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) ... False`), alongside the
   full 6-stage `v2Obs_ad_add_inductive_extract_full` handoff!

Architecture-free (`0` ISA imports `#eval` guard), `set_option autoImplicit false`,
`set_option framecalc.check true`, `<= std3`, `100%` `#assert_std3`, `0` new `structure`/
`inductive`/`class`/`abbrev .*Hyp`.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsWitness: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWitness

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open SingleFile.Kernel SingleFile.SimpleInductV2 FullWpCanon FullWpL3Plain
open UnivDeclStepTotalSafeWitnessBase UnivAddDeclIndWpBase UnivTcFullCicCastEnv
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop UnivV2SimpleIndSoundWitness
open UnivV2SimpleIndExtractTop UnivV2SimpleIndExtractWitness
open UnivV2SimpleIndSafeWitness
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage12 UnivV2IndObsStage12Witness
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3Main
open UnivV2IndObsStage4 UnivV2IndObsStage5Base UnivV2IndObsStage56 UnivV2IndObsTop

private theorem witFull_vName1_ne_1 {a b : String} (hne : a ≠ b) :
    VName.mkStr1 a ≠ VName.mkStr1 b := by
  intro h; unfold VName.mkStr1 at h; injection h with _ hs
  exact hne (String.toUTF8_toList_inj hs)

private theorem witFull_vName1_ne_2 (a b c : String) : VName.mkStr1 a ≠ VName.mkStr2 b c := by
  intro h; unfold VName.mkStr1 VName.mkStr2 at h; injection h with h1 _; cases h1

private theorem witFull_vName2_ne_2 {a b c d : String} (hne : a ≠ c) :
    VName.mkStr2 a b ≠ VName.mkStr2 c d := by
  intro h; unfold VName.mkStr2 at h; injection h with h1 _
  exact witFull_vName1_ne_1 hne h1

private def witMyEmptyLkIt : LkInductiveType :=
  { name := lkStrName1 "MyEmpty", type := .sort .zero, ctors := []
  , hasLargeElim := true, isK := false }

private theorem witFull_myEmpty_stage3 :
    v2Stage3CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] witMyEmptyLkIt [] [] .zero []
      (fun _ => True) false false false false true ∧
    V2IndObsSt3Sem Spec.VEnv.empty ({} : LkEnv) [] witMyEmptyLkIt [] [] .zero [] false true := by
  let vIt : VInductType := ⟨lkNameToVName witMyEmptyLkIt.name, [], []⟩
  let vd : VInductDecl :=
    { uvars := 0, params := [], types := [vIt], level := .zero, largeElim := true, isK := false }
  have hFresh : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  have hNotDecl : ∀ s : String, s ≠ "MyEmpty" → VName.mkStr1 s ∉ vd.allDeclaredNames := by
    intro s hs hm
    simp [VInductDecl.allDeclaredNames, vd, vIt, witMyEmptyLkIt, lkStrName1, lkNameToVName] at hm
    exact hm.elim (witFull_vName1_ne_1 hs) (witFull_vName1_ne_2 _ _ _)
  have hHookE : V2IndObsHookGuard Spec.VEnv.empty ({} : LkEnv) [] 0 witMyEmptyLkIt := by
    refine ⟨witFull_vName1_ne_1 (by decide), witFull_vName1_ne_2 _ _ _,
      (fun _ hc => nomatch hc), Or.inl ?_, fun h => by cases h⟩
    intro nm hnm hdecl
    simp [lkInductDeclaredNames, witMyEmptyLkIt, lkStrName1, lkNameToVName] at hdecl
    simp [lkStdHookNames, vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk,
      stdFalseName] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdecl.elim (witFull_vName1_ne_1 (by decide)) (witFull_vName1_ne_2 _ _ _)
    · exact hdecl.elim (witFull_vName1_ne_1 (by decide)) (witFull_vName1_ne_2 _ _ _)
    · exact hdecl.elim (witFull_vName1_ne_1 (by decide)) (witFull_vName1_ne_2 _ _ _)
    · exact hdecl.elim (witFull_vName1_ne_1 (by decide)) (witFull_vName1_ne_2 _ _ _)
    · exact hdecl.elim (fun h => (witFull_vName1_ne_2 "MyEmpty" "Quot" "mk") h.symm)
        (witFull_vName2_ne_2 (by decide))
    · exact hdecl.elim (witFull_vName1_ne_1 (by decide)) (witFull_vName1_ne_2 _ _ _)
  have hCanonE : V2IndObsCanonHooksOk Spec.VEnv.empty vd :=
    ⟨fun hm => False.elim (hNotDecl "Eq" (by decide) hm),
     fun hm => False.elim (hNotDecl "Iff" (by decide) hm),
     fun hm => False.elim (hNotDecl "Nonempty" (by decide) hm),
     fun hm => False.elim (hNotDecl "False" (by decide) hm)⟩
  have hIndTr : TrExprS Spec.VEnv.empty ({} : LkEnv) [] .empty witMyEmptyLkIt.type
      (VExpr.foralls ([] ++ []) (.sort .zero)) := .sort rfl
  exact v2Obs_assemble_stage3_ok (InBound := fun k => k ≤ 8) (budSub := VBudget.empty)
    (oc := fun _ _ _ _ _ _ => False) (okInd := fun _ => True) (isRecB := false)
    (isImpredB := false) (isKB := false) (hasProjsB := false) (hasLEB := true)
    hFresh List.nodup_nil rfl rfl List.nodup_nil (fun _ hc => nomatch hc) hHookE hIndTr rfl
    (fun _ h1 => nomatch h1) hCanonE

private theorem witFull_false_stage6_and_extract :
    let vIt : VInductType := ⟨lkNameToVName witFalseLkIt.name, [], []⟩
    let vd : VInductDecl :=
      { uvars := 0, params := [], types := [vIt], level := .zero, largeElim := true, isK := false }
    let ivF : LkInductiveVal :=
      { toConstantVal := ⟨witFalseLkIt.name, [], .sort .zero⟩
      , numParams := 0, numIndices := 0, all := [witFalseLkIt.name], ctors := []
      , numNested := 0, isRec := false, isUnsafe := false }
    let rvF : LkRecursorVal :=
      { toConstantVal := ⟨vNameToLkName vIt.name.mkRec, [lkStrName1 "u"],
          .forallE (lkStrName1 "motive") (.forallE .anonymous (.const witFalseLkIt.name [])
            (.sort (.param (lkStrName1 "u"))) .default)
            (.forallE (lkStrName1 "t") (.const witFalseLkIt.name [])
              (.app (.bvar 1) (.bvar 0)) .default) .default⟩
      , all := [witFalseLkIt.name], numParams := 0, numIndices := 0, numMotives := 1
      , numMinors := 0, rules := [], k := false, isUnsafe := false }
    let lkenvF : LkEnv := (({} : LkEnv).setConst (.inductInfo ivF)).setConst (.recInfo rvF)
    v2Stage6DeclOk Spec.VEnv.empty ({} : LkEnv) lkenvF [] witFalseLkIt [] [] .zero [] true false ∧
    V2IndObsSt5 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 0#64 [] witFalseLkIt [] [] .zero []
      (fun _ => True) false false false false false true false ∅ ∧
    v2IndExtractOutcome.{0} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) vd (fun _ => True) lkenvF ∧
    (∃ (vdEff : VInductDecl) (ocEff : VName → Nat → Nat → Nat → Nat → Nat → Prop),
      Spec.VEnv.empty.LE (vdEff.addInduct Spec.VEnv.empty) ∧
      ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8)
        (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vdEff (fun _ => True))
        (vdEff.addInduct Spec.VEnv.empty) ocEff 0 (fun _ => 0) [] t (.const stdFalseName [])) := by
  let vIt : VInductType := ⟨lkNameToVName witFalseLkIt.name, [], []⟩
  let vd : VInductDecl :=
    { uvars := 0, params := [], types := [vIt], level := .zero, largeElim := true, isK := false }
  let ivF : LkInductiveVal :=
    { toConstantVal := ⟨witFalseLkIt.name, [], .sort .zero⟩
    , numParams := 0, numIndices := 0, all := [witFalseLkIt.name], ctors := []
    , numNested := 0, isRec := false, isUnsafe := false }
  let rvF : LkRecursorVal :=
    { toConstantVal := ⟨vNameToLkName vIt.name.mkRec, [lkStrName1 "u"],
        .forallE (lkStrName1 "motive") (.forallE .anonymous (.const witFalseLkIt.name [])
          (.sort (.param (lkStrName1 "u"))) .default)
          (.forallE (lkStrName1 "t") (.const witFalseLkIt.name [])
            (.app (.bvar 1) (.bvar 0)) .default) .default⟩
    , all := [witFalseLkIt.name], numParams := 0, numIndices := 0, numMotives := 1
    , numMinors := 0, rules := [], k := false, isUnsafe := false }
  let lkenvF : LkEnv := (({} : LkEnv).setConst (.inductInfo ivF)).setConst (.recInfo rvF)
  have hFalseEq : vd = canonFalseDecl := rfl
  have hFresh : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  have hNotEq : ∀ s : String, s ≠ "False" → VName.mkStr1 s ∉ vd.allDeclaredNames := by
    intro s hs hm; rw [hFalseEq] at hm
    simp [VInductDecl.allDeclaredNames, canonFalseDecl] at hm
    exact hm.elim (witFull_vName1_ne_1 hs) (witFull_vName1_ne_2 _ _ _)
  have hS3Ok : v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv)
      [] witFalseLkIt [] [] .zero [] (fun _ => True) false false false false true :=
    ⟨rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun h => by cases h), fun _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
      (fun hm => False.elim (hNotEq "Eq" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Iff" (by decide) hm)),
      (fun hm => False.elim (hNotEq "Nonempty" (by decide) hm)), fun _ => Or.inr rfl⟩
  have hRecNeInd : (LkConstInfo.inductInfo ivF).name ≠ (LkConstInfo.recInfo rvF).name := by
    intro h
    have h1 := congrArg lkNameToVName h
    simp only [LkConstInfo.name, LkConstInfo.toConstantVal, ivF, rvF,
      lkNameToVName_vNameToLkName] at h1
    exact witFull_vName1_ne_2 "False" "False" "rec" h1
  have hS6 : v2Stage6DeclOk Spec.VEnv.empty ({} : LkEnv) lkenvF [] witFalseLkIt [] [] .zero []
      true false := by
    refine ⟨rfl, (fun _ _ h => nomatch h), ?_, ?_, (fun _ _ _ h => nomatch h), ?_⟩
    · intro nm ci hf
      by_cases hR : nm = (LkConstInfo.recInfo rvF).name
      · rw [hR, v2Obs_lkenv_setConst_self_s4] at hf; injection hf with hci; subst hci
        exact Or.inr ⟨0, witFalseLkIt, rfl, Or.inr (Or.inr ⟨hR, rvF, rfl⟩)⟩
      · rw [v2Obs_lkenv_setConst_ne_s4 hR] at hf
        by_cases hI : nm = (LkConstInfo.inductInfo ivF).name
        · rw [hI, v2Obs_lkenv_setConst_self_s4] at hf; injection hf with hci; subst hci
          exact Or.inr ⟨0, witFalseLkIt, rfl, Or.inl ⟨hI, ivF, rfl⟩⟩
        · rw [v2Obs_lkenv_setConst_ne_s4 hI] at hf; exact Or.inl hf
    · refine ⟨ivF, ?_, List.nodup_nil, rfl, .sort rfl⟩
      change lkenvF.find? (LkConstInfo.inductInfo ivF).name = some (.inductInfo ivF)
      dsimp only [lkenvF]
      rw [v2Obs_lkenv_setConst_ne_s4 hRecNeInd]
      exact v2Obs_lkenv_setConst_self_s4
    · refine ⟨rvF, ?_, (fun h => nomatch h),
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, rfl, ?_⟩
      · exact v2Obs_lkenv_setConst_self_s4
      · change TrExprS (vd.addIndTypes Spec.VEnv.empty) lkenvF [lkStrName1 "u"] .empty
          (.forallE (lkStrName1 "motive") (.forallE .anonymous (.const witFalseLkIt.name [])
            (.sort (.param (lkStrName1 "u"))) .default)
            (.forallE (lkStrName1 "t") (.const witFalseLkIt.name [])
              (.app (.bvar 1) (.bvar 0)) .default) .default)
          (.forallE (.forallE (.const vIt.name []) (.sort (.param 0)))
            (.forallE (.const vIt.name []) (.app (.bvar 1) (.bvar 0))))
        have hFConst : TrExprS (vd.addIndTypes Spec.VEnv.empty) lkenvF [lkStrName1 "u"] .empty
            (.const witFalseLkIt.name []) (.const vIt.name []) := .const rfl
        have hFConst1 : TrExprS (vd.addIndTypes Spec.VEnv.empty) lkenvF [lkStrName1 "u"]
            (VLCtx.empty.pushLam none (.forallE (.const vIt.name []) (.sort (.param 0))))
            (.const witFalseLkIt.name []) (.const vIt.name []) := .const rfl
        exact .forallE (.forallE hFConst (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx])))
          (.forallE hFConst1 (.app (.bvar rfl) (.bvar rfl)))
  have hS1 : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv)
      [] witFalseLkIt [] [] .zero (fun _ => True) :=
    ⟨⟨[], rfl, trivial⟩, trivial, rfl, rfl,
      ⟨witFull_vName1_ne_1 (by decide), witFull_vName1_ne_2 _ _ _⟩,
      fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩
  have hS2 : v2Stage2CheckOk witFalseLkIt [] .zero false false false false false true false :=
    ⟨(fun h => by cases h), fun _ => rfl, (fun h => by cases h), (fun h => by cases h),
      fun _ => ⟨rfl, fun _ => ⟨by decide, fun h => by cases h⟩⟩, fun h => by cases h⟩
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) :=
    trEnvCastB_empty rfl (fun _ _ h => h)
  have hOut := (v2Ind_extract_sound_all_regimes.{0} [] witFalseLkIt [] [] .zero []
    false false false false false true false (fun _ => True) hTr0 hFresh List.nodup_nil
    hS1 hS2 hS3Ok hS6).2
  have hCons := v2IndExtractOutcome_consistent_sort8.{0} hTr0 hOut (Or.inr ⟨vIt, rfl, rfl⟩)
  exact ⟨hS6, ⟨lkenvF, hS6⟩, hOut, hCons⟩

public section

/-- **Master Full 6-Stage `0`-Hypothesis Witness (`nv_univV2IndObsFull_zero_hyp`,
`isForall = false` raw & `Meta.whnf`, `<= std3`)**:
non-vacuously exercises the ENTIRE compiled `SimpleInductV2` 6-stage observation extraction
stack (`Base`, `Header`, `Stage1*`, `Stage12`, `Stage3*`, `Stage4`, `Stage56`, `Top`) with ZERO
open hypotheses:
1. Real 778-fn compiled `sfV2IndCanonPreEnv` (`v2ObsEnvPostMono`, `v2ObsEnvAll`, `v2ObsEnvConj`)
   + live non-null `ctxRaw` `lk_sf_v2_ad_add_inductive` in `sfV2IndCanonΓ`!
2. Concrete Stage-3 (`v2Obs_assemble_stage3_ok`, `v2Stage3CheckOkCastB`, `V2IndObsSt3Sem`) AND
   Stages 4–6 (`v2Stage6DeclOk`, `V2IndObsSt5`, `v2Obs_mkRec_name_eq`)!
3. Real compiled `v2Obs_stage6_check_rec` firing on `sfV2IndCanonPreEnv`!
4. Full `v2Ind_extract_sound_all_regimes` outcome (`v2IndExtractOutcome`) AND unconditional
   `Sort 0..8` consistency (`¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) ... False`) on `False : Prop`!
5. Direct instantiation check of `v2Obs_ad_add_inductive_extract_full` on `sfV2IndCanonΓ`! -/
theorem nv_univV2IndObsFull_zero_hyp :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let Γcan := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let vIt : VInductType := ⟨lkNameToVName witFalseLkIt.name, [], []⟩
    let vd : VInductDecl :=
      { uvars := 0, params := [], types := [vIt], level := .zero, largeElim := true, isK := false }
    -- 1. Real 778-fn compiled `sfV2IndCanonPreEnv` + live non-null `lk_sf_v2_ad_add_inductive`:
    v2ObsEnvPostMono Γpre ∧ v2ObsEnvAll Γpre ∧ v2ObsEnvConj Γpre ∧
    (∃ (ctxRaw decl outErr : BitVec 64) (m0 : Mem 64),
      V2IndObsEntryInv Spec.VEnv.empty ({} : LkEnv) ctxRaw witRt 0#64 witEnvRaw decl outErr
        (.mutualDefnDecl []) m0 ∧
      Γcan "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
        (ctxRaw, witRt, 0#64, witEnvRaw, decl, outErr, ()) m0
        (fun r m' => r.1 = 13#32 ∧ ∃ F', (cell (t := i32) outErr 13#32 ⋆ F') m')
        (fun _ _ _ _ => False)) ∧
    -- 2. Stage-3 `v2Obs_assemble_stage3_ok` + Stage-6 + `v2IndExtractOutcome` + `Sort 0..8`:
    ((∃ lkIt0 : LkInductiveType,
        v2Stage3CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] lkIt0 [] [] .zero []
          (fun _ => True) false false false false true ∧
        V2IndObsSt3Sem Spec.VEnv.empty ({} : LkEnv) [] lkIt0 [] [] .zero [] false true) ∧
     V2IndObsSt5 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 0#64 [] witFalseLkIt [] [] .zero []
       (fun _ => True) false false false false false true false ∅ ∧
     (∃ lkenvF : LkEnv,
       v2Stage6DeclOk Spec.VEnv.empty ({} : LkEnv) lkenvF [] witFalseLkIt [] [] .zero []
         true false ∧
       v2IndExtractOutcome.{0} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
         (fun _ _ _ _ _ _ => False) vd (fun _ => True) lkenvF) ∧
     (∃ (vdEff : VInductDecl) (ocEff : VName → Nat → Nat → Nat → Nat → Nat → Prop),
       Spec.VEnv.empty.LE (vdEff.addInduct Spec.VEnv.empty) ∧
       ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8)
         (addInductBudget (InBound := fun k => k ≤ 8) VBudget.empty vdEff (fun _ => True))
         (vdEff.addInduct Spec.VEnv.empty) ocEff 0 (fun _ => 0) [] t (.const stdFalseName []))) ∧
    -- 3. `v2Obs_mkRec_name_eq` + Stage-6 `v2Obs_stage6_check_rec` on real `sfV2IndCanonPreEnv`:
    (vNameToLkName (lkNameToVName witFalseLkIt.name).mkRec =
       LkName.str witFalseLkIt.name "rec".toUTF8.toList ∧
     ∀ (Q5 : Post [i32]),
       Γpre "lk_v2_ind_check_rec" [i64] [i32] (0#64, ()) ∅ Q5 (fun _ _ _ _ => False) →
       Γpre "lk_v2_ind_check_rec" [i64] [i32] (0#64, ()) ∅
         (fun r m6 => Q5 r m6 ∧ (r.1 = 0#32 →
           ∃ lkenv' : LkEnv,
             v2Stage6DeclOk Spec.VEnv.empty ({} : LkEnv) lkenv' [] witFalseLkIt [] [] .zero []
               true false))
         (fun _ _ _ _ => False)) ∧
    -- 4. Full 6-stage `v2Obs_ad_add_inductive_extract_full` handoff on `sfV2IndCanonΓ`:
    (∀ {tcCtx envRaw decl outErr : BitVec 64} {declV : LkDecl} {m : Mem 64} {Q : Post [i32]}
        {X : XPost},
      V2IndObsAll6Bundle (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) ({} : LkEnv) witRt 0#64 Γpre →
      V2IndObsEntryInv Spec.VEnv.empty ({} : LkEnv) tcCtx witRt 0#64 envRaw decl outErr declV m →
      v2AdAddInductiveSpec Γpre (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m Q
        (fun _ _ _ _ => False) →
      Γcan "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
        (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m
        (fun r m' => Q r m' ∧ (r.1 = 0#32 →
          ∃ (vd' : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{0} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
              (fun _ _ _ _ _ _ => False) vd' okInd lkenv')) X) := by
  have h12 := nv_univV2IndObsStage12_zero_hyp
  obtain ⟨hS3Cb, hS3Sem⟩ := witFull_myEmpty_stage3
  obtain ⟨hS6, hSt5, hOut, hCons⟩ := witFull_false_stage6_and_extract
  obtain ⟨ctxRaw, decl, outErr, m0, hEntry, hLive, _⟩ := h12.2.2.2.2.1
  refine ⟨h12.1, h12.2.1, h12.2.2.1, ⟨ctxRaw, decl, outErr, m0, hEntry, hLive⟩,
    ⟨⟨witMyEmptyLkIt, hS3Cb, hS3Sem⟩, hSt5, ⟨_, hS6, hOut⟩, hCons⟩,
    ⟨v2Obs_mkRec_name_eq witFalseLkIt.name,
      fun Q5 hQ5 => v2Obs_stage6_check_rec h12.1 hSt5 hQ5⟩,
    fun hAll6 hEnt hPre =>
      v2Obs_ad_add_inductive_extract_full.{0} (trEnvCastB_empty rfl (fun _ _ h => h))
        (fun _ _ => rfl) hAll6 hEnt hPre⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univV2IndObsFull_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 nv_univV2IndObsFull_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWitness
