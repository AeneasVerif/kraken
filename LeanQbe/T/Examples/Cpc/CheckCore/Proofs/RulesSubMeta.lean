/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules.ArrayMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import Init.Omega

/-!
# Unified CheckCore Rules + SubDispatch Meta-Theorems (`Cpc.CheckCore.Proofs.RulesSubMeta`)

Houses all `*_xfree` theorems, signature alignment (`checkCoreLocalSpecs_sigs`), name uniqueness
(`checkCoreLocalSpecs_nodup`), unified verification environment `checkCoreExtEnv` (`147` reused
sub-checker functions + `145` CheckCore functions = `292` verified C0 functions),
`agreesSharedSubs_checkCoreExtEnv`, and `has_cpc_*` lookup extractors outside `Spec/` to preserve
100% `[P-Spec]` purity.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

public section

/-! ## 1. Unified Mode-Parameterized CheckCore Rule Predicate -/

/-- Unified rule predicate established by `cpc_dispatch_rule(..., modeFlags) == 1`:
21 Tseitin CNF rules (`0x0040..0x0054`), 8 sub-checker families (`0x0081..0x0088`), (when
`CPC_MODE_ALLOW_DT_QUANT` is enabled) 8 DT rules (`0x00D0..0x00D8`) + 3 quantifier/Skolem rules
(`0x00C0..0x00C2`), and (when `CPC_MODE_ALLOW_SUB_EXT` is enabled) 4 Theory-of-Arrays rules
(`0x00B0..0x00B3`). -/
@[expose] noncomputable def RawCheckCoreRuleOk (modeFlags : BitVec 64) : RawStepRulePred :=
  fun p c step premTerms =>
    (step.header.flags = stepFlagNone ∧ RawTseitinStepOk p c step premTerms) ∨
    RawSubDispatchStepOk modeFlags p c step premTerms ∨
    (modeAllowDtQuant modeFlags = true ∧
      step.header.flags = stepFlagNone ∧ RawDtQuantStepOk p c step premTerms) ∨
    (modeAllowSubExt modeFlags = true ∧
      step.header.flags = stepFlagNone ∧ RawArrayStepOk p c step premTerms)

/-- Phase-1 (`RawCertTablesValid`) rule predicate accepted by `cpc_replay_one_step` /
`cpc_replay_loop`. -/
@[expose] noncomputable def RawPhase1CoreRuleOk : RawStepRulePred :=
  fun p c step premTerms =>
    ({ prob := p, cert := c } : DagView).QuantifierFree ∧
    p.header.nDt = 0 ∧
    ∃ m : BitVec 64, RawCheckCoreRuleOk m p c step premTerms

/-! ## 2. `XFree` Meta-Theorems for All 76 New `Rules` & `SubDispatch` Contracts -/

theorem cpcNodeIsVarSymSpec_xfree : cpcNodeIsVarSymSpec.XFree := by xfree
theorem cpcNodePoolBaseSpec_xfree : cpcNodePoolBaseSpec.XFree := by xfree
theorem cpcUnwrapNotSpec_xfree : cpcUnwrapNotSpec.XFree := by xfree
theorem cpcMatchNotSpec_xfree : cpcMatchNotSpec.XFree := by xfree
theorem cpcChildInOpSpec_xfree : cpcChildInOpSpec.XFree := by xfree
theorem cpcBinChildrenSpec_xfree : cpcBinChildrenSpec.XFree := by xfree
theorem cpcCheckTseitin2LitSpec_xfree : cpcCheckTseitin2LitSpec.XFree := by xfree
theorem cpcCheckTseitin3LitSpec_xfree : cpcCheckTseitin3LitSpec.XFree := by xfree
theorem cpcCheckTseitinNarySpec_xfree : cpcCheckTseitinNarySpec.XFree := by xfree
theorem cpcCheckTseitinSpec_xfree : cpcCheckTseitinSpec.XFree := by xfree
theorem cpcDtFindCtorSpec_xfree : cpcDtFindCtorSpec.XFree := by xfree
theorem cpcDtFindPairSpec_xfree : cpcDtFindPairSpec.XFree := by xfree
theorem cpcDtTermCtorSpec_xfree : cpcDtTermCtorSpec.XFree := by xfree
theorem cpcCheckDtSplitSpec_xfree : cpcCheckDtSplitSpec.XFree := by xfree
theorem cpcCheckDtCoreSpec_xfree : cpcCheckDtCoreSpec.XFree := by xfree
theorem cpcCheckDtCycleSpec_xfree : cpcCheckDtCycleSpec.XFree := by xfree
theorem cpcTermIsClosedSpec_xfree : cpcTermIsClosedSpec.XFree := by xfree
theorem cpcCheckSubstIterSpec_xfree : cpcCheckSubstIterSpec.XFree := by xfree
theorem cpcCheckDtQuantSpec_xfree : cpcCheckDtQuantSpec.XFree := by xfree

theorem cpcAuxRd32Spec_xfree : cpcAuxRd32Spec.XFree := by xfree
theorem cpcAuxRd64Spec_xfree : cpcAuxRd64Spec.XFree := by xfree
theorem cpcCertAuxOffSpec_xfree : cpcCertAuxOffSpec.XFree := by xfree
theorem cpcNodeLitBaseSpec_xfree : cpcNodeLitBaseSpec.XFree := by xfree
theorem cpcNodeLitBoundSpec_xfree : cpcNodeLitBoundSpec.XFree := by xfree
theorem cpcSymAddrSpec_xfree : cpcSymAddrSpec.XFree := by xfree
theorem cpcEqMatchesSpec_xfree : cpcEqMatchesSpec.XFree := by xfree
theorem cpcLitJustifiesEqSpec_xfree : cpcLitJustifiesEqSpec.XFree := by xfree
theorem cpcJustifyEqSpec_xfree : cpcJustifyEqSpec.XFree := by xfree
theorem cpcCheckSubCcSpec_xfree : cpcCheckSubCcSpec.XFree := by xfree
theorem cpcLinMulI64Spec_xfree : cpcLinMulI64Spec.XFree := by xfree
theorem cpcLinReadConstSpec_xfree : cpcLinReadConstSpec.XFree := by xfree
theorem cpcLinScaleConstSpec_xfree : cpcLinScaleConstSpec.XFree := by xfree
theorem cpcLinConstDenSpec_xfree : cpcLinConstDenSpec.XFree := by xfree
theorem cpcLinExprLcmSpec_xfree : cpcLinExprLcmSpec.XFree := by xfree
theorem cpcLinAccumExprSpec_xfree : cpcLinAccumExprSpec.XFree := by xfree
theorem cpcMatchLfkAtomSpec_xfree : cpcMatchLfkAtomSpec.XFree := by xfree
theorem cpcJustifyLfkHypSpec_xfree : cpcJustifyLfkHypSpec.XFree := by xfree
theorem cpcValidateVmapSpec_xfree : cpcValidateVmapSpec.XFree := by xfree
theorem cpcCheckOrdEdgesSpec_xfree : cpcCheckOrdEdgesSpec.XFree := by xfree
theorem cpcCheckSubLfkSpec_xfree : cpcCheckSubLfkSpec.XFree := by xfree
theorem cpcMatchBbPathBoundSpec_xfree : cpcMatchBbPathBoundSpec.XFree := by xfree
theorem cpcCheckBbLeafSpec_xfree : cpcCheckBbLeafSpec.XFree := by xfree
theorem cpcCheckSubLiaBbSpec_xfree : cpcCheckSubLiaBbSpec.XFree := by xfree

theorem cpcBvReadMonomSpec_xfree : cpcBvReadMonomSpec.XFree := by xfree
theorem cpcBvAccumExprSpec_xfree : cpcBvAccumExprSpec.XFree := by xfree
theorem cpcBvNegPolyAccSpec_xfree : cpcBvNegPolyAccSpec.XFree := by xfree
theorem cpcBvCheckPolyMatchSpec_xfree : cpcBvCheckPolyMatchSpec.XFree := by xfree
theorem cpcBvCheckDiffEqSpec_xfree : cpcBvCheckDiffEqSpec.XFree := by xfree
theorem cpcBvLitMatchesHypSpec_xfree : cpcBvLitMatchesHypSpec.XFree := by xfree
theorem cpcBvJustifyHypSpec_xfree : cpcBvJustifyHypSpec.XFree := by xfree
theorem cpcBvCheckSopSpec_xfree : cpcBvCheckSopSpec.XFree := by xfree
theorem cpcBvMatchGoalLitSpec_xfree : cpcBvMatchGoalLitSpec.XFree := by xfree
theorem cpcBvJustifyGoalSpec_xfree : cpcBvJustifyGoalSpec.XFree := by xfree
theorem cpcCheckSubBvpSpec_xfree : cpcCheckSubBvpSpec.XFree := by xfree
theorem cpcLratIsWsSpec_xfree : cpcLratIsWsSpec.XFree := by xfree
theorem cpcLratSkipWsCommentsSpec_xfree : cpcLratSkipWsCommentsSpec.XFree := by xfree
theorem cpcLratParseNatSpec_xfree : cpcLratParseNatSpec.XFree := by xfree
theorem cpcLratParseClauseSpec_xfree : cpcLratParseClauseSpec.XFree := by xfree
theorem cpcLratLitInClauseSpec_xfree : cpcLratLitInClauseSpec.XFree := by xfree
theorem cpcLratFormulaEntailsClSpec_xfree : cpcLratFormulaEntailsClSpec.XFree := by xfree
theorem cpcCheckSubLratSpec_xfree : cpcCheckSubLratSpec.XFree := by xfree

theorem cpcBvpNodeOffSpec_xfree : cpcBvpNodeOffSpec.XFree := by xfree
theorem cpcBvpGetArgSpec_xfree : cpcBvpGetArgSpec.XFree := by xfree
theorem cpcBvpMatchLSpec_xfree : cpcBvpMatchLSpec.XFree := by xfree
theorem cpcBvpMatchRSpec_xfree : cpcBvpMatchRSpec.XFree := by xfree
theorem cpcBvpMatchUnSpec_xfree : cpcBvpMatchUnSpec.XFree := by xfree
theorem cpcBvpMatchBinSpec_xfree : cpcBvpMatchBinSpec.XFree := by xfree
theorem cpcBvpCheckU32ConstSpec_xfree : cpcBvpCheckU32ConstSpec.XFree := by xfree
theorem cpcBvpCheckConstSpecialSpec_xfree : cpcBvpCheckConstSpecialSpec.XFree := by xfree
theorem cpcArtLimbWord32Spec_xfree : cpcArtLimbWord32Spec.XFree := by xfree
theorem cpcBvpCheckLimbsConstSpec_xfree : cpcBvpCheckLimbsConstSpec.XFree := by xfree
theorem cpcBvpCheckNegSpec_xfree : cpcBvpCheckNegSpec.XFree := by xfree
theorem cpcBvpCheckExtSpec_xfree : cpcBvpCheckExtSpec.XFree := by xfree
theorem cpcBvpCheckIsZeroSpec_xfree : cpcBvpCheckIsZeroSpec.XFree := by xfree
theorem cpcBvpCheckFoldSpec_xfree : cpcBvpCheckFoldSpec.XFree := by xfree
theorem cpcBvpCheckIntProjSpec_xfree : cpcBvpCheckIntProjSpec.XFree := by xfree
theorem cpcBvpCheckBvSimpleSpec_xfree : cpcBvpCheckBvSimpleSpec.XFree := by xfree
theorem cpcBvpCheckBvExtSpec_xfree : cpcBvpCheckBvExtSpec.XFree := by xfree
theorem cpcBvpCheckIntSltSpec_xfree : cpcBvpCheckIntSltSpec.XFree := by xfree
theorem cpcBvpCheckIntCmpSpec_xfree : cpcBvpCheckIntCmpSpec.XFree := by xfree
theorem cpcBvpCheckBoolCoreSpec_xfree : cpcBvpCheckBoolCoreSpec.XFree := by xfree
theorem cpcBvpCheckBvSltNodeSpec_xfree : cpcBvpCheckBvSltNodeSpec.XFree := by xfree
theorem cpcBvpCheckBvPredSpec_xfree : cpcBvpCheckBvPredSpec.XFree := by xfree
theorem cpcBvpCheckSdivBranchSpec_xfree : cpcBvpCheckSdivBranchSpec.XFree := by xfree
theorem cpcBvpCheckSmodBranchSpec_xfree : cpcBvpCheckSmodBranchSpec.XFree := by xfree
theorem cpcBvpCheckSignedDivConjSpec_xfree : cpcBvpCheckSignedDivConjSpec.XFree := by xfree
theorem cpcBvpExtractDefZSpec_xfree : cpcBvpExtractDefZSpec.XFree := by xfree
theorem cpcBvpCheckDefConjSpec_xfree : cpcBvpCheckDefConjSpec.XFree := by xfree
theorem cpcBvpJustifyConjSpec_xfree : cpcBvpJustifyConjSpec.XFree := by xfree
theorem cpcBvLowerVerifySpec_xfree : cpcBvLowerVerifySpec.XFree := by xfree

theorem cpcAcOpSortOkSpec_xfree : cpcAcOpSortOkSpec.XFree := by xfree
theorem cpcAcMatchRpnSpec_xfree : cpcAcMatchRpnSpec.XFree := by xfree
theorem cpcCheckSubAcSpec_xfree : cpcCheckSubAcSpec.XFree := by xfree
theorem cpcCrpConstMatchesSpec_xfree : cpcCrpConstMatchesSpec.XFree := by xfree
theorem cpcCrpMatchRpnSpec_xfree : cpcCrpMatchRpnSpec.XFree := by xfree
theorem cpcCrpLitMatchesSpec_xfree : cpcCrpLitMatchesSpec.XFree := by xfree
theorem cpcCrpJustifyItemSpec_xfree : cpcCrpJustifyItemSpec.XFree := by xfree
theorem cpcCheckSubCrpSpec_xfree : cpcCheckSubCrpSpec.XFree := by xfree
theorem cpcMatchLiaCutsatAtomSpec_xfree : cpcMatchLiaCutsatAtomSpec.XFree := by xfree
theorem cpcJustifyLiaCutsatHypSpec_xfree : cpcJustifyLiaCutsatHypSpec.XFree := by xfree
theorem cpcCheckSubLiaCutsatSpec_xfree : cpcCheckSubLiaCutsatSpec.XFree := by xfree
theorem cpcCheckSubArtSpec_xfree : cpcCheckSubArtSpec.XFree := by xfree
theorem cpcCheckSubDispatchSpec_xfree : cpcCheckSubDispatchSpec.XFree := by xfree
theorem cpcDispatchRuleModeSpec_xfree (R : BitVec 64 → RawStepRulePred) :
    (cpcDispatchRuleModeSpec R).XFree := by xfree
theorem cpcReplayOneStepExtSpec_xfree (R : BitVec 64 → RawStepRulePred) :
    (cpcReplayOneStepExtSpec R).XFree := by xfree
theorem cpcReplayLoopExtSpec_xfree (R : BitVec 64 → RawStepRulePred) :
    (cpcReplayLoopExtSpec R).XFree := by xfree
theorem cpcCheckPhase1CoreBytesSpec_xfree (R0 : RawStepRulePred) :
    (cpcCheckPhase1CoreBytesSpec R0).XFree := by xfree
theorem cpcCheckSundanceCoreBytesSpec_xfree (R7 : RawStepRulePred) :
    (cpcCheckSundanceCoreBytesSpec R7).XFree := by xfree

/-! ## 3. Local Orchestrator Spec Table, `checkCoreExtEnv`, & `AgreesSharedSubs` -/

/-- All CheckCore-local functions in `checkCoreExtFns` (everything after `sharedSubCheckerFns`). -/
@[expose] def checkCoreLocalFns : List Fn :=
  cpcValidateExtFns ++
  cpc_rules_fns ++ cpc_sub_cc_lfk_fns ++ cpc_rules_array_fns ++ cpc_sub_bvp_lrat_fns ++
  cpc_sub_art_fns ++ [cpc_is_false_node] ++ cpc_sub_ac_crp_lia_fns ++
  [cpc_replay_one_step, cpc_replay_loop] ++ Entry.cpc_core_entry_fns

theorem checkCoreExtFns_eq_append :
    checkCoreExtFns = sharedSubCheckerFns ++ checkCoreLocalFns := by
  simp [checkCoreExtFns, checkCoreLocalFns, List.append_assoc]

/-- Complete 188-row local specification table aligned 1-to-1 with `checkCoreLocalFns`. -/
@[expose] noncomputable def checkCoreLocalSpecs : List SpecEntry :=
  extSpecs ++
  rulesSpecs ++
  subCcLfkSpecs ++
  rulesArraySpecs ++
  subBvpLratSpecs ++
  subArtSpecs ++
  [⟨"cpc_is_false_node", [i64, i64, i32], [i64], cpcIsFalseNodeSpec, true⟩] ++
  subAcCrpLiaSpecs RawCheckCoreRuleOk ++
  [⟨"cpc_replay_one_step", [i64, i64, i64, i32, i64], [i64],
      cpcReplayOneStepSpec RawPhase1CoreRuleOk, true⟩,
   ⟨"cpc_replay_loop", [i64, i64], [i64],
      cpcReplayLoopSpec RawPhase1CoreRuleOk, true⟩] ++
  [⟨"cpc_check_phase1_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cpcCheckPhase1CoreBytesSpec RawPhase1CoreRuleOk, true⟩,
   ⟨"cpc_check_sundance_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cpcCheckSundanceCoreBytesSpec (RawCheckCoreRuleOk 7#64), true⟩]

theorem checkCoreLocalSpecs_sigs :
    checkCoreLocalSpecs.map SpecEntry.sig = checkCoreLocalFns.map Fn.sig := by
  simp only [checkCoreLocalSpecs, checkCoreLocalFns, List.map_append]
  rw [extSpecs_sigs]
  rfl

theorem checkCoreLocalSpecs_nodup : (checkCoreLocalSpecs.map SpecEntry.name).Nodup := by
  have hlen := congrArg (List.map Prod.fst) checkCoreLocalSpecs_sigs
  simp only [List.map_map] at hlen
  have h1 : (checkCoreLocalSpecs.map (Prod.fst ∘ SpecEntry.sig)) =
      checkCoreLocalSpecs.map SpecEntry.name := rfl
  have h2 : (checkCoreLocalFns.map (Prod.fst ∘ Fn.sig)) =
      checkCoreLocalFns.map Fn.name := rfl
  rw [h1, h2] at hlen
  rw [hlen]
  have hnodupAll : (checkCoreExtMod.fns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic checkCoreExtMod_checkAcyclic
  change (checkCoreExtFns.map Fn.name).Nodup at hnodupAll
  rw [checkCoreExtFns_eq_append, List.map_append] at hnodupAll
  exact (List.nodup_append.mp hnodupAll).2.1

private theorem local_names_disj_shared :
    ∀ s ∈ checkCoreLocalSpecs.map SpecEntry.name, s ∉ sharedSubCheckerFns.map Fn.name := by
  have hlen := congrArg (List.map Prod.fst) checkCoreLocalSpecs_sigs
  simp only [List.map_map] at hlen
  have h1 : (checkCoreLocalSpecs.map (Prod.fst ∘ SpecEntry.sig)) =
      checkCoreLocalSpecs.map SpecEntry.name := rfl
  have h2 : (checkCoreLocalFns.map (Prod.fst ∘ Fn.sig)) =
      checkCoreLocalFns.map Fn.name := rfl
  rw [h1, h2] at hlen
  have hnodupAll : (checkCoreExtMod.fns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic checkCoreExtMod_checkAcyclic
  change (checkCoreExtFns.map Fn.name).Nodup at hnodupAll
  rw [checkCoreExtFns_eq_append, List.map_append, ← hlen] at hnodupAll
  intro s hs hsh
  exact (List.nodup_append.mp hnodupAll).2.2 s hsh s hs rfl

/-- Unified verification environment for the closed 292-function `checkCoreExtMod`. -/
@[expose] noncomputable def checkCoreExtEnv : Env :=
  Env.override (sharedSubCheckerFns.map Fn.name) sharedSubEnv
    (Env.ofTable checkCoreLocalSpecs)

/-- `checkCoreExtEnv` agrees identically with `sharedSubEnv` on all 147 sub-checker functions. -/
theorem agreesSharedSubs_checkCoreExtEnv : AgreesSharedSubs checkCoreExtEnv := by
  intro fn hfn xs m Q X
  unfold checkCoreExtEnv
  exact Env.override_pos (List.mem_map.mpr ⟨fn, hfn, rfl⟩)

/-- `checkCoreExtEnv` satisfies every entry in `checkCoreLocalSpecs`. -/
theorem sat_local_checkCoreExtEnv : checkCoreExtEnv.Sat checkCoreLocalSpecs := by
  have hTbl : (Env.ofTable checkCoreLocalSpecs).Sat checkCoreLocalSpecs :=
    Env.Sat.ofTable_self checkCoreLocalSpecs_nodup
  intro e he
  have hdisj : e.name ∉ sharedSubCheckerFns.map Fn.name :=
    local_names_disj_shared e.name (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hEq : checkCoreExtEnv e.name e.as e.rs =
      (Env.ofTable checkCoreLocalSpecs) e.name e.as e.rs := by
    funext xs m Q X
    exact propext (Env.override_neg hdisj)
  simpa only [Env.Has, hEq] using hTbl e he

/-! ## 4. Sub-Table `Env.Sat` Projections & `has_cpc_*` Lookup Extractors -/

theorem sat_ext_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat extSpecs :=
  fun e he => h e (by simp [checkCoreLocalSpecs, he])

theorem sat_validate_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat Validate.specs :=
  sat_validate_of_ext (sat_ext_of_local h)

theorem sat_rules_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat rulesSpecs :=
  fun e he => h e (by simp [checkCoreLocalSpecs, he])

theorem sat_subCcLfk_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat subCcLfkSpecs :=
  fun e he => h e (by simp [checkCoreLocalSpecs, he])

theorem sat_rulesArray_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Sat rulesArraySpecs :=
  fun e he => h e (by simp [checkCoreLocalSpecs, he])

theorem sat_subBvpLrat_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Sat subBvpLratSpecs :=
  fun e he => h e (by simp [checkCoreLocalSpecs, he])

theorem sat_subArt_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Sat subArtSpecs :=
  fun e he => h e (by simp [checkCoreLocalSpecs, he])

theorem sat_subAcCrpLia_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk) :=
  fun e he => h e (by simp [checkCoreLocalSpecs, he])

-- Rules (19 extractors)
theorem has_cpc_node_is_var_sym {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_node_is_var_sym" cpcNodeIsVarSymSpec :=
  h.has (e := ⟨"cpc_node_is_var_sym", [i64, i64, i32], [i64], cpcNodeIsVarSymSpec, true⟩)
    (by simp [rulesSpecs]) cpcNodeIsVarSymSpec_xfree

theorem has_cpc_node_pool_base {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec :=
  h.has (e := ⟨"cpc_node_pool_base", [i64, i64, i32], [i64], cpcNodePoolBaseSpec, true⟩)
    (by simp [rulesSpecs]) cpcNodePoolBaseSpec_xfree

theorem has_cpc_unwrap_not {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec :=
  h.has (e := ⟨"cpc_unwrap_not", [i64, i64, i32], [i32], cpcUnwrapNotSpec, true⟩)
    (by simp [rulesSpecs]) cpcUnwrapNotSpec_xfree

theorem has_cpc_match_not {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_match_not" cpcMatchNotSpec :=
  h.has (e := ⟨"cpc_match_not", [i64, i64, i32, i32], [i64], cpcMatchNotSpec, true⟩)
    (by simp [rulesSpecs]) cpcMatchNotSpec_xfree

theorem has_cpc_child_in_op {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_child_in_op" cpcChildInOpSpec :=
  h.has (e := ⟨"cpc_child_in_op", [i64, i64, i32, i32, i32], [i64], cpcChildInOpSpec, true⟩)
    (by simp [rulesSpecs]) cpcChildInOpSpec_xfree

theorem has_cpc_bin_children {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_bin_children" cpcBinChildrenSpec :=
  h.has (e := ⟨"cpc_bin_children", [i64, i64, i32, i32], [i64], cpcBinChildrenSpec, true⟩)
    (by simp [rulesSpecs]) cpcBinChildrenSpec_xfree

theorem has_cpc_check_tseitin_2lit {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_tseitin_2lit" cpcCheckTseitin2LitSpec :=
  h.has (e := ⟨"cpc_check_tseitin_2lit", [i64, i64, i32, i32, i32], [i64],
    cpcCheckTseitin2LitSpec, true⟩) (by simp [rulesSpecs]) cpcCheckTseitin2LitSpec_xfree

theorem has_cpc_check_tseitin_3lit {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec :=
  h.has (e := ⟨"cpc_check_tseitin_3lit", [i64, i64, i32, i32, i64], [i64],
    cpcCheckTseitin3LitSpec, true⟩) (by simp [rulesSpecs]) cpcCheckTseitin3LitSpec_xfree

theorem has_cpc_check_tseitin_nary {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_tseitin_nary" cpcCheckTseitinNarySpec :=
  h.has (e := ⟨"cpc_check_tseitin_nary", [i64, i64, i32, i32], [i64],
    cpcCheckTseitinNarySpec, true⟩) (by simp [rulesSpecs]) cpcCheckTseitinNarySpec_xfree

theorem has_cpc_check_tseitin {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_tseitin" cpcCheckTseitinSpec :=
  h.has (e := ⟨"cpc_check_tseitin", [i64, i64, i64], [i64], cpcCheckTseitinSpec, true⟩)
    (by simp [rulesSpecs]) cpcCheckTseitinSpec_xfree

theorem has_cpc_dt_find_ctor {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec :=
  h.has (e := ⟨"cpc_dt_find_ctor", [i64, i32, i32], [i64], cpcDtFindCtorSpec, true⟩)
    (by simp [rulesSpecs]) cpcDtFindCtorSpec_xfree

theorem has_cpc_dt_find_pair {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec :=
  h.has (e := ⟨"cpc_dt_find_pair", [i64, i32, i32, i32], [i64], cpcDtFindPairSpec, true⟩)
    (by simp [rulesSpecs]) cpcDtFindPairSpec_xfree

theorem has_cpc_dt_term_ctor {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec :=
  h.has (e := ⟨"cpc_dt_term_ctor", [i64, i64, i32], [i32], cpcDtTermCtorSpec, true⟩)
    (by simp [rulesSpecs]) cpcDtTermCtorSpec_xfree

theorem has_cpc_check_dt_split {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_dt_split" cpcCheckDtSplitSpec :=
  h.has (e := ⟨"cpc_check_dt_split", [i64, i64, i32], [i64], cpcCheckDtSplitSpec, true⟩)
    (by simp [rulesSpecs]) cpcCheckDtSplitSpec_xfree

theorem has_cpc_check_dt_core {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_dt_core" cpcCheckDtCoreSpec :=
  h.has (e := ⟨"cpc_check_dt_core", [i64, i64, i32, i32], [i64], cpcCheckDtCoreSpec, true⟩)
    (by simp [rulesSpecs]) cpcCheckDtCoreSpec_xfree

theorem has_cpc_check_dt_cycle {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_dt_cycle" cpcCheckDtCycleSpec :=
  h.has (e := ⟨"cpc_check_dt_cycle", [i64, i64, i64, i32], [i64], cpcCheckDtCycleSpec, true⟩)
    (by simp [rulesSpecs]) cpcCheckDtCycleSpec_xfree

theorem has_cpc_term_is_closed {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_term_is_closed" cpcTermIsClosedSpec :=
  h.has (e := ⟨"cpc_term_is_closed", [i64, i32], [i64], cpcTermIsClosedSpec, true⟩)
    (by simp [rulesSpecs]) cpcTermIsClosedSpec_xfree

theorem has_cpc_check_subst_iter {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_subst_iter" cpcCheckSubstIterSpec :=
  h.has (e := ⟨"cpc_check_subst_iter", [i64, i32, i32, i64, i64], [i64],
    cpcCheckSubstIterSpec, true⟩) (by simp [rulesSpecs]) cpcCheckSubstIterSpec_xfree

theorem has_cpc_check_dt_quant {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_dt_quant" cpcCheckDtQuantSpec :=
  h.has (e := ⟨"cpc_check_dt_quant", [i64, i64, i64], [i64], cpcCheckDtQuantSpec, true⟩)
    (by simp [rulesSpecs]) cpcCheckDtQuantSpec_xfree

-- SubCcLfk (21 extractors)
theorem has_cpc_aux_rd32 {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec :=
  h.has (e := ⟨"cpc_aux_rd32", [i64, i64], [i64], cpcAuxRd32Spec, true⟩)
    (by simp [subCcLfkSpecs]) cpcAuxRd32Spec_xfree

theorem has_cpc_aux_rd64 {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec :=
  h.has (e := ⟨"cpc_aux_rd64", [i64, i64], [i64], cpcAuxRd64Spec, true⟩)
    (by simp [subCcLfkSpecs]) cpcAuxRd64Spec_xfree

theorem has_cpc_cert_aux_off {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec :=
  h.has (e := ⟨"cpc_cert_aux_off", [i64], [i64], cpcCertAuxOffSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcCertAuxOffSpec_xfree

theorem has_cpc_node_lit_base {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec :=
  h.has (e := ⟨"cpc_node_lit_base", [i64, i64, i32], [i64], cpcNodeLitBaseSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcNodeLitBaseSpec_xfree

theorem has_cpc_node_lit_bound {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_node_lit_bound" cpcNodeLitBoundSpec :=
  h.has (e := ⟨"cpc_node_lit_bound", [i64, i64, i32], [i32], cpcNodeLitBoundSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcNodeLitBoundSpec_xfree

theorem has_cpc_sym_addr {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_sym_addr" cpcSymAddrSpec :=
  h.has (e := ⟨"cpc_sym_addr", [i64, i64, i32], [i64], cpcSymAddrSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcSymAddrSpec_xfree

theorem has_cpc_eq_matches {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_eq_matches" cpcEqMatchesSpec :=
  h.has (e := ⟨"cpc_eq_matches", [i64, i64, i32, i32, i32, i32], [i64], cpcEqMatchesSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcEqMatchesSpec_xfree

theorem has_cpc_lit_justifies_eq {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec :=
  h.has (e := ⟨"cpc_lit_justifies_eq", [i64, i64, i32, i32, i32, i32], [i64],
    cpcLitJustifiesEqSpec, true⟩) (by simp [subCcLfkSpecs]) cpcLitJustifiesEqSpec_xfree

theorem has_cpc_justify_eq {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_justify_eq" cpcJustifyEqSpec :=
  h.has (e := ⟨"cpc_justify_eq", [i64, i64, i32, i32, i32], [i64], cpcJustifyEqSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcJustifyEqSpec_xfree

theorem has_cpc_check_sub_cc {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_sub_cc" cpcCheckSubCcSpec :=
  h.has (e := ⟨"cpc_check_sub_cc", [i64, i64], [i64], cpcCheckSubCcSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcCheckSubCcSpec_xfree

theorem has_cpc_lin_mul_i64 {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_mul_i64" cpcLinMulI64Spec :=
  h.has (e := ⟨"cpc_lin_mul_i64", [i64, i64], [i64], cpcLinMulI64Spec, true⟩)
    (by simp [subCcLfkSpecs]) cpcLinMulI64Spec_xfree

theorem has_cpc_lin_read_const {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_read_const" cpcLinReadConstSpec :=
  h.has (e := ⟨"cpc_lin_read_const", [i64, i64, i32, i64], [i64], cpcLinReadConstSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcLinReadConstSpec_xfree

theorem has_cpc_lin_scale_const {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_scale_const" cpcLinScaleConstSpec :=
  h.has (e := ⟨"cpc_lin_scale_const", [i64, i64, i32, i64, i64], [i64],
    cpcLinScaleConstSpec, true⟩) (by simp [subCcLfkSpecs]) cpcLinScaleConstSpec_xfree

theorem has_cpc_lin_const_den {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_const_den" cpcLinConstDenSpec :=
  h.has (e := ⟨"cpc_lin_const_den", [i64, i64, i32], [i64],
    cpcLinConstDenSpec, true⟩) (by simp [subCcLfkSpecs]) cpcLinConstDenSpec_xfree

theorem has_cpc_lin_expr_lcm {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_expr_lcm" cpcLinExprLcmSpec :=
  h.has (e := ⟨"cpc_lin_expr_lcm", [i64, i32, i64, i64, i64], [i64],
    cpcLinExprLcmSpec, true⟩) (by simp [subCcLfkSpecs]) cpcLinExprLcmSpec_xfree

theorem has_cpc_lin_accum_expr {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_accum_expr" cpcLinAccumExprSpec :=
  h.has (e := ⟨"cpc_lin_accum_expr", [i64, i32, i64, i64, i64, i64], [i64],
    cpcLinAccumExprSpec, true⟩) (by simp [subCcLfkSpecs]) cpcLinAccumExprSpec_xfree

theorem has_cpc_match_lfk_atom {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_match_lfk_atom" cpcMatchLfkAtomSpec :=
  h.has (e := ⟨"cpc_match_lfk_atom", [i64, i32, i64, i64, i64, i64], [i64],
    cpcMatchLfkAtomSpec, true⟩) (by simp [subCcLfkSpecs]) cpcMatchLfkAtomSpec_xfree

theorem has_cpc_justify_lfk_hyp {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec :=
  h.has (e := ⟨"cpc_justify_lfk_hyp", [i64, i64, i64, i64, i64, i64], [i64],
    cpcJustifyLfkHypSpec, true⟩) (by simp [subCcLfkSpecs]) cpcJustifyLfkHypSpec_xfree

theorem has_cpc_validate_vmap {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec :=
  h.has (e := ⟨"cpc_validate_vmap", [i64, i64, i64, i64, i64], [i64], cpcValidateVmapSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcValidateVmapSpec_xfree

theorem has_cpc_check_ord_edges {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_ord_edges" cpcCheckOrdEdgesSpec :=
  h.has (e := ⟨"cpc_check_ord_edges", [i64, i64, i64, i64, i64, i64], [i64],
    cpcCheckOrdEdgesSpec, true⟩) (by simp [subCcLfkSpecs]) cpcCheckOrdEdgesSpec_xfree

theorem has_cpc_check_sub_lfk {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_sub_lfk" cpcCheckSubLfkSpec :=
  h.has (e := ⟨"cpc_check_sub_lfk", [i64, i64, i64], [i64], cpcCheckSubLfkSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcCheckSubLfkSpec_xfree

theorem has_cpc_match_bb_path_bound {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_match_bb_path_bound" cpcMatchBbPathBoundSpec :=
  h.has (e := ⟨"cpc_match_bb_path_bound", [i64, i64, i64, i64, i64], [i64],
    cpcMatchBbPathBoundSpec, true⟩) (by simp [subCcLfkSpecs]) cpcMatchBbPathBoundSpec_xfree

theorem has_cpc_check_bb_leaf {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_bb_leaf" cpcCheckBbLeafSpec :=
  h.has (e := ⟨"cpc_check_bb_leaf", [i64, i64, i64, i64, i64, i64], [i64],
    cpcCheckBbLeafSpec, true⟩) (by simp [subCcLfkSpecs]) cpcCheckBbLeafSpec_xfree

theorem has_cpc_check_sub_lia_bb {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_sub_lia_bb" cpcCheckSubLiaBbSpec :=
  h.has (e := ⟨"cpc_check_sub_lia_bb", [i64, i64], [i64], cpcCheckSubLiaBbSpec, true⟩)
    (by simp [subCcLfkSpecs]) cpcCheckSubLiaBbSpec_xfree

-- SubBvpLrat (18 extractors)
theorem has_cpc_bv_read_monom {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_read_monom" cpcBvReadMonomSpec :=
  h.has (e := ⟨"cpc_bv_read_monom", [i64, i32, i64, i64, i64, i64], [i64],
    cpcBvReadMonomSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvReadMonomSpec_xfree

theorem has_cpc_bv_accum_expr {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec :=
  h.has (e := ⟨"cpc_bv_accum_expr", [i64, i32, i64, i64, i64, i64], [i64],
    cpcBvAccumExprSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvAccumExprSpec_xfree

theorem has_cpc_bv_neg_poly_acc {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_neg_poly_acc" cpcBvNegPolyAccSpec :=
  h.has (e := ⟨"cpc_bv_neg_poly_acc", [i64, i64, i64, i64], [i64], cpcBvNegPolyAccSpec, true⟩)
    (by simp [subBvpLratSpecs]) cpcBvNegPolyAccSpec_xfree

theorem has_cpc_bv_check_poly_match {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_check_poly_match" cpcBvCheckPolyMatchSpec :=
  h.has (e := ⟨"cpc_bv_check_poly_match", [i64, i32, i64, i64, i64], [i64],
    cpcBvCheckPolyMatchSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvCheckPolyMatchSpec_xfree

theorem has_cpc_bv_check_diff_eq {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_check_diff_eq" cpcBvCheckDiffEqSpec :=
  h.has (e := ⟨"cpc_bv_check_diff_eq", [i64, i64, i64, i64, i64], [i64],
    cpcBvCheckDiffEqSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvCheckDiffEqSpec_xfree

theorem has_cpc_bv_lit_matches_hyp {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_lit_matches_hyp" cpcBvLitMatchesHypSpec :=
  h.has (e := ⟨"cpc_bv_lit_matches_hyp", [i64, i32, i32, i64, i64, i64], [i64],
    cpcBvLitMatchesHypSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvLitMatchesHypSpec_xfree

theorem has_cpc_bv_justify_hyp {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_justify_hyp" cpcBvJustifyHypSpec :=
  h.has (e := ⟨"cpc_bv_justify_hyp", [i64, i64, i64, i64, i64], [i64],
    cpcBvJustifyHypSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvJustifyHypSpec_xfree

theorem has_cpc_bv_check_sop {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_check_sop" cpcBvCheckSopSpec :=
  h.has (e := ⟨"cpc_bv_check_sop", [i64, i32, i64, i64, i64, i64], [i64],
    cpcBvCheckSopSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvCheckSopSpec_xfree

theorem has_cpc_bv_match_goal_lit {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_match_goal_lit" cpcBvMatchGoalLitSpec :=
  h.has (e := ⟨"cpc_bv_match_goal_lit", [i64, i32, i32, i64, i64, i64], [i64],
    cpcBvMatchGoalLitSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvMatchGoalLitSpec_xfree

theorem has_cpc_bv_justify_goal {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_justify_goal" cpcBvJustifyGoalSpec :=
  h.has (e := ⟨"cpc_bv_justify_goal", [i64, i64, i64, i64, i64], [i64],
    cpcBvJustifyGoalSpec, true⟩) (by simp [subBvpLratSpecs]) cpcBvJustifyGoalSpec_xfree

theorem has_cpc_check_sub_bvp {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_check_sub_bvp" cpcCheckSubBvpSpec :=
  h.has (e := ⟨"cpc_check_sub_bvp", [i64, i64], [i64], cpcCheckSubBvpSpec, true⟩)
    (by simp [subBvpLratSpecs]) cpcCheckSubBvpSpec_xfree

theorem has_cpc_lrat_is_ws {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_is_ws" cpcLratIsWsSpec :=
  h.has (e := ⟨"cpc_lrat_is_ws", [i64], [i64], cpcLratIsWsSpec, true⟩)
    (by simp [subBvpLratSpecs]) cpcLratIsWsSpec_xfree

theorem has_cpc_lrat_skip_ws_comments {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec :=
  h.has (e := ⟨"cpc_lrat_skip_ws_comments", [i64, i64], [i64],
    cpcLratSkipWsCommentsSpec, true⟩) (by simp [subBvpLratSpecs]) cpcLratSkipWsCommentsSpec_xfree

theorem has_cpc_lrat_parse_nat {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_parse_nat" cpcLratParseNatSpec :=
  h.has (e := ⟨"cpc_lrat_parse_nat", [i64, i64, i64], [i64], cpcLratParseNatSpec, true⟩)
    (by simp [subBvpLratSpecs]) cpcLratParseNatSpec_xfree

theorem has_cpc_lrat_parse_clause {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_parse_clause" cpcLratParseClauseSpec :=
  h.has (e := ⟨"cpc_lrat_parse_clause", [i64, i64, i64, i64, i64, i64], [i64],
    cpcLratParseClauseSpec, true⟩) (by simp [subBvpLratSpecs]) cpcLratParseClauseSpec_xfree

theorem has_cpc_lrat_lit_in_clause {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_lit_in_clause" cpcLratLitInClauseSpec :=
  h.has (e := ⟨"cpc_lrat_lit_in_clause", [i64, i64, i64, i64, i32], [i64],
    cpcLratLitInClauseSpec, true⟩) (by simp [subBvpLratSpecs]) cpcLratLitInClauseSpec_xfree

theorem has_cpc_lrat_formula_entails_cl {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_formula_entails_cl" cpcLratFormulaEntailsClSpec :=
  h.has (e := ⟨"cpc_lrat_formula_entails_cl", [i64, i64, i64, i32], [i64],
    cpcLratFormulaEntailsClSpec, true⟩)
    (by simp [subBvpLratSpecs]) cpcLratFormulaEntailsClSpec_xfree

theorem has_cpc_check_sub_lrat {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_check_sub_lrat" cpcCheckSubLratSpec :=
  h.has (e := ⟨"cpc_check_sub_lrat", [i64, i64], [i64], cpcCheckSubLratSpec, true⟩)
    (by simp [subBvpLratSpecs]) cpcCheckSubLratSpec_xfree

-- SubAcCrpLia + Replay (extractors)
theorem has_cpc_ac_op_sort_ok {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_ac_op_sort_ok" cpcAcOpSortOkSpec :=
  h.has (e := ⟨"cpc_ac_op_sort_ok", [i32, i64, i64, i64], [i64], cpcAcOpSortOkSpec, true⟩)
    (by simp [subAcCrpLiaSpecs]) cpcAcOpSortOkSpec_xfree

theorem has_cpc_ac_match_rpn {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_ac_match_rpn" cpcAcMatchRpnSpec :=
  h.has (e := ⟨"cpc_ac_match_rpn", [i64, i64, i64, i64, i64, i32], [i64],
    cpcAcMatchRpnSpec, true⟩) (by simp [subAcCrpLiaSpecs]) cpcAcMatchRpnSpec_xfree

theorem has_cpc_check_sub_ac {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_ac" cpcCheckSubAcSpec :=
  h.has (e := ⟨"cpc_check_sub_ac", [i64, i64, i64], [i64], cpcCheckSubAcSpec, true⟩)
    (by simp [subAcCrpLiaSpecs]) cpcCheckSubAcSpec_xfree

theorem has_cpc_crp_const_matches {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec :=
  h.has (e := ⟨"cpc_crp_const_matches", [i64, i64, i32, i64, i64], [i64],
    cpcCrpConstMatchesSpec, true⟩) (by simp [subAcCrpLiaSpecs]) cpcCrpConstMatchesSpec_xfree

theorem has_cpc_crp_match_rpn {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec :=
  h.has (e := ⟨"cpc_crp_match_rpn", [i64, i64, i64, i64, i64, i64], [i64],
    cpcCrpMatchRpnSpec, true⟩) (by simp [subAcCrpLiaSpecs]) cpcCrpMatchRpnSpec_xfree

theorem has_cpc_crp_lit_matches {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_crp_lit_matches" cpcCrpLitMatchesSpec :=
  h.has (e := ⟨"cpc_crp_lit_matches", [i64, i32, i32, i64, i64, i64], [i64],
    cpcCrpLitMatchesSpec, true⟩) (by simp [subAcCrpLiaSpecs]) cpcCrpLitMatchesSpec_xfree

theorem has_cpc_crp_justify_item {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec :=
  h.has (e := ⟨"cpc_crp_justify_item", [i64, i64, i32, i64, i64, i64], [i64],
    cpcCrpJustifyItemSpec, true⟩) (by simp [subAcCrpLiaSpecs]) cpcCrpJustifyItemSpec_xfree

theorem has_cpc_check_sub_crp {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_crp" cpcCheckSubCrpSpec :=
  h.has (e := ⟨"cpc_check_sub_crp", [i64, i64, i64], [i64], cpcCheckSubCrpSpec, true⟩)
    (by simp [subAcCrpLiaSpecs]) cpcCheckSubCrpSpec_xfree

theorem has_cpc_match_lia_cutsat_atom {Γ : Env}
    (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_match_lia_cutsat_atom" cpcMatchLiaCutsatAtomSpec :=
  h.has (e := ⟨"cpc_match_lia_cutsat_atom", [i64, i32, i64, i64, i64, i64], [i64],
    cpcMatchLiaCutsatAtomSpec, true⟩) (by simp [subAcCrpLiaSpecs]) cpcMatchLiaCutsatAtomSpec_xfree

theorem has_cpc_justify_lia_cutsat_hyp {Γ : Env}
    (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_justify_lia_cutsat_hyp" cpcJustifyLiaCutsatHypSpec :=
  h.has (e := ⟨"cpc_justify_lia_cutsat_hyp", [i64, i64, i64, i64, i64, i64], [i64],
    cpcJustifyLiaCutsatHypSpec, true⟩)
    (by simp [subAcCrpLiaSpecs]) cpcJustifyLiaCutsatHypSpec_xfree

theorem has_cpc_check_sub_lia_cutsat {Γ : Env}
    (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_lia_cutsat" cpcCheckSubLiaCutsatSpec :=
  h.has (e := ⟨"cpc_check_sub_lia_cutsat", [i64, i64], [i64], cpcCheckSubLiaCutsatSpec, true⟩)
    (by simp [subAcCrpLiaSpecs]) cpcCheckSubLiaCutsatSpec_xfree

theorem has_cpc_check_sub_art {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_check_sub_art" cpcCheckSubArtSpec :=
  h.has (e := ⟨"cpc_check_sub_art", [i64, i64], [i64], cpcCheckSubArtSpec, true⟩)
    (by simp [subArtSpecs]) cpcCheckSubArtSpec_xfree

theorem has_cpc_bvp_node_off {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec :=
  h.has (e := ⟨"cpc_bvp_node_off", [i64, i64], [i64], cpcBvpNodeOffSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpNodeOffSpec_xfree

theorem has_cpc_bvp_get_arg {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec :=
  h.has (e := ⟨"cpc_bvp_get_arg", [i64, i64, i64, i64, i64], [i64], cpcBvpGetArgSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpGetArgSpec_xfree

theorem has_cpc_bvp_match_l {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec :=
  h.has (e := ⟨"cpc_bvp_match_l", [i64, i64, i64, i64, i64], [i64], cpcBvpMatchLSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpMatchLSpec_xfree

theorem has_cpc_bvp_match_r {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec :=
  h.has (e := ⟨"cpc_bvp_match_r", [i64, i64, i64, i64, i64], [i64], cpcBvpMatchRSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpMatchRSpec_xfree

theorem has_cpc_bvp_match_un {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec :=
  h.has (e := ⟨"cpc_bvp_match_un", [i64, i64, i64, i64, i64], [i64], cpcBvpMatchUnSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpMatchUnSpec_xfree

theorem has_cpc_bvp_match_bin {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec :=
  h.has (e := ⟨"cpc_bvp_match_bin", [i64, i64, i64, i64, i64, i64], [i64],
    cpcBvpMatchBinSpec, true⟩) (by simp [subArtSpecs]) cpcBvpMatchBinSpec_xfree

theorem has_cpc_bvp_check_u32_const {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec :=
  h.has (e := ⟨"cpc_bvp_check_u32_const", [i64, i64, i64, i64], [i64],
    cpcBvpCheckU32ConstSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckU32ConstSpec_xfree

theorem has_cpc_bvp_check_const_special {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec :=
  h.has (e := ⟨"cpc_bvp_check_const_special", [i64, i64, i64, i64], [i64],
    cpcBvpCheckConstSpecialSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckConstSpecialSpec_xfree

theorem has_cpc_art_limb_word32 {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_art_limb_word32" cpcArtLimbWord32Spec :=
  h.has (e := ⟨"cpc_art_limb_word32", [i64, i64, i64], [i64], cpcArtLimbWord32Spec, true⟩)
    (by simp [subArtSpecs]) cpcArtLimbWord32Spec_xfree

theorem has_cpc_bvp_check_limbs_const {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_limbs_const" cpcBvpCheckLimbsConstSpec :=
  h.has (e := ⟨"cpc_bvp_check_limbs_const", [i64, i64, i64, i64, i64], [i64],
    cpcBvpCheckLimbsConstSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckLimbsConstSpec_xfree

theorem has_cpc_bvp_check_neg {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec :=
  h.has (e := ⟨"cpc_bvp_check_neg", [i64, i64, i64, i64], [i64], cpcBvpCheckNegSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpCheckNegSpec_xfree

theorem has_cpc_bvp_check_ext {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec :=
  h.has (e := ⟨"cpc_bvp_check_ext", [i64, i64, i64, i64, i64], [i64], cpcBvpCheckExtSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpCheckExtSpec_xfree

theorem has_cpc_bvp_check_is_zero {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_is_zero" cpcBvpCheckIsZeroSpec :=
  h.has (e := ⟨"cpc_bvp_check_is_zero", [i64, i64, i64, i64], [i64],
    cpcBvpCheckIsZeroSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckIsZeroSpec_xfree

theorem has_cpc_bvp_check_fold {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_fold" cpcBvpCheckFoldSpec :=
  h.has (e := ⟨"cpc_bvp_check_fold", [i64, i64, i64, i32, i64, i64], [i64],
    cpcBvpCheckFoldSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckFoldSpec_xfree

theorem has_cpc_bvp_check_int_proj {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec :=
  h.has (e := ⟨"cpc_bvp_check_int_proj", [i64, i64, i64, i32, i64, i64], [i64],
    cpcBvpCheckIntProjSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckIntProjSpec_xfree

theorem has_cpc_bvp_check_bv_simple {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bv_simple" cpcBvpCheckBvSimpleSpec :=
  h.has (e := ⟨"cpc_bvp_check_bv_simple", [i64, i64, i64, i64, i32, i64], [i64],
    cpcBvpCheckBvSimpleSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckBvSimpleSpec_xfree

theorem has_cpc_bvp_check_bv_ext {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bv_ext" cpcBvpCheckBvExtSpec :=
  h.has (e := ⟨"cpc_bvp_check_bv_ext", [i64, i64, i64, i32, i64], [i64],
    cpcBvpCheckBvExtSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckBvExtSpec_xfree

theorem has_cpc_bvp_check_int_slt {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_int_slt" cpcBvpCheckIntSltSpec :=
  h.has (e := ⟨"cpc_bvp_check_int_slt", [i64, i64, i64, i64, i32, i32], [i64],
    cpcBvpCheckIntSltSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckIntSltSpec_xfree

theorem has_cpc_bvp_check_int_cmp {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_int_cmp" cpcBvpCheckIntCmpSpec :=
  h.has (e := ⟨"cpc_bvp_check_int_cmp", [i64, i64, i64, i32, i64], [i64],
    cpcBvpCheckIntCmpSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckIntCmpSpec_xfree

theorem has_cpc_bvp_check_bool_core {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bool_core" cpcBvpCheckBoolCoreSpec :=
  h.has (e := ⟨"cpc_bvp_check_bool_core", [i64, i64, i64, i64, i32, i64], [i64],
    cpcBvpCheckBoolCoreSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckBoolCoreSpec_xfree

theorem has_cpc_bvp_check_bv_slt_node {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bv_slt_node" cpcBvpCheckBvSltNodeSpec :=
  h.has (e := ⟨"cpc_bvp_check_bv_slt_node", [i64, i64, i64, i64, i64], [i64],
    cpcBvpCheckBvSltNodeSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckBvSltNodeSpec_xfree

theorem has_cpc_bvp_check_bv_pred {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bv_pred" cpcBvpCheckBvPredSpec :=
  h.has (e := ⟨"cpc_bvp_check_bv_pred", [i64, i64, i64, i32, i64], [i64],
    cpcBvpCheckBvPredSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckBvPredSpec_xfree

theorem has_cpc_bvp_check_sdiv_branch {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_sdiv_branch" cpcBvpCheckSdivBranchSpec :=
  h.has (e := ⟨"cpc_bvp_check_sdiv_branch", [i64, i64, i64, i64, i64, i64], [i64],
    cpcBvpCheckSdivBranchSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckSdivBranchSpec_xfree

theorem has_cpc_bvp_check_smod_branch {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_smod_branch" cpcBvpCheckSmodBranchSpec :=
  h.has (e := ⟨"cpc_bvp_check_smod_branch", [i64, i64, i64, i64, i64, i64], [i64],
    cpcBvpCheckSmodBranchSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckSmodBranchSpec_xfree

theorem has_cpc_bvp_check_signed_div_conj {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_signed_div_conj" cpcBvpCheckSignedDivConjSpec :=
  h.has (e := ⟨"cpc_bvp_check_signed_div_conj", [i64, i64, i64, i64, i64, i64], [i64],
    cpcBvpCheckSignedDivConjSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpCheckSignedDivConjSpec_xfree

theorem has_cpc_bvp_extract_def_z {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_extract_def_z" cpcBvpExtractDefZSpec :=
  h.has (e := ⟨"cpc_bvp_extract_def_z", [i64, i64], [i64], cpcBvpExtractDefZSpec, true⟩)
    (by simp [subArtSpecs]) cpcBvpExtractDefZSpec_xfree

theorem has_cpc_bvp_check_def_conj {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_def_conj" cpcBvpCheckDefConjSpec :=
  h.has (e := ⟨"cpc_bvp_check_def_conj", [i64, i64, i64, i64, i64, i64], [i64],
    cpcBvpCheckDefConjSpec, true⟩) (by simp [subArtSpecs]) cpcBvpCheckDefConjSpec_xfree

theorem has_cpc_bvp_justify_conj {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_justify_conj" cpcBvpJustifyConjSpec :=
  h.has (e := ⟨"cpc_bvp_justify_conj", [i64, i64, i64, i64, i64], [i64],
    cpcBvpJustifyConjSpec, true⟩) (by simp [subArtSpecs]) cpcBvpJustifyConjSpec_xfree

theorem has_cpc_bv_lower_verify {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bv_lower_verify" cpcBvLowerVerifySpec :=
  h.has (e := ⟨"cpc_bv_lower_verify", [i64, i64, i64, i64], [i64], cpcBvLowerVerifySpec, true⟩)
    (by simp [subArtSpecs]) cpcBvLowerVerifySpec_xfree

theorem has_cpc_check_sub_dispatch {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_dispatch" cpcCheckSubDispatchSpec :=
  h.has (e := ⟨"cpc_check_sub_dispatch", [i64, i64, i64, i64], [i64],
    cpcCheckSubDispatchSpec, true⟩) (by simp [subAcCrpLiaSpecs]) cpcCheckSubDispatchSpec_xfree

theorem has_cpc_dispatch_rule_mode {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleModeSpec RawCheckCoreRuleOk) :=
  h.has (e := ⟨"cpc_dispatch_rule", [i64, i64, i64, i32, i64], [i64],
    cpcDispatchRuleModeSpec RawCheckCoreRuleOk, true⟩)
    (by simp [subAcCrpLiaSpecs]) (cpcDispatchRuleModeSpec_xfree RawCheckCoreRuleOk)

theorem has_cpc_replay_one_step_ext {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_replay_one_step_ext" (cpcReplayOneStepExtSpec RawCheckCoreRuleOk) :=
  h.has (e := ⟨"cpc_replay_one_step_ext", [i64, i64, i64, i32, i64], [i64],
    cpcReplayOneStepExtSpec RawCheckCoreRuleOk, true⟩)
    (by simp [subAcCrpLiaSpecs]) (cpcReplayOneStepExtSpec_xfree RawCheckCoreRuleOk)

theorem has_cpc_replay_loop_ext {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_replay_loop_ext" (cpcReplayLoopExtSpec RawCheckCoreRuleOk) :=
  h.has (e := ⟨"cpc_replay_loop_ext", [i64, i64], [i64],
    cpcReplayLoopExtSpec RawCheckCoreRuleOk, true⟩)
    (by simp [subAcCrpLiaSpecs]) (cpcReplayLoopExtSpec_xfree RawCheckCoreRuleOk)

theorem has_cpc_is_false_node_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Has "cpc_is_false_node" cpcIsFalseNodeSpec :=
  h.has (e := ⟨"cpc_is_false_node", [i64, i64, i32], [i64], cpcIsFalseNodeSpec, true⟩)
    (by simp [checkCoreLocalSpecs]) cpcIsFalseNodeSpec_xfree

theorem has_cpc_replay_one_step_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Has "cpc_replay_one_step" (cpcReplayOneStepSpec RawPhase1CoreRuleOk) :=
  h.has (e := ⟨"cpc_replay_one_step", [i64, i64, i64, i32, i64], [i64],
    cpcReplayOneStepSpec RawPhase1CoreRuleOk, true⟩)
    (by simp [checkCoreLocalSpecs]) (cpcReplayOneStepSpec_xfree RawPhase1CoreRuleOk)

theorem has_cpc_replay_loop_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Has "cpc_replay_loop" (cpcReplayLoopSpec RawPhase1CoreRuleOk) :=
  h.has (e := ⟨"cpc_replay_loop", [i64, i64], [i64],
    cpcReplayLoopSpec RawPhase1CoreRuleOk, true⟩)
    (by simp [checkCoreLocalSpecs]) (cpcReplayLoopSpec_xfree RawPhase1CoreRuleOk)

/-! ## 4. Pure `ParsedBVP1` Extractors & 47-Op `BitVec` Algebraic Lemmas (`<= std3`) -/

section SubArtPure

open Std.Tactic.BVDecide
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

theorem artMkRArrayAux_get {α : Type} (f : Nat → α) :
    ∀ (n lo i : Nat), i < n → (artMkRArrayAux f lo n).get (lo + i) = f (lo + i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, lo, i, hi => by
    have : i = 0 := by omega
    subst this; rfl
  | n + 2, lo, 0, _ => by
    simp only [artMkRArrayAux, Lean.RArray.get, Nat.add_zero]
    have hble : Nat.ble (lo + 1) lo = false := by
      cases h : Nat.ble (lo + 1) lo
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    simp [hble]
  | n + 2, lo, i + 1, hi => by
    simp only [artMkRArrayAux, Lean.RArray.get]
    have hble : Nat.ble (lo + 1) (lo + (i + 1)) = true := Nat.ble_eq.mpr (by omega)
    simp only [hble]
    rw [show lo + (i + 1) = (lo + 1) + i by omega]
    exact artMkRArrayAux_get f (n + 1) (lo + 1) i (by omega)

theorem mkArtDagAssign_get (d : DagView) (bval : (w : Nat) → Nat → BitVec w)
    (holds : Nat → Prop) {vmapBs : List UInt8} {nVars v : Nat} (hv : v < nVars) :
    (mkArtDagAssign d bval holds vmapBs nVars).get v =
      artEvalNodePacked d bval holds (auxRd32 vmapBs (4 * v)).toNat := by
  unfold mkArtDagAssign
  have h := artMkRArrayAux_get
    (fun k => artEvalNodePacked d bval holds (auxRd32 vmapBs (4 * k)).toNat) nVars 0 v hv
  rwa [Nat.zero_add] at h

theorem u32At_eq_auxRd32 (bs : List UInt8) (idx : Nat) :
    u32At bs idx = (auxRd32 bs (4 * idx)).toNat := by
  unfold u32At u32OfBytesLE auxRd32
  have h0 := (bs.getD (4 * idx) 0).toNat_lt
  have h1 := (bs.getD (4 * idx + 1) 0).toNat_lt
  have h2 := (bs.getD (4 * idx + 2) 0).toNat_lt
  have h3 := (bs.getD (4 * idx + 3) 0).toNat_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem bvpEvalBv_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nid w1 w2 : Nat} {v : BitVec w1} (hw : w2 = w1) (h : BvpEvalBv nodes assign nid w1 v) :
    BvpEvalBv nodes assign nid w2 (hw ▸ v) := by
  subst hw; exact h

theorem bvpEvalBv_var {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w slot : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opVar)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = slot)
    (hslot : slot < u32At bs 2) (hidx : u32At bs (8 + 2 * slot) = slot)
    (hvw : u32At bs (8 + 2 * slot + 1) = w) (assign : BVExpr.Assignment) :
    BvpEvalBv nodes assign nid w (BitVec.truncate w (assign.get slot).bv) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha] at hdec; unfold decodeNode at hdec
  simp only [opVar, Nat.blt, hp.vars_get slot hslot, hvw, Nat.beq_refl, Option.some.injEq] at hdec
  subst hdec
  exact ⟨.var (u32At bs (8 + 2 * slot)), hget, by rw [hidx, BVExpr.eval_var]⟩

theorem bvpEvalBv_const {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w off : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opConst)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = off)
    (assign : BVExpr.Assignment) :
    ∃ val : Nat, readConstNatAux cwords off ((w + 31) / 32) 0 = some val ∧
      BvpEvalBv nodes assign nid w (BitVec.ofNat w val) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha] at hdec; unfold decodeNode at hdec
  simp only [opConst, Nat.blt, Nat.beq] at hdec
  cases hrc : readConstNatAux cwords off ((w + 31) / 32) 0 with
  | none => rw [hrc] at hdec; cases hdec
  | some val =>
    rw [hrc, Option.some.injEq] at hdec; subst hdec
    exact ⟨val, rfl, .const (BitVec.ofNat w val), hget, rfl⟩

theorem bvpEvalBv_bin {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a b op : Nat}
    {va vb : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b)
    (hva : BvpEvalBv nodes assign a w va) (hvb : BvpEvalBv nodes assign b w vb) :
    (op = opAnd  → BvpEvalBv nodes assign nid w (va &&& vb)) ∧
    (op = opOr   → BvpEvalBv nodes assign nid w (va ||| vb)) ∧
    (op = opXor  → BvpEvalBv nodes assign nid w (va ^^^ vb)) ∧
    (op = opAdd  → BvpEvalBv nodes assign nid w (va + vb)) ∧
    (op = opMul  → BvpEvalBv nodes assign nid w (va * vb)) ∧
    (op = opUdiv → BvpEvalBv nodes assign nid w (va / vb)) ∧
    (op = opUmod → BvpEvalBv nodes assign nid w (va % vb)) ∧
    (op = opShl  → BvpEvalBv nodes assign nid w (va <<< vb.toNat)) ∧
    (op = opUshr → BvpEvalBv nodes assign nid w (va >>> vb.toNat)) ∧
    (op = opAshr → BvpEvalBv nodes assign nid w (va.sshiftRight vb.toNat)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva; obtain ⟨eb, heb, hevb⟩ := hvb
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    intro h; subst h; unfold decodeNode at hdec
    try unfold mkBvBin at hdec
    simp only [opAnd, opOr, opXor, opAdd, opMul, opUdiv, opUmod, opShl, opUshr, opAshr,
      Nat.blt, Nat.beq, hea, heb, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVExpr.eval_bin, BVBinOp.eval, heva, hevb,
      BVExpr.eval_shiftLeft, BVExpr.eval_shiftRight, BVExpr.eval_arithShiftRight,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight']⟩)

theorem bvpEvalBv_un {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a b op : Nat}
    {va : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b) (hva : BvpEvalBv nodes assign a w va) :
    (op = opNot  → BvpEvalBv nodes assign nid w (~~~va)) ∧
    (op = opRotL → BvpEvalBv nodes assign nid w (va.rotateLeft b)) ∧
    (op = opRotR → BvpEvalBv nodes assign nid w (va.rotateRight b)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  refine ⟨?_, ?_, ?_⟩ <;> (
    intro h; subst h; unfold decodeNode mkBvUn at hdec
    simp only [opNot, opRotL, opRotR, Nat.blt, Nat.beq, hea, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVExpr.eval_un, BVUnOp.eval, heva]⟩)

theorem bvpEvalBv_extract {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w lo a aw : Nat}
    {va : BitVec aw} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opExtract)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = lo)
    (hb : bvpNodeField bs nid 3 = a) (hva : BvpEvalBv nodes assign a aw va) :
    BvpEvalBv nodes assign nid w (BitVec.extractLsb' lo w va) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec; unfold decodeNode at hdec
  simp only [opExtract, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec; subst hdec
  exact ⟨_, hget, by simp [BVExpr.eval_extract, heva]⟩

theorem bvpEvalBv_append {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a b wa wb : Nat}
    {va : BitVec wa} {vb : BitVec wb} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opAppend)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b) (hsum : w = wa + wb)
    (hva : BvpEvalBv nodes assign a wa va) (hvb : BvpEvalBv nodes assign b wb vb) :
    BvpEvalBv nodes assign nid w (hsum ▸ (va ++ vb)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva; obtain ⟨eb, heb, hevb⟩ := hvb
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec; unfold decodeNode at hdec
  simp only [opAppend, Nat.blt, Nat.beq, hea, heb, hsum, ↓reduceDIte, Option.some.injEq] at hdec
  subst hdec; subst hsum
  exact ⟨_, hget, by simp [BVExpr.eval_append, heva, hevb]⟩

theorem bvpEvalBv_replicate {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a wa k : Nat}
    {va : BitVec wa} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opReplicate)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = k) (hprod : w = wa * k)
    (hva : BvpEvalBv nodes assign a wa va) :
    BvpEvalBv nodes assign nid w (hprod ▸ BitVec.replicate k va) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec; unfold decodeNode at hdec
  simp only [opReplicate, Nat.blt, Nat.beq, hea, hprod, ↓reduceDIte, Option.some.injEq] at hdec
  subst hdec; subst hprod
  exact ⟨_, hget, by simp [BVExpr.eval_replicate, heva]⟩

theorem bvpEvalBool_pred {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a b w op : Nat}
    {va vb : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b)
    (hva : BvpEvalBv nodes assign a w va) (hvb : BvpEvalBv nodes assign b w vb) :
    (op = opEq  → BvpEvalBool nodes assign nid (va = vb)) ∧
    (op = opUlt → BvpEvalBool nodes assign nid (va.ult vb = true)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva; obtain ⟨eb, heb, hevb⟩ := hvb
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  constructor
  · intro h; subst h; unfold decodeNode mkPredBin at hdec
    simp only [opEq, Nat.blt, Nat.beq, hea, heb, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval, heva, hevb]⟩
  · intro h; subst h; unfold decodeNode mkPredBin at hdec
    simp only [opUlt, Nat.blt, Nat.beq, hea, heb, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval, heva, hevb]⟩

theorem bvpEvalBool_getLsbD {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a bit w : Nat}
    {va : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opGetLsbD)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = bit) (hva : BvpEvalBv nodes assign a w va) :
    BvpEvalBool nodes assign nid (va.getLsbD bit = true) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hva
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec; unfold decodeNode at hdec
  simp only [opGetLsbD, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec; subst hdec
  exact ⟨_, hget, by simp [BVLogicalExpr.eval, BVPred.eval, heva]⟩

theorem bvpEvalBool_bconst {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid bit : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opBConst)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = bit)
    (assign : BVExpr.Assignment) :
    (bit = 1 → BvpEvalBool nodes assign nid True) ∧
    (bit = 0 → BvpEvalBool nodes assign nid False) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha] at hdec
  constructor <;> (
    intro h; subst h; unfold decodeNode at hdec
    simp only [opBConst, Nat.blt, Nat.beq] at hdec
    have h1 : (true && Nat.ble 2 2) = true := rfl
    have h0 : (true && Nat.ble 1 2) = true := rfl
    try rw [h1] at hdec
    try rw [h0] at hdec
    simp only [Option.some.injEq] at hdec; subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval]⟩)

theorem bvpEvalBool_bnot {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a : Nat} {P : Prop}
    {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opBNot)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hpa : BvpEvalBool nodes assign a P) :
    BvpEvalBool nodes assign nid (¬ P) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hpa
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha] at hdec; unfold decodeNode at hdec
  simp only [opBNot, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec; subst hdec
  refine ⟨_, hget, ?_⟩
  simp only [BVLogicalExpr.eval, Bool.not_eq_true']
  cases h : ea.eval assign <;> simp [h] at heva ⊢ <;> exact heva

theorem bvpEvalBool_gate {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a b op : Nat} {P Q : Prop}
    {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b)
    (hpa : BvpEvalBool nodes assign a P) (hpb : BvpEvalBool nodes assign b Q) :
    (op = opGateAnd → BvpEvalBool nodes assign nid (P ∧ Q)) ∧
    (op = opGateOr  → BvpEvalBool nodes assign nid (P ∨ Q)) ∧
    (op = opGateXor → BvpEvalBool nodes assign nid (Core.smtXor P Q)) ∧
    (op = opGateBeq → BvpEvalBool nodes assign nid (P ↔ Q)) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hpa; obtain ⟨eb, heb, hevb⟩ := hpb
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb] at hdec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; unfold decodeNode mkGateNode at hdec
    simp only [opGateAnd, Nat.blt, Nat.beq, hea, heb, Option.some.injEq] at hdec; subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, Gate.eval, heva, hevb]⟩
  · intro h; subst h; unfold decodeNode mkGateNode at hdec
    simp only [opGateOr, Nat.blt, Nat.beq, hea, heb, Option.some.injEq] at hdec; subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, Gate.eval, heva, hevb]⟩
  · intro h; subst h; unfold decodeNode mkGateNode at hdec
    simp only [opGateXor, Nat.blt, Nat.beq, hea, heb, Option.some.injEq] at hdec; subst hdec
    refine ⟨_, hget, ?_⟩
    simp only [BVLogicalExpr.eval, Gate.eval, Core.smtXor]
    cases ha' : ea.eval assign <;> cases hb' : eb.eval assign <;> simp [ha', hb'] at heva hevb ⊢
    · exact ⟨fun hp => absurd hp heva, fun _ => hevb⟩
    · exact Or.inr ⟨heva, hevb⟩
    · exact Or.inl ⟨heva, hevb⟩
    · exact ⟨fun _ => hevb, fun hnp => absurd heva hnp⟩
  · intro h; subst h; unfold decodeNode mkGateNode at hdec
    simp only [opGateBeq, Nat.blt, Nat.beq, hea, heb, Option.some.injEq] at hdec; subst hdec
    refine ⟨_, hget, ?_⟩
    simp only [BVLogicalExpr.eval, Gate.eval]
    cases ha' : ea.eval assign <;> cases hb' : eb.eval assign <;> simp [ha', hb'] at heva hevb ⊢
    · exact ⟨fun h => absurd h heva, fun h => absurd h hevb⟩
    · exact fun h => heva (h.mpr hevb)
    · exact fun h => hevb (h.mp heva)
    · exact ⟨fun _ => hevb, fun _ => heva⟩

theorem bvpEvalBool_ite {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a b c : Nat} {C P Q : Prop}
    {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opIte)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b) (hc : bvpNodeField bs nid 4 = c)
    (hpc : BvpEvalBool nodes assign a C) (hpt : BvpEvalBool nodes assign b P)
    (hpe : BvpEvalBool nodes assign c Q) :
    BvpEvalBool nodes assign nid (Core.smtIte C P Q) := by
  obtain ⟨nd, hget, hdec, _, _⟩ := hp.nodes_step nid hnid
  obtain ⟨ea, hea, heva⟩ := hpc; obtain ⟨eb, heb, hevb⟩ := hpt; obtain ⟨ec, hec, hevc⟩ := hpe
  change decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
    (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd at hdec
  rw [hop, hw, ha, hb, hc] at hdec; unfold decodeNode at hdec
  simp only [opIte, Nat.blt, Nat.beq, hea, heb, hec, Option.some.injEq] at hdec; subst hdec
  refine ⟨_, hget, ?_⟩
  simp only [BVLogicalExpr.eval, Core.smtIte]
  cases ha' : ea.eval assign <;> simp [ha'] at heva ⊢
  · simp only [heva, ↓reduceIte]; exact hevc
  · simp only [heva, ↓reduceIte]; exact hevb

theorem bvpEvalBool_iff_congr {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nid : Nat} {P Q : Prop} (h : BvpEvalBool nodes assign nid P) (hiff : P ↔ Q) :
    BvpEvalBool nodes assign nid Q := by
  obtain ⟨e, he, hev⟩ := h; exact ⟨e, he, hev.trans hiff⟩

theorem bv_neg_eq_not_add_one {w : Nat} (x : BitVec w) : ~~~x + 1#w = -x := by
  rw [BitVec.neg_eq_not_add]

theorem bv_allOnes_eq_not_zero (w : Nat) : ~~~(0#w) = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bv_intMin_eq_append {w : Nat} (hw : 1 < w) :
    have hsum : w = 1 + (w - 1) := by omega
    hsum ▸ ((1#1) ++ (0#(w - 1))) = BitVec.intMin w := by
  intro hsum
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcast : ∀ (m n : Nat) (h : m = n) (x : BitVec n) (j : Nat),
      (h ▸ x).getLsbD j = x.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [hcast w (1 + (w - 1)) hsum _ i, BitVec.getLsbD_append, BitVec.getLsbD_intMin]
  by_cases hlt : i < w - 1
  · simp [hlt, show ¬ (i + 1 = w) by omega]
  · have hiw : i = w - 1 := by omega
    subst hiw
    simp [Nat.lt_irrefl, show w - 1 + 1 = w by omega, show w - 1 - (w - 1) = 0 by omega]

theorem bv_zeroExtend_eq_append {xw k : Nat} (x : BitVec xw) :
    have hsum : xw + k = k + xw := Nat.add_comm xw k
    hsum ▸ ((0#k) ++ x) = BitVec.zeroExtend (xw + k) x := by
  intro hsum
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec n) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [hcast _ _ hsum _ i, BitVec.getLsbD_append, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hlt : i < xw
  · simp [hlt, hi]
  · simp only [hlt, ↓reduceIte, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
      (Nat.pow_le_pow_right (by omega) (by omega)))).symm

theorem bv_signExtend_eq_append {xw k : Nat} (hxw : 0 < xw) (_hk : 0 < k) (x : BitVec xw) :
    have hsum : xw + k = k + xw := Nat.add_comm xw k
    have hrep : k = 1 * k := (Nat.one_mul k).symm
    let hi : BitVec k := hrep ▸ BitVec.replicate k (BitVec.extractLsb' (xw - 1) 1 x)
    hsum ▸ (hi ++ x) = BitVec.signExtend (xw + k) x := by
  intro hsum hrep hi
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec n) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [hcast _ _ hsum _ i, BitVec.getLsbD_append, BitVec.getLsbD_signExtend]
  by_cases hlt : i < xw
  · simp [hlt, hiLt]
  · simp only [hlt, ↓reduceIte, hiLt, decide_true, Bool.true_and]; dsimp only [hi]
    rw [hcast _ _ hrep _ (i - xw), BitVec.getLsbD_replicate, BitVec.getLsbD_extractLsb',
      BitVec.msb_eq_getLsbD_last]
    have hmod : (i - xw) % 1 = 0 := Nat.mod_one _
    simp [hmod, show (0 : Nat) < 1 by omega, show xw - 1 < xw by omega, show i - xw < k by omega]

private theorem two_pow_eq_mul_two {w : Nat} (hw : 0 < w) :
    2 ^ w = 2 ^ (w - 1) * 2 := by
  conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]

private theorem int_natCast_two_pow (k : Nat) : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by
  simp

private theorem two_pow_int_eq_two_mul {w : Nat} (hw : 0 < w) :
    (2 ^ w : Int) = 2 * 2 ^ (w - 1) := by
  have h : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    rw [two_pow_eq_mul_two hw, Nat.mul_comm]
  exact_mod_cast h

private theorem bv_toInt_ge_neg {w : Nat} (hw : 0 < w) (x : BitVec w) :
    -(2 ^ (w - 1) : Int) ≤ x.toInt := by
  have hpow := two_pow_eq_mul_two hw
  have hc1 := int_natCast_two_pow (w - 1); have hc2 := int_natCast_two_pow w
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem bv_toInt_lt_pos {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toInt < 2 ^ (w - 1) := by
  have hpow := two_pow_eq_mul_two hw
  have hc1 := int_natCast_two_pow (w - 1); have hc2 := int_natCast_two_pow w
  have hx := x.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem bv_is_zero_bv1 {w : Nat} (hw : 0 < w) (x : BitVec w) :
    ~~~(BitVec.extractLsb' (w - 1) 1 (x ||| (-x))) = BitVec.ofBool (x == 0#w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_ofBool, Nat.add_zero, show (0 : Nat) < 1 by omega, decide_true, Bool.true_and]
  by_cases hx : x = 0#w
  · subst hx; simp [BitVec.neg_zero]
  · simp only [beq_eq_false_iff_ne.mpr hx]
    have hpow := two_pow_eq_mul_two hw
    have hmsb : x.getLsbD (w - 1) = true ∨ (-x).getLsbD (w - 1) = true := by
      have hne : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq (by simpa using h0))
      by_cases h1 : x.getLsbD (w - 1) = true
      · exact Or.inl h1
      · right
        have hlt : x.toNat < 2 ^ (w - 1) := by
          have hbit : x.getLsbD (w - 1) = false := by cases h : x.getLsbD (w - 1) <;> simp_all
          rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide] at hbit
          have : ¬ (2 ^ (w - 1) ≤ x.toNat) := by simpa using hbit
          omega
        have hneg : (-x).toNat = 2 ^ w - x.toNat := by
          rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega)]
        rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]; simp [hneg]; omega
    rcases hmsb with h1 | h1 <;> simp [h1]

theorem bv_smtUDiv_eq_or_mask {w : Nat} (_hw : 0 < w) (x y : BitVec w) :
    have hrep : w = 1 * w := (Nat.one_mul w).symm
    (x / y) ||| (hrep ▸ BitVec.replicate w (BitVec.ofBool (y == 0#w))) = BitVec.smtUDiv x y := by
  intro hrep; unfold BitVec.smtUDiv
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec n) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  rw [BitVec.getLsbD_or, hcast _ _ hrep _ i, BitVec.getLsbD_replicate]
  by_cases hy : y = 0#w
  · subst hy; simp [hi, Nat.mod_one]
  · simp [hy, hi, Nat.mod_one, beq_eq_false_iff_ne.mpr hy]

theorem bv_comp_eq_is_zero_xor {w : Nat} (x y : BitVec w) :
    BitVec.ofBool ((x ^^^ y) == 0#w) = BitVec.ofBool (x == y) := by
  congr 1
  by_cases h : x = y
  · subst h; simp
  · have hne : x ^^^ y ≠ 0#w := fun hz => h (BitVec.xor_eq_zero_iff.mp hz)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private theorem bv_xor_intMin_eq_add {w : Nat} (hw : 0 < w) (z : BitVec w) :
    z ^^^ BitVec.intMin w = z + BitVec.intMin w := by
  have hpow := two_pow_eq_mul_two hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have htop : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_intMin, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_intMin]
  change (z.getLsbD i ^^ decide (i + 1 = w)) = ((z + BitVec.intMin w).toNat).testBit i
  rw [BitVec.toNat_add, htop]
  by_cases hlt : i < w - 1
  · have hneq : ¬ (i + 1 = w) := by omega
    simp only [hneq, decide_false, Bool.bne_false]
    have htb : ((z.toNat + 2 ^ (w - 1)) % 2 ^ w).testBit i =
        (z.toNat + 2 ^ (w - 1)).testBit i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    rw [htb, show 2 ^ (w - 1) = 2 ^ (i + 1) * 2 ^ (w - 1 - (i + 1)) by
      rw [← Nat.pow_add]; congr 1; omega]
    have hmod : (z.toNat + 2 ^ (i + 1) * 2 ^ (w - 1 - (i + 1))) % 2 ^ (i + 1) =
        z.toNat % 2 ^ (i + 1) := Nat.add_mul_mod_self_left _ _ _
    have h1 := Nat.testBit_mod_two_pow (x := z.toNat + 2 ^ (i + 1) * 2 ^ (w - 1 - (i + 1)))
      (j := i + 1) (i := i)
    have h2 := Nat.testBit_mod_two_pow (x := z.toNat) (j := i + 1) (i := i)
    rw [hmod, decide_eq_true (Nat.lt_succ_self i), Bool.true_and] at h1
    rw [decide_eq_true (Nat.lt_succ_self i), Bool.true_and] at h2
    rw [← h1, h2]; rfl
  · have hiw : i = w - 1 := by omega
    subst hiw
    simp only [show w - 1 + 1 = w by omega, decide_true, Bool.bne_true]
    have hz := z.isLt
    have hmod : (z.toNat + 2 ^ (w - 1)) % 2 ^ w =
        if z.toNat < 2 ^ (w - 1) then z.toNat + 2 ^ (w - 1) else z.toNat - 2 ^ (w - 1) := by
      by_cases h : z.toNat < 2 ^ (w - 1)
      · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [h, ↓reduceIte]
        rw [show z.toNat + 2 ^ (w - 1) = 2 ^ w + (z.toNat - 2 ^ (w - 1)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hmsb : ∀ n : Nat, n < 2 ^ w → (n.testBit (w - 1) = decide (2 ^ (w - 1) ≤ n)) := by
      intro n hn
      have hdiv : n / 2 ^ (w - 1) = if 2 ^ (w - 1) ≤ n then 1 else 0 := by
        split <;> rename_i h'
        · have h1 : 1 ≤ n / 2 ^ (w - 1) := Nat.div_pos h' hpos
          have h2 : n / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        · exact Nat.div_eq_of_lt (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      split <;> rename_i h' <;> simp [h']
    by_cases h : z.toNat < 2 ^ (w - 1)
    · simp only [h, ↓reduceIte]
      rw [hmsb _ (by omega), show z.getLsbD (w - 1) = z.toNat.testBit (w - 1) from rfl, hmsb _ hz]
      simp [show ¬ (2 ^ (w - 1) ≤ z.toNat) by omega,
        show 2 ^ (w - 1) ≤ z.toNat + 2 ^ (w - 1) by omega]
    · simp only [h, ↓reduceIte]
      rw [hmsb _ (by omega), show z.getLsbD (w - 1) = z.toNat.testBit (w - 1) from rfl, hmsb _ hz]
      simp [show 2 ^ (w - 1) ≤ z.toNat by omega,
        show ¬ (2 ^ (w - 1) ≤ z.toNat - 2 ^ (w - 1)) by omega]

theorem bv_slt_eq_ult_xor_intMin {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.slt y = (x ^^^ BitVec.intMin w).ult (y ^^^ BitVec.intMin w) := by
  have hpow := two_pow_eq_mul_two hw; have hpowI := two_pow_int_eq_two_mul hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have htop : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_intMin, Nat.mod_eq_of_lt (by omega)]
  have hflip : ∀ z : BitVec w,
      ((z ^^^ BitVec.intMin w).toNat : Int) = z.toInt + 2 ^ (w - 1) := by
    intro z
    have hc1 := int_natCast_two_pow (w - 1); have hc2 := int_natCast_two_pow w
    rw [bv_xor_intMin_eq_add hw, BitVec.toNat_add, htop, BitVec.toInt_eq_toNat_cond]
    have hz := z.isLt
    by_cases hlt : 2 * z.toNat < 2 ^ w
    · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [hlt, ↓reduceIte]
      rw [show z.toNat + 2 ^ (w - 1) = 2 ^ w + (z.toNat - 2 ^ (w - 1)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, BitVec.ult_iff_toNat_lt]
  have hx := hflip x; have hy := hflip y; omega

theorem bv_negOverflow_eq_intMin {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.negOverflow = (x == BitVec.intMin w) := by
  unfold BitVec.negOverflow
  have hpow := two_pow_eq_mul_two hw; have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have him : (BitVec.intMin w).toInt = -(2 ^ (w - 1) : Int) := by
    rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (by omega)]; simp
  rw [← him]
  by_cases h : x = BitVec.intMin w
  · subst h; simp
  · have hne : x.toInt ≠ (BitVec.intMin w).toInt := fun heq => h (BitVec.eq_of_toInt_eq heq)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

theorem bv_uaddOverflow_eq_ult {w : Nat} (x y : BitVec w) :
    x.uaddOverflow y = (x + y).ult x := by
  apply Bool.eq_iff_iff.mpr; unfold BitVec.uaddOverflow
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add, decide_eq_true_iff]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hsum : x.toNat + y.toNat = 2 ^ w + (x.toNat + y.toNat - 2 ^ w) := by omega
    have hm : (x.toNat + y.toNat) % 2 ^ w = x.toNat + y.toNat - 2 ^ w := by
      conv => lhs; rw [hsum]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm]; omega

theorem bv_usubOverflow_eq_ult {w : Nat} (x y : BitVec w) :
    x.usubOverflow y = x.ult y := by
  apply Bool.eq_iff_iff.mpr; unfold BitVec.usubOverflow
  rw [BitVec.ult_iff_toNat_lt, decide_eq_true_iff]

private theorem bv_msb_iff_toInt_neg {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.getLsbD (w - 1) = true ↔ x.toInt < 0 := by
  have hpow := two_pow_eq_mul_two hw; have hc2 := int_natCast_two_pow w
  rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp [h, show ¬ (2 ^ (w - 1) ≤ x.toNat) by omega]
  · simp [h, show 2 ^ (w - 1) ≤ x.toNat by omega]; omega

private theorem bmod_two_pow_eq {w : Nat} (hw : 0 < w) {a : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ a) (hhi : a < 2 ^ (w - 1)) :
    a.bmod (2 ^ w) = a := by
  have hpow := two_pow_int_eq_two_mul hw
  have hcast : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
  exact Int.bmod_eq_of_le_mul_two (by rw [hcast]; omega) (by rw [hcast]; omega)

private theorem bmod_add_two_pow {w : Nat} (a k : Int) :
    (a + k * (2 ^ w : Nat)).bmod (2 ^ w) = a.bmod (2 ^ w) := by
  simp only [Int.bmod_def, Int.add_mul_emod_self_right]

theorem bv_saddOverflow_eq_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.saddOverflow y =
      ((x.getLsbD (w - 1) == y.getLsbD (w - 1)) &&
       (x.getLsbD (w - 1) ^^ (x + y).getLsbD (w - 1))) := by
  unfold BitVec.saddOverflow
  have hpow := two_pow_int_eq_two_mul hw
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have hadd : (x + y).toInt =
      if x.toInt + y.toInt ≥ 2 ^ (w - 1) then x.toInt + y.toInt - 2 ^ w
      else if x.toInt + y.toInt < -2 ^ (w - 1) then x.toInt + y.toInt + 2 ^ w
      else x.toInt + y.toInt := by
    rw [BitVec.toInt_add]
    by_cases hhi : x.toInt + y.toInt ≥ 2 ^ (w - 1)
    · simp only [hhi, ↓reduceIte]
      have hs := bmod_add_two_pow (w := w) (x.toInt + y.toInt) (-1)
      have hc := int_natCast_two_pow w
      rw [show x.toInt + y.toInt + (-1) * (2 ^ w : Nat) = x.toInt + y.toInt - 2 ^ w by omega] at hs
      rw [← hs]; exact bmod_two_pow_eq hw (by omega) (by omega)
    · simp only [hhi, ↓reduceIte]
      by_cases hlo : x.toInt + y.toInt < -2 ^ (w - 1)
      · simp only [hlo, ↓reduceIte]
        have hs := bmod_add_two_pow (w := w) (x.toInt + y.toInt) 1
        have hc := int_natCast_two_pow w
        rw [show x.toInt + y.toInt + 1 * (2 ^ w : Nat) = x.toInt + y.toInt + 2 ^ w by omega] at hs
        rw [← hs]; exact bmod_two_pow_eq hw (by omega) (by omega)
      · simp only [hlo, ↓reduceIte]; exact bmod_two_pow_eq hw (by omega) (by omega)
  have hbx := bv_msb_iff_toInt_neg hw x; have hby := bv_msb_iff_toInt_neg hw y
  have hbr := bv_msb_iff_toInt_neg hw (x + y); rw [hadd] at hbr
  cases hx' : x.getLsbD (w - 1) <;> cases hy' : y.getLsbD (w - 1) <;>
    cases hr' : (x + y).getLsbD (w - 1) <;> simp [hx', hy', hr'] at hbx hby hbr ⊢ <;> omega

theorem bv_ssubOverflow_eq_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.ssubOverflow y =
      ((x.getLsbD (w - 1) ^^ y.getLsbD (w - 1)) &&
       (x.getLsbD (w - 1) ^^ (x - y).getLsbD (w - 1))) := by
  unfold BitVec.ssubOverflow
  have hpow := two_pow_int_eq_two_mul hw
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have hsub : (x - y).toInt =
      if x.toInt - y.toInt ≥ 2 ^ (w - 1) then x.toInt - y.toInt - 2 ^ w
      else if x.toInt - y.toInt < -2 ^ (w - 1) then x.toInt - y.toInt + 2 ^ w
      else x.toInt - y.toInt := by
    rw [BitVec.toInt_sub]
    by_cases hhi : x.toInt - y.toInt ≥ 2 ^ (w - 1)
    · simp only [hhi, ↓reduceIte]
      have hs := bmod_add_two_pow (w := w) (x.toInt - y.toInt) (-1)
      have hc := int_natCast_two_pow w
      rw [show x.toInt - y.toInt + (-1) * (2 ^ w : Nat) = x.toInt - y.toInt - 2 ^ w by omega] at hs
      rw [← hs]; exact bmod_two_pow_eq hw (by omega) (by omega)
    · simp only [hhi, ↓reduceIte]
      by_cases hlo : x.toInt - y.toInt < -2 ^ (w - 1)
      · simp only [hlo, ↓reduceIte]
        have hs := bmod_add_two_pow (w := w) (x.toInt - y.toInt) 1
        have hc := int_natCast_two_pow w
        rw [show x.toInt - y.toInt + 1 * (2 ^ w : Nat) = x.toInt - y.toInt + 2 ^ w by omega] at hs
        rw [← hs]; exact bmod_two_pow_eq hw (by omega) (by omega)
      · simp only [hlo, ↓reduceIte]; exact bmod_two_pow_eq hw (by omega) (by omega)
  have hbx := bv_msb_iff_toInt_neg hw x; have hby := bv_msb_iff_toInt_neg hw y
  have hbr := bv_msb_iff_toInt_neg hw (x - y); rw [hsub] at hbr
  cases hx' : x.getLsbD (w - 1) <;> cases hy' : y.getLsbD (w - 1) <;>
    cases hr' : (x - y).getLsbD (w - 1) <;> simp [hx', hy', hr'] at hbx hby hbr ⊢ <;> omega

theorem bv_umulOverflow_eq_hi {w : Nat} (x y : BitVec w) :
    x.umulOverflow y =
      !(BitVec.extractLsb' w w
          (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) == 0#w) := by
  unfold BitVec.umulOverflow
  have hx := x.isLt; have hy := y.isLt
  have hprod : (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y).toNat =
      x.toNat * y.toNat := by
    change (BitVec.setWidth (w + w) x * BitVec.setWidth (w + w) y).toNat = x.toNat * y.toNat
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]
    exact Nat.mod_eq_of_lt (by rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy)
  have hhi : (BitVec.extractLsb' w w
      (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y)).toNat =
      (x.toNat * y.toNat) / 2 ^ w := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hprod]
    exact Nat.mod_eq_of_lt (by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy)
  by_cases hov : x.toNat * y.toNat ≥ 2 ^ w
  · simp only [hov, decide_true]
    have hne : BitVec.extractLsb' w w
        (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) ≠ 0#w := by
      intro h0; have h0n := congrArg BitVec.toNat h0
      rw [hhi, BitVec.toNat_zero] at h0n
      have := Nat.div_pos hov (Nat.two_pow_pos w); omega
    simp [beq_eq_false_iff_ne.mpr hne]
  · simp only [hov, decide_false]
    have heq : BitVec.extractLsb' w w
        (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) = 0#w := by
      apply BitVec.eq_of_toNat_eq; rw [hhi, BitVec.toNat_zero]; exact Nat.div_eq_of_lt (by omega)
    simp [heq]

theorem bv_smulOverflow_eq_hi {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    have hrep : w = 1 * w := (Nat.one_mul w).symm
    x.smulOverflow y =
      !(BitVec.extractLsb' w w
          (BitVec.signExtend (w + w) x * BitVec.signExtend (w + w) y) ==
        hrep ▸ BitVec.replicate w
          (BitVec.extractLsb' (w - 1) 1
            (BitVec.signExtend (w + w) x * BitVec.signExtend (w + w) y))) := by
  intro hrep; unfold BitVec.smulOverflow
  let p := BitVec.signExtend (w + w) x * BitVec.signExtend (w + w) y
  have hcast : ∀ (m n : Nat) (h : m = n) (v : BitVec n) (j : Nat),
      (h ▸ v).getLsbD j = v.getLsbD j := by rintro m _ rfl _ _; rfl
  have hp_toInt : p.toInt = x.toInt * y.toInt := by
    have hsx : (BitVec.signExtend (w + w) x).toInt = x.toInt :=
      BitVec.toInt_signExtend_of_le (by omega)
    have hsy : (BitVec.signExtend (w + w) y).toInt = y.toInt :=
      BitVec.toInt_signExtend_of_le (by omega)
    have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
    have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
    have hc1 := int_natCast_two_pow (w - 1); have hc2 := int_natCast_two_pow (w + w - 1)
    have hxa : x.toInt.natAbs ≤ 2 ^ (w - 1) := by omega
    have hya : y.toInt.natAbs ≤ 2 ^ (w - 1) := by omega
    have hprod_na : (x.toInt * y.toInt).natAbs ≤ 2 ^ (w - 1) * 2 ^ (w - 1) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hxa hya
    have hpow2 : 2 ^ (w + w - 1) = 2 ^ (w - 1) * 2 ^ w := by
      rw [show w + w - 1 = (w - 1) + w by omega, Nat.pow_add]
    have hpoww := two_pow_eq_mul_two hw; have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    have hprod_lt : (x.toInt * y.toInt).natAbs < 2 ^ (w + w - 1) := by
      have : 2 ^ (w - 1) * 2 ^ (w - 1) < 2 ^ (w - 1) * 2 ^ w :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      omega
    rw [BitVec.toInt_mul, hsx, hsy]
    exact bmod_two_pow_eq (w := w + w) (by omega) (by omega) (by omega)
  have hlo_eq : BitVec.signExtend (w + w) (BitVec.extractLsb' 0 w p) = p ↔
      BitVec.extractLsb' w w p =
        hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p) := by
    constructor
    · intro hse; apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_extractLsb', hcast _ _ hrep _ j, BitVec.getLsbD_replicate,
        BitVec.getLsbD_extractLsb']
      have := congrArg (fun v => v.getLsbD (w + j)) hse
      rw [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last] at this
      simp only [show w + j < w + w by omega, decide_true, Bool.true_and,
        show ¬ (w + j < w) by omega, ↓reduceIte] at this
      rw [BitVec.getLsbD_extractLsb'] at this
      simp only [Nat.zero_add, show w - 1 < w by omega, decide_true, Bool.true_and] at this
      simp only [hj, show j < 1 * w by omega, Nat.mod_one, show (0 : Nat) < 1 by omega,
        decide_true, Bool.true_and, Nat.add_zero]
      exact this.symm
    · intro hhi; apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last,
        BitVec.getLsbD_extractLsb']
      by_cases hlt : j < w
      · simp [hj, hlt]
      · have := congrArg (fun v => v.getLsbD (j - w)) hhi
        rw [BitVec.getLsbD_extractLsb', hcast _ _ hrep _ (j - w), BitVec.getLsbD_replicate,
          BitVec.getLsbD_extractLsb'] at this
        simp only [show j - w < w by omega, show j - w < 1 * w by omega, decide_true,
          Bool.true_and, Nat.mod_one, show w + (j - w) = j by omega, Nat.add_zero,
          show (0 : Nat) < 1 by omega] at this
        simp only [hj, hlt, ↓reduceIte, decide_true, Bool.true_and, show w - 1 < w by omega,
          Nat.zero_add]
        exact this.symm
  have hrange : (-(2 ^ (w - 1) : Int) ≤ p.toInt ∧ p.toInt < 2 ^ (w - 1)) ↔
      BitVec.signExtend (w + w) (BitVec.extractLsb' 0 w p) = p := by
    constructor
    · rintro ⟨hlo, hhi⟩; apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_extractLsb', Nat.shiftRight_zero]
      have hmod : (p.toNat : Int).bmod (2 ^ w) = p.toInt.bmod (2 ^ w) := by
        rw [BitVec.toInt_eq_toNat_cond]
        split
        · rfl
        · have h2 : ((2 ^ (w + w) : Nat) : Int) = (2 ^ w : Int) * ((2 ^ w : Nat) : Int) := by
            rw [Nat.pow_add, Int.natCast_mul, int_natCast_two_pow]
          have hs := bmod_add_two_pow (w := w) (p.toNat : Int) (-(2 ^ w : Int))
          rw [show (p.toNat : Int) + -(2 ^ w : Int) * ((2 ^ w : Nat) : Int) =
              (p.toNat : Int) - ((2 ^ (w + w) : Nat) : Int) by rw [h2, Int.neg_mul]; omega] at hs
          exact hs.symm
      rw [hmod]; exact bmod_two_pow_eq hw hlo hhi
    · intro hse; rw [← hse, BitVec.toInt_signExtend_of_le (by omega)]
      exact ⟨bv_toInt_ge_neg hw _, bv_toInt_lt_pos hw _⟩
  rw [← hp_toInt]
  change (decide (p.toInt ≥ 2 ^ (w - 1)) || decide (p.toInt < -2 ^ (w - 1))) =
    !(BitVec.extractLsb' w w p == hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p))
  by_cases h : BitVec.extractLsb' w w p =
      hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p)
  · have ⟨hlo, hhi⟩ := hrange.mpr (hlo_eq.mpr h)
    rw [beq_iff_eq.mpr h, Bool.not_true]
    simp [show ¬ (p.toInt ≥ 2 ^ (w - 1)) by omega, show ¬ (p.toInt < -2 ^ (w - 1)) by omega]
  · have hnot : ¬ (-(2 ^ (w - 1) : Int) ≤ p.toInt ∧ p.toInt < 2 ^ (w - 1)) :=
      fun hr => h (hlo_eq.mp (hrange.mp hr))
    rw [beq_eq_false_iff_ne.mpr h, Bool.not_false]
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

theorem bv_sdivOverflow_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.sdivOverflow y = (x == BitVec.intMin w && y == BitVec.allOnes w) := by
  unfold BitVec.sdivOverflow
  have hpow := two_pow_eq_mul_two hw; have hc1 := int_natCast_two_pow (w - 1)
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have him : (BitVec.intMin w).toInt = -(2 ^ (w - 1) : Int) := by
    rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (by omega)]; simp
  have hao : (BitVec.allOnes w).toInt = -1 := by rw [BitVec.toInt_allOnes]; simp [hw]
  by_cases hxy : x = BitVec.intMin w ∧ y = BitVec.allOnes w
  · rcases hxy with ⟨rfl, rfl⟩
    have hdiv : (-(2 ^ (w - 1) : Int)) / (-1 : Int) = 2 ^ (w - 1) := by
      rw [Int.ediv_neg, Int.ediv_one, Int.neg_neg]
    rw [him, hao, hdiv]; simp
  · have hfalse : (x == BitVec.intMin w && y == BitVec.allOnes w) = false := by
      by_cases h1 : x = BitVec.intMin w
      · have h2 : y ≠ BitVec.allOnes w := fun h => hxy ⟨h1, h⟩
        simp [h1, beq_eq_false_iff_ne.mpr h2]
      · simp [beq_eq_false_iff_ne.mpr h1]
    rw [hfalse]
    have hbounds : -(2 ^ (w - 1) : Int) ≤ x.toInt / y.toInt ∧ x.toInt / y.toInt < 2 ^ (w - 1) := by
      by_cases hyz : y.toInt = 0
      · rw [hyz, Int.ediv_zero]; omega
      · by_cases hy1' : y.toInt = 1
        · rw [hy1', Int.ediv_one]; omega
        · by_cases hym1 : y.toInt = -1
          · have hxne : x.toInt ≠ -(2 ^ (w - 1) : Int) := fun heq =>
              hxy ⟨BitVec.eq_of_toInt_eq (by rw [heq, him]),
                   BitVec.eq_of_toInt_eq (by rw [hym1, hao])⟩
            rw [hym1, Int.ediv_neg, Int.ediv_one]; omega
          · have hw2 : 2 ≤ w := by
              by_cases hw1 : w = 1
              · subst hw1; simp at hy0 hy1; omega
              · omega
            have h2w : (2 : Int) ≤ 2 ^ (w - 1) := by
              have : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              exact_mod_cast this
            have hge2 : ∀ (b : Int), 2 ≤ b →
                -(2 ^ (w - 1) : Int) < x.toInt / b ∧ x.toInt / b < 2 ^ (w - 1) := by
              intro b hb
              have hlo : (-(2 ^ (w - 1) : Int) + 1) * b ≤ x.toInt := by
                have hle : 0 ≤ (2 ^ (w - 1) : Int) - 1 := by omega
                have hmul := Int.mul_le_mul_of_nonneg_left hb hle
                have hneg : ((2 ^ (w - 1) : Int) - 1) * b = -((-(2 ^ (w - 1) : Int) + 1) * b) := by
                  rw [← Int.neg_mul]; congr 1; omega
                omega
              have hhi : x.toInt < (2 ^ (w - 1) : Int) * b := by
                have h1 : (2 ^ (w - 1) : Int) * 2 ≤ (2 ^ (w - 1) : Int) * b :=
                  Int.mul_le_mul_of_nonneg_left hb (by omega)
                omega
              have hdlo : -(2 ^ (w - 1) : Int) + 1 ≤ x.toInt / b :=
                (Int.le_ediv_iff_mul_le (by omega)).mpr hlo
              have hdhi : x.toInt / b < 2 ^ (w - 1) :=
                (Int.ediv_lt_iff_lt_mul (by omega)).mpr hhi
              omega
            by_cases hypos : 2 ≤ y.toInt
            · have := hge2 y.toInt hypos; omega
            · have hyneg : 2 ≤ -y.toInt := by omega
              have h := hge2 (-y.toInt) hyneg
              rw [show x.toInt / y.toInt = -(x.toInt / (-y.toInt)) by
                rw [← Int.ediv_neg, Int.neg_neg]]; omega
    simp [show ¬ (2 ^ (w - 1) ≤ x.toInt / y.toInt) by omega,
          show ¬ (x.toInt / y.toInt < -(2 ^ (w - 1) : Int)) by omega]

theorem bv_rotateLeft_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.rotateLeft (k % w) = x.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_rotateLeft]

theorem bv_rotateRight_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.rotateRight (k % w) = x.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_rotateRight]

theorem bv_ofInt_toInt_eq {w : Nat} (hw : 0 < w) {n : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ n) (hhi : n < 2 ^ (w - 1)) :
    (BitVec.ofInt w n).toInt = n := by
  rw [BitVec.toInt_ofInt]; exact bmod_two_pow_eq hw hlo hhi

theorem bv_ofInt_ubvToInt {w xw : Nat} (x : BitVec xw) :
    BitVec.ofInt w (x.toNat : Int) = BitVec.zeroExtend w x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact (BitVec.toNat_setWidth (i := w) (x := x)).symm

theorem bv_ofInt_sbvToInt {w xw : Nat} (x : BitVec xw) :
    BitVec.ofInt w x.toInt = BitVec.signExtend w x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend]
  by_cases h : xw ≤ w
  · rw [Nat.min_eq_right h]
    by_cases hxw0 : xw = 0
    · subst hxw0
      have h0 : x.toInt = 0 := by
        rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; simp at this ⊢; omega
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w; have hcw := int_natCast_two_pow w
      rw [h0, Int.bmod_def, Int.bmod_def]
      simp [Int.zero_emod, show (0 : Int) < (2 ^ w + 1) / 2 by omega]
    · have hx0 := bv_toInt_ge_neg (by omega) x; have hx1 := bv_toInt_lt_pos (by omega) x
      have hle : (2 ^ (xw - 1) : Int) ≤ 2 ^ (w - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      rw [bmod_two_pow_eq (by omega) (by omega) (by omega),
          bmod_two_pow_eq (by omega) hx0 hx1]
  · rw [Nat.min_eq_left (by omega)]

theorem bv_smtSDiv_eq_4way {w : Nat} (x y : BitVec w) :
    BitVec.smtSDiv x y =
      if !x.msb && !y.msb then BitVec.smtUDiv x y
      else if x.msb && !y.msb then -(BitVec.smtUDiv (-x) y)
      else if !x.msb && y.msb then -(BitVec.smtUDiv x (-y))
      else BitVec.smtUDiv (-x) (-y) := by
  unfold BitVec.smtSDiv; cases hx : x.msb <;> cases hy : y.msb <;> simp

theorem bv_srem_eq_4way {w : Nat} (x y : BitVec w) :
    BitVec.srem x y =
      if !x.msb && !y.msb then x % y
      else if x.msb && !y.msb then -((-x) % y)
      else if !x.msb && y.msb then x % (-y)
      else -((-x) % (-y)) := by
  unfold BitVec.srem; cases hx : x.msb <;> cases hy : y.msb <;> simp

theorem bv_smod_eq_4way {w : Nat} (x y : BitVec w) :
    BitVec.smod x y =
      if !x.msb && !y.msb then x % y
      else if x.msb && !y.msb then
        let u := (-x) % y
        if u = 0#w then u else y - u
      else if !x.msb && y.msb then
        let u := x % (-y)
        if u = 0#w then u else u + y
      else -((-x) % (-y)) := by
  unfold BitVec.smod; cases hx : x.msb <;> cases hy : y.msb <;> simp [BitVec.sub_eq_add_neg]

theorem readConstNatAux_cwords_match {cwords : BinTree Nat} {f : Nat → Nat} {base nw : Nat}
    (hc : ∀ j < nw, cwords.get? (base + j) = some (f j)) (h32 : ∀ j < nw, f j < 2 ^ 32) :
    ∃ val : Nat, readConstNatAux cwords base nw 0 = some val ∧
      ∀ b < nw * 32, val.testBit b = (f (b / 32)).testBit (b % 32) := by
  obtain ⟨val, hrc, hbits⟩ := readConstNatAux_of_cwords (cwords := cwords) (f := f) (base := base)
    nw 0 hc
  exact ⟨val, hrc, fun b hb => hbits b hb h32⟩

theorem bitVec_ofNat_eq_of_words {w : Nat} (v1 v2 : Nat)
    (h : ∀ j < (w + 31) / 32,
      (if j + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0 then
        ((v1 / 2 ^ (32 * j)) % 2 ^ 32) % 2 ^ (w % 32) =
        ((v2 / 2 ^ (32 * j)) % 2 ^ 32) % 2 ^ (w % 32)
       else
        (v1 / 2 ^ (32 * j)) % 2 ^ 32 = (v2 / 2 ^ (32 * j)) % 2 ^ 32)) :
    BitVec.ofNat w v1 = BitVec.ofNat w v2 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]
  let j := b / 32; let r := b % 32
  have hj : j < (w + 31) / 32 := by omega
  have htb : ∀ n : Nat, n.testBit b = ((n / 2 ^ (32 * j)) % 2 ^ 32).testBit r := by
    intro n
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : r < 32), Bool.true_and,
      Nat.testBit_div_two_pow]
    congr 1; omega
  rw [htb v1, htb v2]
  have hjh := h j hj
  by_cases htop : j + 1 = (w + 31) / 32 ∧ w % 32 ≠ 0
  · simp only [htop.1, htop.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hjh
    have hrlt : r < w % 32 := by omega
    have hmod : ∀ x : Nat, x.testBit r = (x % 2 ^ (w % 32)).testBit r := fun x => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hrlt, Bool.true_and]
    rw [hmod (v1 / 2 ^ (32 * j) % 2 ^ 32), hmod (v2 / 2 ^ (32 * j) % 2 ^ 32), hjh]
  · simp only [htop, ↓reduceIte] at hjh; rw [hjh]

theorem extractLitLimbs?_of_le (lits : Array UInt64) :
    ∀ (cnt off : Nat), off + cnt ≤ lits.size →
      ∃ limbs : List UInt64, extractLitLimbs? lits off cnt = some limbs ∧
        limbs.length = cnt ∧ ∀ m < cnt, limbs.getD m 0 = lits.getD (off + m) 0
  | 0, _, _ => ⟨[], rfl, rfl, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | cnt + 1, off, hle => by
    have hOff : off < lits.size := by omega
    rcases extractLitLimbs?_of_le lits cnt (off + 1) (by omega) with ⟨rest, hrec, hlen, hget⟩
    refine ⟨lits[off]'hOff :: rest, ?_, by simp [hlen], fun m hm => ?_⟩
    · unfold extractLitLimbs?; simp [hOff, hrec]
    · cases m with
      | zero => simp [List.getD, Array.getD, hOff]
      | succ m' =>
        simpa [List.getD, show off + (m' + 1) = off + 1 + m' by omega] using
          hget m' (Nat.lt_of_succ_lt_succ hm)

theorem limbsToNat_lt_pow64 (limbs : List UInt64) :
    limbsToNat limbs < 2 ^ (64 * limbs.length) := by
  induction limbs with
  | nil => simp [limbsToNat]
  | cons l ls ih =>
    simp only [limbsToNat, List.length_cons]
    have hl := l.toNat_lt
    have hpow : 2 ^ (64 * (ls.length + 1)) = 2 ^ 64 * 2 ^ (64 * ls.length) := by
      rw [show 64 * (ls.length + 1) = 64 + 64 * ls.length by omega, Nat.pow_add]
    rw [hpow]
    have hmul : limbsToNat ls * 2 ^ 64 + 2 ^ 64 ≤ 2 ^ (64 * ls.length) * 2 ^ 64 := by
      have : limbsToNat ls + 1 ≤ 2 ^ (64 * ls.length) := ih
      simpa [Nat.add_mul] using Nat.mul_le_mul_right (2 ^ 64) this
    rw [Nat.mul_comm (2 ^ 64)]; omega

theorem limbsToNat_word32 (limbs : List UInt64) (j : Nat) :
    (limbsToNat limbs / 2 ^ (32 * j)) % 2 ^ 32 =
      if j / 2 < limbs.length then
        let limb := (limbs.getD (j / 2) 0).toNat
        if j % 2 = 0 then limb % 2 ^ 32 else limb / 2 ^ 32
      else 0 := by
  have hgen : ∀ (ls : List UInt64) (m : Nat),
      (limbsToNat ls / 2 ^ (64 * m)) % 2 ^ 64 =
        if m < ls.length then (ls.getD m 0).toNat else 0 := by
    intro ls
    induction ls with
    | nil => intro m; simp [limbsToNat]
    | cons l rest ih =>
      intro m; unfold limbsToNat
      cases m with
      | zero =>
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.length_cons, Nat.zero_lt_succ,
          ↓reduceIte, List.getD_cons_zero]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.toNat_lt]
      | succ m' =>
        have hpow : 2 ^ (64 * (m' + 1)) = 2 ^ 64 * 2 ^ (64 * m') := by
          rw [show 64 * (m' + 1) = 64 + 64 * m' by omega, Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64),
          Nat.div_eq_of_lt l.toNat_lt, Nat.zero_add, ih m']
        simp [List.length_cons, Nat.succ_lt_succ_iff]
  have hlimb := hgen limbs (j / 2)
  by_cases hpar : j % 2 = 0
  · rw [show 32 * j = 64 * (j / 2) by omega, hpar]; simp only [↓reduceIte]
    rw [show (limbsToNat limbs / 2 ^ (64 * (j / 2))) % 2 ^ 32 =
        ((limbsToNat limbs / 2 ^ (64 * (j / 2))) % 2 ^ 64) % 2 ^ 32 by
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))], hlimb]
    split <;> simp
  · rw [show 32 * j = 64 * (j / 2) + 32 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    simp only [hpar, ↓reduceIte]
    have hhi : ∀ n : Nat, (n / 2 ^ 32) % 2 ^ 32 = (n % 2 ^ 64) / 2 ^ 32 := fun n => by
      rw [show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_div_self]
    rw [hhi, hlimb]; split <;> simp

theorem bvpEvalBool_root_eval {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {assign : BVExpr.Assignment}
    (h : BvpEvalBool nodes assign (u32At bs 5) True) :
    prog.eval assign = true := by
  obtain ⟨e, he, hev⟩ := h
  rw [hp.root_get] at he; injection he with hpe; injection hpe with hpe'
  subst hpe'; exact hev.mpr trivial

theorem bvp_var_width_of_valid {bs : List UInt8} (hv : ValidBVP1 bs) {nid slot : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opVar)
    (ha : bvpNodeField bs nid 2 = slot) :
    slot < u32At bs 2 ∧ bvpNodeField bs nid 1 = u32At bs (8 + 2 * slot + 1) := by
  have hok := hv.nodes_ok nid hnid
  unfold validNodeAt at hok; dsimp only at hok
  have hf0 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid) = 0 := hop
  have hf2 : u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * nid + 2) = slot := ha
  rw [hf0, hf2] at hok
  simp only [opVar, show ¬ ((0 : Nat) ≥ 32) by decide,
    show ((0 : Nat) == 0) = true by decide, ↓reduceIte] at hok
  by_cases hge : slot ≥ u32At bs 2
  · simp [hge] at hok
  · simp only [hge, ↓reduceIte, beq_iff_eq] at hok
    exact ⟨Nat.lt_of_not_le hge, hok.symm⟩

theorem artVmap_eval_var_bv {d : DagView} {bs vmapBs : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {nVars nid slot tid w : Nat}
    (hp : ParsedBVP1 bs vars cwords nodes prog)
    (hvmap : ArtDagVmapValid d bs vmapBs nVars)
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opVar)
    (ha : bvpNodeField bs nid 2 = slot)
    (hvtid : (auxRd32 vmapBs (4 * slot)).toNat = tid)
    (hsort : d.nodeSortExt tid = .bv w)
    (bval : (w : Nat) → Nat → BitVec w) (holds : Nat → Prop) :
    BvpEvalBv nodes (mkArtDagAssign d bval holds vmapBs nVars) nid w (bval w tid) := by
  obtain ⟨hslot, hwF⟩ := bvp_var_width_of_valid hp.valid hnid hop ha
  have hslotV : slot < nVars := hvmap.1 ▸ hslot
  obtain ⟨hidx, _, hvs⟩ := hvmap.2.2 slot hslotV
  rw [hvtid, hsort] at hvs
  rcases hvs with hvwEq | ⟨hb, _⟩
  · injection hvwEq with hvw
    have hev := bvpEvalBv_var hp hnid hop (hwF.trans hvw.symm) ha hslot hidx hvw.symm
      (mkArtDagAssign d bval holds vmapBs nVars)
    rw [mkArtDagAssign_get d bval holds hslotV, hvtid] at hev
    unfold artEvalNodePacked at hev; rw [hsort] at hev; dsimp only at hev
    rwa [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq] at hev
  · cases hb

theorem artVmap_eval_bool {d : DagView} {bs vmapBs : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {nVars bvpNid vn slot tid : Nat}
    (hp : ParsedBVP1 bs vars cwords nodes prog)
    (hvmap : ArtDagVmapValid d bs vmapBs nVars)
    (hbn : bvpNid < u32At bs 3) (hbop : bvpNodeField bs bvpNid 0 = opGetLsbD)
    (hbw : bvpNodeField bs bvpNid 1 = 1) (hba : bvpNodeField bs bvpNid 2 = vn)
    (hbb : bvpNodeField bs bvpNid 3 = 0)
    (hvn : vn < u32At bs 3) (hvop : bvpNodeField bs vn 0 = opVar)
    (hva : bvpNodeField bs vn 2 = slot)
    (hvtid : (auxRd32 vmapBs (4 * slot)).toNat = tid)
    (hsort : d.nodeSortExt tid = .bool)
    (bval : (w : Nat) → Nat → BitVec w) (holds : Nat → Prop) :
    BvpEvalBool nodes (mkArtDagAssign d bval holds vmapBs nVars) bvpNid (holds tid) := by
  obtain ⟨hslot, hwF⟩ := bvp_var_width_of_valid hp.valid hvn hvop hva
  have hslotV : slot < nVars := hvmap.1 ▸ hslot
  obtain ⟨hidx, _, hvs⟩ := hvmap.2.2 slot hslotV
  rw [hvtid, hsort] at hvs
  rcases hvs with hbv | ⟨_, hvw1⟩
  · cases hbv
  · have hev := bvpEvalBv_var hp hvn hvop (hwF.trans hvw1) hva hslot hidx hvw1
      (mkArtDagAssign d bval holds vmapBs nVars)
    rw [mkArtDagAssign_get d bval holds hslotV, hvtid] at hev
    unfold artEvalNodePacked at hev; rw [hsort] at hev; dsimp only at hev
    rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq] at hev
    have hg := bvpEvalBool_getLsbD hp hbn hbop hbw hba hbb hev
    refine bvpEvalBool_iff_congr hg ?_
    by_cases hh : holds tid <;> simp [hh]

theorem artTmap_get_bv {d : DagView} {bval : (w : Nat) → Nat → BitVec w}
    {holds : Nat → Prop} {assign : BVExpr.Assignment} {nodes : BinTree ProgNode}
    {tmapBs : List UInt8} {upto k w bn : Nat}
    (ht : ArtDagTmapValid d bval holds assign nodes tmapBs upto)
    (hk : k < upto) (hbn : (auxRd32 tmapBs (4 * k)).toNat = bn) (hne : bn ≠ 0xFFFFFFFF)
    (hs : d.nodeSortExt k = .bv w) :
    BvpEvalBv nodes assign bn w (bval w k) := by
  have hm := ht.2.2 k hk (by rw [hbn]; exact hne)
  rw [hbn] at hm
  rcases hm.2 with ⟨w', hs', hev⟩ | ⟨hs', _⟩
  · rw [hs] at hs'; injection hs' with hweq; subst hweq; exact hev
  · rw [hs] at hs'; cases hs'

theorem artTmap_get_bool {d : DagView} {bval : (w : Nat) → Nat → BitVec w}
    {holds : Nat → Prop} {assign : BVExpr.Assignment} {nodes : BinTree ProgNode}
    {tmapBs : List UInt8} {upto k bn : Nat}
    (ht : ArtDagTmapValid d bval holds assign nodes tmapBs upto)
    (hk : k < upto) (hbn : (auxRd32 tmapBs (4 * k)).toNat = bn) (hne : bn ≠ 0xFFFFFFFF)
    (hs : d.nodeSortExt k = .bool) :
    BvpEvalBool nodes assign bn (holds k) := by
  have hm := ht.2.2 k hk (by rw [hbn]; exact hne)
  rw [hbn] at hm
  rcases hm.2 with ⟨w', hs', _⟩ | ⟨_, hev⟩
  · rw [hs] at hs'; cases hs'
  · exact hev

theorem extractPoolChildren?_spec (pool : Array UInt32) (bound : Nat) :
    ∀ (cnt off : Nat) (cs : List Nat),
      extractPoolChildren? pool bound off cnt = some cs →
      cs.length = cnt ∧
      ∀ j (_hj : j < cnt) (hp : off + j < pool.size),
        cs[j]? = some (pool[off + j]'hp).toNat
  | 0, _, cs, h => by
    unfold extractPoolChildren? at h; injection h with hcs; subst hcs
    exact ⟨rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
  | cnt + 1, off, cs, h => by
    unfold extractPoolChildren? at h
    by_cases hOff : off < pool.size
    · simp only [hOff, ↓reduceDIte] at h
      by_cases hLt : (pool[off]'hOff).toNat < bound
      · simp only [hLt, ↓reduceIte] at h
        cases hrec : extractPoolChildren? pool bound (off + 1) cnt with
        | none => rw [hrec] at h; cases h
        | some rest =>
          rw [hrec] at h; dsimp only [Bind.bind, Option.bind] at h
          injection h with hcs; subst hcs
          obtain ⟨hlen, hget⟩ := extractPoolChildren?_spec pool bound cnt (off + 1) rest hrec
          refine ⟨by simp [hlen], fun j hj hp => ?_⟩
          cases j with
          | zero => simp
          | succ j' =>
            have hidx : off + (j' + 1) = off + 1 + j' := by omega
            simp only [List.getElem?_cons_succ, hidx]
            exact hget j' (Nat.lt_of_succ_lt_succ hj) (by omega)
      · simp [hLt] at h
    · simp [hOff] at h

private theorem foldLeft1_snoc_loc {α : Type} (f : α → α → α) (u : α) :
    ∀ (rest : List α) (a y : α),
      foldLeft1 f u (a :: (rest ++ [y])) = f (foldLeft1 f u (a :: rest)) y
  | [], _, _ => by unfold foldLeft1; unfold foldLeft1; rfl
  | b :: tl, a, y => by
    simp only [List.cons_append]
    rw [foldLeft1, foldLeft1, foldLeft1_snoc_loc f u tl (f a b) y]

theorem foldLeft1_take_one {α : Type} (f : α → α → α) (u : α) (xs : List α)
    (h : 0 < xs.length) :
    foldLeft1 f u (xs.take 1) = xs[0]'h := by
  cases xs with
  | nil => cases h
  | cons x _ => unfold foldLeft1; rfl

theorem foldLeft1_take_succ {α : Type} (f : α → α → α) (u : α) (xs : List α)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k < xs.length) :
    foldLeft1 f u (xs.take (k + 1)) = f (foldLeft1 f u (xs.take k)) (xs[k]'hk) := by
  have htk : xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := List.take_succ_eq_append_getElem hk
  cases hxs : xs.take k with
  | nil =>
    have : (xs.take k).length = 0 := by rw [hxs]; rfl
    rw [List.length_take] at this; omega
  | cons a rest =>
    rw [htk, hxs, List.cons_append, foldLeft1_snoc_loc]

theorem evalDagBvConcatList_take_one (d : DagView) (bval : (w : Nat) → Nat → BitVec w)
    {cs : List Nat} (h0 : 0 < cs.length) {w0 : Nat} (hs0 : d.nodeSortExt (cs[0]'h0) = .bv w0) :
    evalDagBvConcatList d bval (cs.take 1) = ⟨w0, bval w0 (cs[0]'h0)⟩ := by
  cases cs with
  | nil => cases h0
  | cons c _ =>
    simp only [List.take, evalDagBvConcatList]
    simp only [List.getElem_cons_zero] at hs0 ⊢; rw [hs0]

theorem evalDagBvConcatList_take_succ (d : DagView) (bval : (w : Nat) → Nat → BitVec w)
    {cs : List Nat} {k : Nat} (hk1 : 1 ≤ k) (hk : k < cs.length)
    {wk : Nat} (hsk : d.nodeSortExt (cs[k]'hk) = .bv wk) :
    let prev := evalDagBvConcatList d bval (cs.take k)
    evalDagBvConcatList d bval (cs.take (k + 1)) = ⟨prev.1 + wk, prev.2 ++ bval wk (cs[k]'hk)⟩ := by
  intro prev
  have htk : cs.take (k + 1) = cs.take k ++ [cs[k]'hk] := List.take_succ_eq_append_getElem hk
  cases hcs : cs.take k with
  | nil =>
    have : (cs.take k).length = 0 := by rw [hcs]; rfl
    rw [List.length_take] at this; omega
  | cons c0 rest =>
    have hprev : prev = evalDagBvConcatList d bval (c0 :: rest) := by
      dsimp only [prev]; rw [hcs]
    rw [htk, hcs, hprev]
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, evalDagBvConcatList, List.foldl]
      rw [hsk]; rfl
    | cons c1 rest' =>
      simp only [List.cons_append, evalDagBvConcatList, List.foldl_append, List.foldl]
      rw [hsk]; rfl

theorem bvpEval_bv_slt {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {cmp w : Nat} {vl vr : BitVec w} (hw : 0 < w)
    (h : BvpEvalBool nodes assign cmp
      ((vl ^^^ BitVec.intMin w).ult (vr ^^^ BitVec.intMin w) = true)) :
    BvpEvalBool nodes assign cmp (Ops.Bv.bvslt vl vr) :=
  bvpEvalBool_iff_congr h (by unfold Ops.Bv.bvslt; rw [bv_slt_eq_ult_xor_intMin hw])

theorem bvpEval_int_slt_of_bv {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {cmp w : Nat} {x y : Int}
    (hev : BvpEvalBool nodes assign cmp (Ops.Bv.bvslt (BitVec.ofInt w x) (BitVec.ofInt w y)))
    (hx : (BitVec.ofInt w x).toInt = x) (hy : (BitVec.ofInt w y).toInt = y) :
    BvpEvalBool nodes assign cmp (x < y) :=
  bvpEvalBool_iff_congr hev (by unfold Ops.Bv.bvslt; rw [BitVec.slt_iff_toInt_lt, hx, hy])

theorem bvpEval_int_eq_of_bv {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {cmp w : Nat} {x y : Int}
    (hev : BvpEvalBool nodes assign cmp (BitVec.ofInt w x = BitVec.ofInt w y))
    (hx : (BitVec.ofInt w x).toInt = x) (hy : (BitVec.ofInt w y).toInt = y) :
    BvpEvalBool nodes assign cmp (x = y) :=
  bvpEvalBool_iff_congr hev ⟨fun h => by rw [← hx, ← hy, h], fun h => by rw [h]⟩

theorem bvpEval_sdiv_branch_true {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {br w : Nat} {neg : Bool} {va vb vz : BitVec w}
    (hbr : BvpEvalBool nodes assign br
      (Core.smtIte (vb = 0#w)
        (vz = if neg then BitVec.ofNat w 1 else BitVec.allOnes w)
        (vz = if neg then -(va / vb) else va / vb)))
    (hvz : vz = if vb == 0#w then (if neg then BitVec.ofNat w 1 else BitVec.allOnes w)
                else (if neg then -(va / vb) else va / vb)) :
    BvpEvalBool nodes assign br True := by
  refine bvpEvalBool_iff_congr hbr ⟨fun _ => trivial, fun _ => ?_⟩
  unfold Core.smtIte
  by_cases hb0 : vb = 0#w
  · simp [hb0, hvz]
  · simp [hb0, beq_eq_false_iff_ne.mpr hb0, hvz]

theorem bvpEval_smod_branch_true {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {br w : Nat} {isSub : Bool} {vu vy vz : BitVec w}
    (hbr : BvpEvalBool nodes assign br
      (Core.smtIte (vu = 0#w) (vz = vu)
        (vz = if isSub then vy + (-vu) else vu + vy)))
    (hvz : vz = if vu == 0#w then 0#w else (if isSub then vy - vu else vu + vy)) :
    BvpEvalBool nodes assign br True := by
  refine bvpEvalBool_iff_congr hbr ⟨fun _ => trivial, fun _ => ?_⟩
  unfold Core.smtIte
  by_cases hu0 : vu = 0#w
  · simp [hu0, hvz]
  · simp [hu0, beq_eq_false_iff_ne.mpr hu0, BitVec.sub_eq_add_neg, hvz]

theorem bvpEval_signed_div_4way_true {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {cj w : Nat} {vx vy : BitVec w} {PTT PTF PFT PFF : Prop}
    (_hw : 0 < w)
    (hcj : BvpEvalBool nodes assign cj
      (Core.smtIte (vx.getLsbD (w - 1) = true)
        (Core.smtIte (vy.getLsbD (w - 1) = true) PTT PTF)
        (Core.smtIte (vy.getLsbD (w - 1) = true) PFT PFF)))
    (hgoal : if !vx.msb && !vy.msb then PFF
             else if vx.msb && !vy.msb then PTF
             else if !vx.msb && vy.msb then PFT
             else PTT) :
    BvpEvalBool nodes assign cj True := by
  refine bvpEvalBool_iff_congr hcj ⟨fun _ => trivial, fun _ => ?_⟩
  unfold Core.smtIte
  rw [← BitVec.msb_eq_getLsbD_last, ← BitVec.msb_eq_getLsbD_last]
  cases hx : vx.msb <;> cases hy : vy.msb <;> simp [hx, hy] at hgoal ⊢ <;> exact hgoal

end SubArtPure

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
