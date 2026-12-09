/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink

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
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay

public section

/-! ## 1. Unified Mode-Parameterized CheckCore Rule Predicate -/

/-- Unified rule predicate established by `cpc_dispatch_rule(..., modeFlags) == 1`:
21 Tseitin CNF rules (`0x0040..0x0054`), 8 sub-checker families (`0x0081..0x0088`), and (when
`CPC_MODE_ALLOW_DT_QUANT` is enabled) 8 DT rules (`0x00D0..0x00D8`) + 3 quantifier/Skolem rules
(`0x00C0..0x00C2`). -/
@[expose] noncomputable def RawCheckCoreRuleOk (modeFlags : BitVec 64) : RawStepRulePred :=
  fun p c step premTerms =>
    (step.header.flags = stepFlagNone ∧ RawTseitinStepOk p c step premTerms) ∨
    RawSubDispatchStepOk modeFlags p c step premTerms ∨
    (modeAllowDtQuant modeFlags = true ∧
      step.header.flags = stepFlagNone ∧ RawDtQuantStepOk p c step premTerms)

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
  cpc_rules_fns ++ cpc_sub_cc_lfk_fns ++ cpc_sub_bvp_lrat_fns ++
  [cpc_is_false_node] ++ cpc_sub_ac_crp_lia_fns ++
  [cpc_replay_one_step, cpc_replay_loop] ++ Entry.cpc_core_entry_fns

theorem checkCoreExtFns_eq_append :
    checkCoreExtFns = sharedSubCheckerFns ++ checkCoreLocalFns := by
  simp [checkCoreExtFns, checkCoreLocalFns, List.append_assoc]

/-- Complete 145-row local specification table aligned 1-to-1 with `checkCoreLocalFns`. -/
@[expose] noncomputable def checkCoreLocalSpecs : List SpecEntry :=
  extSpecs ++
  rulesSpecs ++
  subCcLfkSpecs ++
  subBvpLratSpecs ++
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

theorem sat_subBvpLrat_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Sat subBvpLratSpecs :=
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

theorem has_cpc_check_sub_art {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_art" cpcCheckSubArtSpec :=
  h.has (e := ⟨"cpc_check_sub_art", [i64, i64], [i64], cpcCheckSubArtSpec, true⟩)
    (by simp [subAcCrpLiaSpecs]) cpcCheckSubArtSpec_xfree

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

end

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
