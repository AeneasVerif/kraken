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

/-!
# Unified CheckCore Rules + SubDispatch Meta-Theorems (`Cpc.CheckCore.Proofs.RulesSubMeta`)

Houses all `*_xfree` theorems, signature alignment (`checkCoreLocalSpecs_sigs`), name uniqueness
(`checkCoreLocalSpecs_nodup`), unified verification environment `checkCoreExtEnv` (`210` reused
sub-checker functions + `188` CheckCore functions = `398` verified C0 functions),
`agreesSharedSubs_checkCoreExtEnv`, and `has_cpc_*` lookup extractors outside `Spec/` to preserve
100% `[P-Spec]` purity.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.RulesArray LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.RulesArray
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Replay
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

/-! ## 2. `XFree` Meta-Theorems for Entry & Replay Contracts -/

private theorem cpcDispatchRuleModeSpec_xfree (R : BitVec 64 → RawStepRulePred) :
    (cpcDispatchRuleModeSpec R).XFree := by xfree
private theorem cpcReplayOneStepExtSpec_xfree (R : BitVec 64 → RawStepRulePred) :
    (cpcReplayOneStepExtSpec R).XFree := by xfree
private theorem cpcReplayLoopExtSpec_xfree (R : BitVec 64 → RawStepRulePred) :
    (cpcReplayLoopExtSpec R).XFree := by xfree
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

private theorem local_fns_nodup_split :
    (sharedSubCheckerFns.map Fn.name ++ checkCoreLocalSpecs.map SpecEntry.name).Nodup := by
  have hlen := congrArg (List.map Prod.fst) checkCoreLocalSpecs_sigs
  simp only [List.map_map] at hlen
  change checkCoreLocalSpecs.map SpecEntry.name = checkCoreLocalFns.map Fn.name at hlen
  have hnodupAll : (checkCoreExtFns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic checkCoreExtMod_checkAcyclic
  rwa [checkCoreExtFns_eq_append, List.map_append, ← hlen] at hnodupAll

private theorem checkCoreLocalSpecs_nodup : (checkCoreLocalSpecs.map SpecEntry.name).Nodup :=
  (List.nodup_append.mp local_fns_nodup_split).2.1

private theorem local_names_disj_shared :
    ∀ s ∈ checkCoreLocalSpecs.map SpecEntry.name, s ∉ sharedSubCheckerFns.map Fn.name :=
  fun s hs hsh => (List.nodup_append.mp local_fns_nodup_split).2.2 s hsh s hs rfl

/-- Unified verification environment for the closed 398-function `checkCoreExtMod`. -/
@[expose] noncomputable def checkCoreExtEnv : Env :=
  Env.override (sharedSubCheckerFns.map Fn.name) sharedSubEnv
    (Env.ofTable checkCoreLocalSpecs)

/-- `checkCoreExtEnv` agrees identically with `sharedSubEnv` on all 210 sub-checker functions. -/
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

private theorem mem_app_l {α : Type} {x : α} {a b : List α} (h : x ∈ a) : x ∈ a ++ b :=
  List.mem_append_left b h
private theorem mem_app_r {α : Type} {x : α} {a b : List α} (h : x ∈ b) : x ∈ a ++ b :=
  List.mem_append_right a h

theorem sat_ext_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat extSpecs :=
  fun _ he => h _ (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l
    (mem_app_l (mem_app_l he)))))))))
theorem sat_validate_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat Validate.specs :=
  sat_validate_of_ext (sat_ext_of_local h)
theorem sat_rules_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat rulesSpecs :=
  fun _ he => h _ (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l
    (mem_app_l (mem_app_r he)))))))))
theorem sat_subCcLfk_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat subCcLfkSpecs :=
  fun _ he => h _ (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l
    (mem_app_r he))))))))
theorem sat_rulesArray_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Sat rulesArraySpecs :=
  fun _ he => h _ (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l
    (mem_app_r he)))))))
theorem sat_subBvpLrat_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Sat subBvpLratSpecs :=
  fun _ he => h _ (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_r he))))))
theorem sat_subArt_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) : Γ.Sat subArtSpecs :=
  fun _ he => h _ (mem_app_l (mem_app_l (mem_app_l (mem_app_l (mem_app_r he)))))
theorem sat_subAcCrpLia_of_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk) :=
  fun _ he => h _ (mem_app_l (mem_app_l (mem_app_r he)))

-- Rules (19 extractors)
theorem has_cpc_node_pool_base {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec := sat_has_at h 1 rfl (by xfree)
theorem has_cpc_unwrap_not {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec := sat_has_at h 2 rfl (by xfree)
theorem has_cpc_bin_children {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_bin_children" cpcBinChildrenSpec := sat_has_at h 5 rfl (by xfree)
theorem has_cpc_check_tseitin {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_tseitin" cpcCheckTseitinSpec := sat_has_at h 9 rfl (by xfree)
theorem has_cpc_check_dt_quant {Γ : Env} (h : Γ.Sat rulesSpecs) :
    Γ.Has "cpc_check_dt_quant" cpcCheckDtQuantSpec := sat_has_at h 18 rfl (by xfree)

-- SubCcLfk (24 extractors)
theorem has_cpc_aux_rd32 {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec := sat_has_at h 0 rfl (by xfree)
theorem has_cpc_aux_rd64 {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec := sat_has_at h 1 rfl (by xfree)
theorem has_cpc_cert_aux_off {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec := sat_has_at h 2 rfl (by xfree)
theorem has_cpc_node_lit_base {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec := sat_has_at h 3 rfl (by xfree)
theorem has_cpc_node_lit_bound {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_node_lit_bound" cpcNodeLitBoundSpec := sat_has_at h 4 rfl (by xfree)
theorem has_cpc_sym_addr {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_sym_addr" cpcSymAddrSpec := sat_has_at h 5 rfl (by xfree)
theorem has_cpc_eq_matches {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_eq_matches" cpcEqMatchesSpec := sat_has_at h 6 rfl (by xfree)
theorem has_cpc_lit_justifies_eq {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lit_justifies_eq" cpcLitJustifiesEqSpec := sat_has_at h 7 rfl (by xfree)
theorem has_cpc_justify_eq {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_justify_eq" cpcJustifyEqSpec := sat_has_at h 8 rfl (by xfree)
theorem has_cpc_check_sub_cc {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_sub_cc" cpcCheckSubCcSpec := sat_has_at h 9 rfl (by xfree)
theorem has_cpc_lin_mul_i64 {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_mul_i64" cpcLinMulI64Spec := sat_has_at h 10 rfl (by xfree)
theorem has_cpc_lin_read_const {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_read_const" cpcLinReadConstSpec := sat_has_at h 11 rfl (by xfree)
theorem has_cpc_lin_scale_const {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_scale_const" cpcLinScaleConstSpec := sat_has_at h 12 rfl (by xfree)
theorem has_cpc_lin_const_den {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_const_den" cpcLinConstDenSpec := sat_has_at h 13 rfl (by xfree)
theorem has_cpc_lin_expr_lcm {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_expr_lcm" cpcLinExprLcmSpec := sat_has_at h 14 rfl (by xfree)
theorem has_cpc_lin_accum_expr {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_lin_accum_expr" cpcLinAccumExprSpec := sat_has_at h 15 rfl (by xfree)
theorem has_cpc_match_lfk_atom {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_match_lfk_atom" cpcMatchLfkAtomSpec := sat_has_at h 16 rfl (by xfree)
theorem has_cpc_justify_lfk_hyp {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec := sat_has_at h 17 rfl (by xfree)
theorem has_cpc_validate_vmap {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_validate_vmap" cpcValidateVmapSpec := sat_has_at h 18 rfl (by xfree)
theorem has_cpc_check_ord_edges {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_ord_edges" cpcCheckOrdEdgesSpec := sat_has_at h 19 rfl (by xfree)
theorem has_cpc_check_sub_lfk {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_sub_lfk" cpcCheckSubLfkSpec := sat_has_at h 20 rfl (by xfree)
theorem has_cpc_match_bb_path_bound {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_match_bb_path_bound" cpcMatchBbPathBoundSpec := sat_has_at h 21 rfl (by xfree)
theorem has_cpc_check_bb_leaf {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_bb_leaf" cpcCheckBbLeafSpec := sat_has_at h 22 rfl (by xfree)
theorem has_cpc_check_sub_lia_bb {Γ : Env} (h : Γ.Sat subCcLfkSpecs) :
    Γ.Has "cpc_check_sub_lia_bb" cpcCheckSubLiaBbSpec := sat_has_at h 23 rfl (by xfree)

-- SubBvpLrat (18 extractors)
theorem has_cpc_bv_read_monom {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_read_monom" cpcBvReadMonomSpec := sat_has_at h 0 rfl (by xfree)
theorem has_cpc_bv_accum_expr {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_accum_expr" cpcBvAccumExprSpec := sat_has_at h 1 rfl (by xfree)
theorem has_cpc_bv_neg_poly_acc {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_neg_poly_acc" cpcBvNegPolyAccSpec := sat_has_at h 2 rfl (by xfree)
theorem has_cpc_bv_check_poly_match {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_check_poly_match" cpcBvCheckPolyMatchSpec := sat_has_at h 3 rfl (by xfree)
theorem has_cpc_bv_check_diff_eq {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_check_diff_eq" cpcBvCheckDiffEqSpec := sat_has_at h 4 rfl (by xfree)
theorem has_cpc_bv_lit_matches_hyp {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_lit_matches_hyp" cpcBvLitMatchesHypSpec := sat_has_at h 5 rfl (by xfree)
theorem has_cpc_bv_justify_hyp {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_justify_hyp" cpcBvJustifyHypSpec := sat_has_at h 6 rfl (by xfree)
theorem has_cpc_bv_check_sop {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_check_sop" cpcBvCheckSopSpec := sat_has_at h 7 rfl (by xfree)
theorem has_cpc_bv_match_goal_lit {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_match_goal_lit" cpcBvMatchGoalLitSpec := sat_has_at h 8 rfl (by xfree)
theorem has_cpc_bv_justify_goal {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_bv_justify_goal" cpcBvJustifyGoalSpec := sat_has_at h 9 rfl (by xfree)
theorem has_cpc_check_sub_bvp {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_check_sub_bvp" cpcCheckSubBvpSpec := sat_has_at h 10 rfl (by xfree)
theorem has_cpc_lrat_is_ws {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_is_ws" cpcLratIsWsSpec := sat_has_at h 11 rfl (by xfree)
theorem has_cpc_lrat_skip_ws_comments {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec := sat_has_at h 12 rfl (by xfree)
theorem has_cpc_lrat_parse_nat {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_parse_nat" cpcLratParseNatSpec := sat_has_at h 13 rfl (by xfree)
theorem has_cpc_lrat_parse_clause {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_parse_clause" cpcLratParseClauseSpec := sat_has_at h 14 rfl (by xfree)
theorem has_cpc_lrat_lit_in_clause {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_lit_in_clause" cpcLratLitInClauseSpec := sat_has_at h 15 rfl (by xfree)
theorem has_cpc_lrat_formula_entails_cl {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_lrat_formula_entails_cl" cpcLratFormulaEntailsClSpec :=
  sat_has_at h 16 rfl (by xfree)
theorem has_cpc_check_sub_lrat {Γ : Env} (h : Γ.Sat subBvpLratSpecs) :
    Γ.Has "cpc_check_sub_lrat" cpcCheckSubLratSpec := sat_has_at h 17 rfl (by xfree)

-- SubArt (30 extractors)
theorem has_cpc_bvp_node_off {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_node_off" cpcBvpNodeOffSpec := sat_has_at h 0 rfl (by xfree)
theorem has_cpc_bvp_get_arg {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec := sat_has_at h 1 rfl (by xfree)
theorem has_cpc_bvp_match_l {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_match_l" cpcBvpMatchLSpec := sat_has_at h 2 rfl (by xfree)
theorem has_cpc_bvp_match_r {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_match_r" cpcBvpMatchRSpec := sat_has_at h 3 rfl (by xfree)
theorem has_cpc_bvp_match_un {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_match_un" cpcBvpMatchUnSpec := sat_has_at h 4 rfl (by xfree)
theorem has_cpc_bvp_match_bin {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_match_bin" cpcBvpMatchBinSpec := sat_has_at h 5 rfl (by xfree)
theorem has_cpc_bvp_check_u32_const {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_u32_const" cpcBvpCheckU32ConstSpec := sat_has_at h 6 rfl (by xfree)
theorem has_cpc_bvp_check_const_special {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_const_special" cpcBvpCheckConstSpecialSpec := sat_has_at h 7 rfl (by xfree)
theorem has_cpc_art_limb_word32 {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_art_limb_word32" cpcArtLimbWord32Spec := sat_has_at h 8 rfl (by xfree)
theorem has_cpc_bvp_check_limbs_const {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_limbs_const" cpcBvpCheckLimbsConstSpec := sat_has_at h 9 rfl (by xfree)
theorem has_cpc_bvp_check_neg {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_neg" cpcBvpCheckNegSpec := sat_has_at h 10 rfl (by xfree)
theorem has_cpc_bvp_check_ext {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_ext" cpcBvpCheckExtSpec := sat_has_at h 11 rfl (by xfree)
theorem has_cpc_bvp_check_is_zero {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_is_zero" cpcBvpCheckIsZeroSpec := sat_has_at h 12 rfl (by xfree)
theorem has_cpc_bvp_check_fold {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_fold" cpcBvpCheckFoldSpec := sat_has_at h 13 rfl (by xfree)
theorem has_cpc_bvp_check_int_proj {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_int_proj" cpcBvpCheckIntProjSpec := sat_has_at h 14 rfl (by xfree)
theorem has_cpc_bvp_check_bv_simple {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bv_simple" cpcBvpCheckBvSimpleSpec := sat_has_at h 15 rfl (by xfree)
theorem has_cpc_bvp_check_bv_ext {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bv_ext" cpcBvpCheckBvExtSpec := sat_has_at h 16 rfl (by xfree)
theorem has_cpc_bvp_check_int_slt {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_int_slt" cpcBvpCheckIntSltSpec := sat_has_at h 17 rfl (by xfree)
theorem has_cpc_bvp_check_int_cmp {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_int_cmp" cpcBvpCheckIntCmpSpec := sat_has_at h 18 rfl (by xfree)
theorem has_cpc_bvp_check_bool_core {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bool_core" cpcBvpCheckBoolCoreSpec := sat_has_at h 19 rfl (by xfree)
theorem has_cpc_bvp_check_bv_slt_node {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bv_slt_node" cpcBvpCheckBvSltNodeSpec := sat_has_at h 20 rfl (by xfree)
theorem has_cpc_bvp_check_bv_pred {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_bv_pred" cpcBvpCheckBvPredSpec := sat_has_at h 21 rfl (by xfree)
theorem has_cpc_bvp_check_sdiv_branch {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_sdiv_branch" cpcBvpCheckSdivBranchSpec := sat_has_at h 22 rfl (by xfree)
theorem has_cpc_bvp_check_smod_branch {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_smod_branch" cpcBvpCheckSmodBranchSpec := sat_has_at h 23 rfl (by xfree)
theorem has_cpc_bvp_check_signed_div_conj {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_signed_div_conj" cpcBvpCheckSignedDivConjSpec :=
  sat_has_at h 24 rfl (by xfree)
theorem has_cpc_bvp_extract_def_z {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_extract_def_z" cpcBvpExtractDefZSpec := sat_has_at h 25 rfl (by xfree)
theorem has_cpc_bvp_check_def_conj {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_check_def_conj" cpcBvpCheckDefConjSpec := sat_has_at h 26 rfl (by xfree)
theorem has_cpc_bvp_justify_conj {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bvp_justify_conj" cpcBvpJustifyConjSpec := sat_has_at h 27 rfl (by xfree)
theorem has_cpc_bv_lower_verify {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_bv_lower_verify" cpcBvLowerVerifySpec := sat_has_at h 28 rfl (by xfree)
theorem has_cpc_check_sub_art {Γ : Env} (h : Γ.Sat subArtSpecs) :
    Γ.Has "cpc_check_sub_art" cpcCheckSubArtSpec := sat_has_at h 29 rfl (by xfree)

-- SubAcCrpLia + Replay (18 extractors)
theorem has_cpc_ac_op_sort_ok {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_ac_op_sort_ok" cpcAcOpSortOkSpec := sat_has_at h 0 rfl (by xfree)
theorem has_cpc_ac_match_rpn {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_ac_match_rpn" cpcAcMatchRpnSpec := sat_has_at h 1 rfl (by xfree)
theorem has_cpc_check_sub_ac {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_ac" cpcCheckSubAcSpec := sat_has_at h 2 rfl (by xfree)
theorem has_cpc_crp_const_matches {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_crp_const_matches" cpcCrpConstMatchesSpec := sat_has_at h 3 rfl (by xfree)
theorem has_cpc_crp_match_rpn {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_crp_match_rpn" cpcCrpMatchRpnSpec := sat_has_at h 4 rfl (by xfree)
theorem has_cpc_crp_lit_matches {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_crp_lit_matches" cpcCrpLitMatchesSpec := sat_has_at h 5 rfl (by xfree)
theorem has_cpc_crp_justify_item {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec := sat_has_at h 6 rfl (by xfree)
theorem has_cpc_check_sub_crp {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_crp" cpcCheckSubCrpSpec := sat_has_at h 7 rfl (by xfree)
theorem has_cpc_match_lia_cutsat_atom {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_match_lia_cutsat_atom" cpcMatchLiaCutsatAtomSpec := sat_has_at h 8 rfl (by xfree)
theorem has_cpc_justify_lia_cutsat_hyp {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_justify_lia_cutsat_hyp" cpcJustifyLiaCutsatHypSpec := sat_has_at h 9 rfl (by xfree)
theorem has_cpc_check_sub_lia_cutsat {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_lia_cutsat" cpcCheckSubLiaCutsatSpec := sat_has_at h 10 rfl (by xfree)
theorem has_cpc_check_sub_dispatch {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_check_sub_dispatch" cpcCheckSubDispatchSpec := sat_has_at h 11 rfl (by xfree)

theorem has_cpc_dispatch_rule_mode {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_dispatch_rule" (cpcDispatchRuleModeSpec RawCheckCoreRuleOk) :=
  sat_has_at h 12 rfl (cpcDispatchRuleModeSpec_xfree RawCheckCoreRuleOk)

theorem has_cpc_replay_one_step_ext {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_replay_one_step_ext" (cpcReplayOneStepExtSpec RawCheckCoreRuleOk) :=
  sat_has_at h 13 rfl (cpcReplayOneStepExtSpec_xfree RawCheckCoreRuleOk)

theorem has_cpc_replay_loop_ext {Γ : Env} (h : Γ.Sat (subAcCrpLiaSpecs RawCheckCoreRuleOk)) :
    Γ.Has "cpc_replay_loop_ext" (cpcReplayLoopExtSpec RawCheckCoreRuleOk) :=
  sat_has_at h 14 rfl (cpcReplayLoopExtSpec_xfree RawCheckCoreRuleOk)

theorem has_cpc_is_false_node_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Has "cpc_is_false_node" cpcIsFalseNodeSpec := sat_has_at h 171 rfl cpcIsFalseNodeSpec_xfree

theorem has_cpc_replay_one_step_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Has "cpc_replay_one_step" (cpcReplayOneStepSpec RawPhase1CoreRuleOk) :=
  sat_has_at h 187 rfl (cpcReplayOneStepSpec_xfree RawPhase1CoreRuleOk)

theorem has_cpc_replay_loop_local {Γ : Env} (h : Γ.Sat checkCoreLocalSpecs) :
    Γ.Has "cpc_replay_loop" (cpcReplayLoopSpec RawPhase1CoreRuleOk) :=
  sat_has_at h 188 rfl (cpcReplayLoopSpec_xfree RawPhase1CoreRuleOk)

/-! ## 4. Pure `ParsedBVP1` Extractors & 47-Op `BitVec` Algebraic Lemmas (`<= std3`) -/

section SubArtPure

open Std.Tactic.BVDecide LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Proofs.Lib

private theorem artMkRArrayAux_get {α : Type} (f : Nat → α) :
    ∀ (n lo i : Nat), i < n → (artMkRArrayAux f lo n).get (lo + i) = f (lo + i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, lo, i, hi => by rw [Nat.lt_one_iff.mp hi]; rfl
  | n + 2, lo, 0, _ => by
    simp only [artMkRArrayAux, Lean.RArray.get, Nat.add_zero]
    have hble : Nat.ble (lo + 1) lo = false := by
      cases h : Nat.ble (lo + 1) lo
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_succ_le_self lo)
    simp [hble]
  | n + 2, lo, i + 1, hi => by
    simp only [artMkRArrayAux, Lean.RArray.get]
    have hble : Nat.ble (lo + 1) (lo + (i + 1)) = true :=
      Nat.ble_eq.mpr (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le i)) lo)
    simp only [hble]
    rw [show lo + (i + 1) = (lo + 1) + i by rw [Nat.add_assoc, Nat.add_comm 1 i]]
    exact artMkRArrayAux_get f (n + 1) (lo + 1) i (Nat.lt_of_succ_lt_succ hi)

private theorem mkArtDagAssign_get (d : DagView) (bval : (w : Nat) → Nat → BitVec w)
    (holds : Nat → Prop) {vmapBs : List UInt8} {nVars v : Nat} (hv : v < nVars) :
    (mkArtDagAssign d bval holds vmapBs nVars).get v =
      artEvalNodePacked d bval holds (auxRd32 vmapBs (4 * v)).toNat := by
  unfold mkArtDagAssign
  have h := artMkRArrayAux_get
    (fun k => artEvalNodePacked d bval holds (auxRd32 vmapBs (4 * k)).toNat) nVars 0 v hv
  rwa [Nat.zero_add] at h

private theorem u32OfBytesLE_eq_flat (b0 b1 b2 b3 : UInt8) :
    u32OfBytesLE b0 b1 b2 b3 =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  simp only [u32OfBytesLE, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

private theorem u32OfBytesLE_lt64 (b0 b1 b2 b3 : UInt8) :
    b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add b0.toNat_lt
    (Nat.mul_lt_mul_of_pos_left b1.toNat_lt (by decide)))
    (Nat.mul_lt_mul_of_pos_left b2.toNat_lt (by decide)))
    (Nat.mul_lt_mul_of_pos_left b3.toNat_lt (by decide))) (by decide)

theorem u32At_eq_auxRd32 (bs : List UInt8) (idx : Nat) :
    u32At bs idx = (auxRd32 bs (4 * idx)).toNat := by
  unfold u32At auxRd32
  rw [cpc_bv64_ofNat_lt (u32OfBytesLE_lt64 _ _ _ _), u32OfBytesLE_eq_flat]

theorem bvpEvalBv_cast {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {nid w1 w2 : Nat} {v : BitVec w1} (hw : w2 = w1) (h : BvpEvalBv nodes assign nid w1 v) :
    BvpEvalBv nodes assign nid w2 (hw ▸ v) := by
  subst hw; exact h

private theorem nodes_step_dec {bs : List UInt8} {vars : BinTree VarEntry}
    {cwords : BinTree Nat} {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid : Nat} (hnid : nid < u32At bs 3) :
    ∃ nd, nodes.get? nid = some nd ∧
      decodeNode vars cwords nodes (bvpNodeField bs nid 0) (bvpNodeField bs nid 1)
        (bvpNodeField bs nid 2) (bvpNodeField bs nid 3) (bvpNodeField bs nid 4) = some nd :=
  let ⟨nd, hg, hd, _, _⟩ := hp.nodes_step nid hnid; ⟨nd, hg, hd⟩

private theorem bvpEvalBv_var {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w slot : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opVar)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = slot)
    (hslot : slot < u32At bs 2) (hidx : u32At bs (8 + 2 * slot) = slot)
    (hvw : u32At bs (8 + 2 * slot + 1) = w) (assign : BVExpr.Assignment) :
    BvpEvalBv nodes assign nid w (BitVec.truncate w (assign.get slot).bv) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  rw [hop, hw, ha] at hdec; dsimp only [decodeNode] at hdec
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
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  rw [hop, hw, ha] at hdec; dsimp only [decodeNode] at hdec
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
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hva; obtain ⟨eb, heb, hevb⟩ := hvb
  rw [hop, hw, ha, hb] at hdec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    intro h; subst h; dsimp only [decodeNode, mkBvBin] at hdec
    simp only [opAnd, opOr, opXor, opAdd, opMul, opUdiv, opUmod, opShl, opUshr, opAshr,
      Nat.blt, Nat.beq, hea, heb, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp only [BVExpr.eval_bin, BVBinOp.eval, heva, hevb,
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
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hva
  rw [hop, hw, ha, hb] at hdec
  refine ⟨?_, ?_, ?_⟩ <;> (
    intro h; subst h; dsimp only [decodeNode, mkBvUn] at hdec
    simp only [opNot, opRotL, opRotR, Nat.blt, Nat.beq, hea, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp only [BVExpr.eval_un, BVUnOp.eval, heva]⟩)

theorem bvpEvalBv_extract {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w lo a aw : Nat}
    {va : BitVec aw} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opExtract)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = lo)
    (hb : bvpNodeField bs nid 3 = a) (hva : BvpEvalBv nodes assign a aw va) :
    BvpEvalBv nodes assign nid w (BitVec.extractLsb' lo w va) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hva
  rw [hop, hw, ha, hb] at hdec; dsimp only [decodeNode] at hdec
  simp only [opExtract, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec; subst hdec
  exact ⟨_, hget, by simp only [BVExpr.eval_extract, heva]⟩

theorem bvpEvalBv_append {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a b wa wb : Nat}
    {va : BitVec wa} {vb : BitVec wb} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opAppend)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b) (hsum : w = wa + wb)
    (hva : BvpEvalBv nodes assign a wa va) (hvb : BvpEvalBv nodes assign b wb vb) :
    BvpEvalBv nodes assign nid w (hsum ▸ (va ++ vb)) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hva; obtain ⟨eb, heb, hevb⟩ := hvb
  rw [hop, hw, ha, hb] at hdec; dsimp only [decodeNode] at hdec
  simp only [opAppend, Nat.blt, Nat.beq, hea, heb, hsum, ↓reduceDIte, Option.some.injEq] at hdec
  subst hdec; subst hsum
  exact ⟨_, hget, by simp only [BVExpr.eval_append, heva, hevb]⟩

theorem bvpEvalBv_replicate {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid w a wa k : Nat}
    {va : BitVec wa} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opReplicate)
    (hw : bvpNodeField bs nid 1 = w) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = k) (hprod : w = wa * k) (hva : BvpEvalBv nodes assign a wa va) :
    BvpEvalBv nodes assign nid w (hprod ▸ BitVec.replicate k va) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hva
  rw [hop, hw, ha, hb] at hdec; dsimp only [decodeNode] at hdec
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
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hva; obtain ⟨eb, heb, hevb⟩ := hvb
  rw [hop, hw, ha, hb] at hdec
  constructor <;> (
    intro h; subst h; unfold decodeNode mkPredBin at hdec
    simp only [opEq, opUlt, Nat.blt, Nat.beq, hea, heb, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    exact ⟨_, hget, by simp [BVLogicalExpr.eval, BVPred.eval, BVBinPred.eval, heva, hevb]⟩)

theorem bvpEvalBool_getLsbD {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a bit w : Nat}
    {va : BitVec w} {assign : BVExpr.Assignment}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opGetLsbD)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = bit) (hva : BvpEvalBv nodes assign a w va) :
    BvpEvalBool nodes assign nid (va.getLsbD bit = true) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hva
  rw [hop, hw, ha, hb] at hdec; dsimp only [decodeNode] at hdec
  simp only [opGetLsbD, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec; subst hdec
  exact ⟨_, hget, by simp [BVLogicalExpr.eval, BVPred.eval, heva]⟩

theorem bvpEvalBool_bconst {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid bit : Nat}
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opBConst)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = bit)
    (assign : BVExpr.Assignment) : (bit = 1 → BvpEvalBool nodes assign nid True) ∧
    (bit = 0 → BvpEvalBool nodes assign nid False) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  rw [hop, hw, ha] at hdec
  constructor <;> (
    intro h; subst h; dsimp only [decodeNode] at hdec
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
    {assign : BVExpr.Assignment} (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opBNot)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hpa : BvpEvalBool nodes assign a P) :
    BvpEvalBool nodes assign nid (¬ P) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hpa
  rw [hop, hw, ha] at hdec; dsimp only [decodeNode] at hdec
  simp only [opBNot, Nat.blt, Nat.beq, hea, Option.some.injEq] at hdec; subst hdec
  refine ⟨_, hget, ?_⟩
  simp only [BVLogicalExpr.eval, Bool.not_eq_true']
  cases h : ea.eval assign <;> simp [h] at heva ⊢ <;> exact heva

theorem bvpEvalBool_gate {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {nid a b op : Nat} {P Q : Prop}
    {assign : BVExpr.Assignment} (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = op)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b)
    (hpa : BvpEvalBool nodes assign a P) (hpb : BvpEvalBool nodes assign b Q) :
    (op = opGateAnd → BvpEvalBool nodes assign nid (P ∧ Q)) ∧
    (op = opGateOr  → BvpEvalBool nodes assign nid (P ∨ Q)) ∧
    (op = opGateXor → BvpEvalBool nodes assign nid (Core.smtXor P Q)) ∧
    (op = opGateBeq → BvpEvalBool nodes assign nid (P ↔ Q)) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hpa; obtain ⟨eb, heb, hevb⟩ := hpb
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
    {assign : BVExpr.Assignment} (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opIte)
    (hw : bvpNodeField bs nid 1 = 1) (ha : bvpNodeField bs nid 2 = a)
    (hb : bvpNodeField bs nid 3 = b) (hc : bvpNodeField bs nid 4 = c)
    (hpc : BvpEvalBool nodes assign a C) (hpt : BvpEvalBool nodes assign b P)
    (hpe : BvpEvalBool nodes assign c Q) :
    BvpEvalBool nodes assign nid (Core.smtIte C P Q) := by
  obtain ⟨nd, hget, hdec⟩ := nodes_step_dec hp hnid
  obtain ⟨ea, hea, heva⟩ := hpc; obtain ⟨eb, heb, hevb⟩ := hpt; obtain ⟨ec, hec, hevc⟩ := hpe
  rw [hop, hw, ha, hb, hc] at hdec; dsimp only [decodeNode] at hdec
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

private theorem bv_cast_getLsbD {m n : Nat} (h : m = n) (v : BitVec n) (j : Nat) :
    (h ▸ v).getLsbD j = v.getLsbD j := by subst h; rfl

theorem bv_neg_eq_not_add_one {w : Nat} (x : BitVec w) : ~~~x + 1#w = -x := by
  rw [BitVec.neg_eq_not_add]

theorem bv_allOnes_eq_not_zero (w : Nat) : ~~~(0#w) = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bv_intMin_eq_append {w : Nat} (hw : 1 < w) :
    have hsum : w = 1 + (w - 1) := (Nat.add_sub_cancel' (Nat.le_of_lt hw)).symm
    hsum ▸ ((1#1) ++ (0#(w - 1))) = BitVec.intMin w := by
  intro hsum
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bv_cast_getLsbD hsum _ i, BitVec.getLsbD_append, BitVec.getLsbD_intMin]
  by_cases hlt : i < w - 1
  · have hne : ¬ (i + 1 = w) := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt 1)
      (Nat.sub_add_cancel (Nat.le_of_lt hw) ▸ Nat.le_refl w))
    simp [hlt, hne]
  · have hiw : i = w - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt hi) (Nat.le_of_not_lt hlt)
    subst hiw
    simp [Nat.lt_irrefl, Nat.sub_add_cancel (Nat.le_of_lt hw), Nat.sub_self]

theorem bv_zeroExtend_eq_append {xw k : Nat} (x : BitVec xw) :
    have hsum : xw + k = k + xw := Nat.add_comm xw k
    hsum ▸ ((0#k) ++ x) = BitVec.zeroExtend (xw + k) x := by
  intro hsum
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bv_cast_getLsbD hsum _ i, BitVec.getLsbD_append, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hlt : i < xw
  · simp [hlt, hi]
  · simp only [hlt, ↓reduceIte, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))).symm

theorem bv_signExtend_eq_append {xw k : Nat} (hxw : 0 < xw) (_hk : 0 < k) (x : BitVec xw) :
    have hsum : xw + k = k + xw := Nat.add_comm xw k
    have hrep : k = 1 * k := (Nat.one_mul k).symm
    let hi : BitVec k := hrep ▸ BitVec.replicate k (BitVec.extractLsb' (xw - 1) 1 x)
    hsum ▸ (hi ++ x) = BitVec.signExtend (xw + k) x := by
  intro hsum hrep hi
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  rw [bv_cast_getLsbD hsum _ i, BitVec.getLsbD_append, BitVec.getLsbD_signExtend]
  by_cases hlt : i < xw
  · simp [hlt, hiLt]
  · simp only [hlt, ↓reduceIte, hiLt, decide_true, Bool.true_and]; dsimp only [hi]
    rw [bv_cast_getLsbD hrep _ (i - xw), BitVec.getLsbD_replicate, BitVec.getLsbD_extractLsb',
      BitVec.msb_eq_getLsbD_last]
    have hik : i - xw < k :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) (Nat.add_comm xw k ▸ hiLt)
    simp [Nat.mod_one, Nat.sub_lt hxw Nat.zero_lt_one, hik]

private theorem two_pow_eq_two_mul {w : Nat} (hw : 0 < w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  conv => lhs; rw [← Nat.sub_add_cancel hw, Nat.pow_succ, Nat.mul_comm]
private theorem two_pow_pred_lt {w : Nat} (hw : 0 < w) : 2 ^ (w - 1) < 2 ^ w :=
  Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hw Nat.zero_lt_one)
private theorem int_natCast_two_pow (k : Nat) : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) :=
  Int.natCast_pow 2 k
private theorem two_pow_int_eq_two_mul {w : Nat} (hw : 0 < w) :
    (2 ^ w : Int) = 2 * 2 ^ (w - 1) := by
  rw [← int_natCast_two_pow, two_pow_eq_two_mul hw, Int.natCast_mul, int_natCast_two_pow]; rfl
private theorem two_pow_int_pos (k : Nat) : (0 : Int) < (2 ^ k : Int) := by
  rw [← int_natCast_two_pow]; exact Int.natCast_pos.mpr (Nat.two_pow_pos k)
private theorem two_pow_int_nonneg (k : Nat) : (0 : Int) ≤ (2 ^ k : Int) :=
  Int.le_of_lt (two_pow_int_pos k)
private theorem two_mul_int (a : Int) : 2 * a = a + a := by
  rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
private theorem int_sub_add (a b c : Int) : a - (b + c) = a - b - c := by
  rw [Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]
private theorem int_sub_neg_of_lt {a b : Int} (h : a < b) : a - b < 0 := by
  have h1 := Int.sub_lt_sub_right h b; rwa [Int.sub_self] at h1
private theorem int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := Int.not_lt.mp h
private theorem int_lt_of_not_le {a b : Int} (h : ¬ a ≤ b) : b < a := Int.not_le.mp h
private theorem int_lt_of_le_of_ne {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (Int.le_iff_lt_or_eq.mp h1).elim id fun h => absurd h h2
private theorem int_neg_lt_of_lt_neg {a b : Int} (h : -a < b) : -b < a := by
  have h1 := Int.neg_lt_neg h; rwa [Int.neg_neg] at h1
private theorem int_add_nonneg_of_neg_le {a b : Int} (h : -b ≤ a) : 0 ≤ a + b := by
  have h1 := Int.add_le_add_right h b; rwa [Int.add_left_neg] at h1
private theorem int_le_sub_one_of_lt {a b : Int} (h : a < b) : a ≤ b - 1 := by
  have h1 := Int.add_le_add_right (Int.add_one_le_iff.mpr h) (-1)
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg] at h1; exact h1
private theorem int_lt_add_one (a : Int) : a < a + 1 := Int.lt_add_of_pos_right a (by decide)
private theorem sub_two_mul_int (a : Int) : a - 2 * a = -a := by
  rw [two_mul_int, int_sub_add, Int.sub_self, Int.zero_sub]
private theorem neg_add_two_mul_int (a : Int) : -a + 2 * a = a := by
  rw [two_mul_int, ← Int.add_assoc, Int.add_left_neg, Int.zero_add]

private theorem bv_toInt_ge_neg {w : Nat} (hw : 0 < w) (x : BitVec w) :
    -(2 ^ (w - 1) : Int) ≤ x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond, int_natCast_two_pow]
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp only [h, ↓reduceIte]
    exact Int.le_trans (Int.neg_nonpos_of_nonneg (two_pow_int_nonneg _)) (Int.natCast_nonneg _)
  · simp only [h, ↓reduceIte]
    have hge := Nat.le_of_mul_le_mul_left (two_pow_eq_two_mul hw ▸ Nat.le_of_not_lt h) (by decide)
    have hgeI : (2 ^ (w - 1) : Int) ≤ (x.toNat : Int) :=
      int_natCast_two_pow _ ▸ Int.ofNat_le.mpr hge
    have heq : -(2 ^ (w - 1) : Int) = (2 ^ (w - 1) : Int) - 2 ^ w := by
      rw [two_pow_int_eq_two_mul hw, sub_two_mul_int]
    exact heq ▸ Int.sub_le_sub_right hgeI _

private theorem bv_toInt_lt_pos {w : Nat} (hw : 0 < w) (x : BitVec w) : x.toInt < 2 ^ (w - 1) := by
  rw [BitVec.toInt_eq_toNat_cond, int_natCast_two_pow]
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp only [h, ↓reduceIte]
    exact int_natCast_two_pow _ ▸ Int.ofNat_lt.mpr
      (Nat.lt_of_mul_lt_mul_left (two_pow_eq_two_mul hw ▸ h))
  · simp only [h, ↓reduceIte]
    exact Int.lt_trans (int_sub_neg_of_lt (int_natCast_two_pow _ ▸ Int.ofNat_lt.mpr x.isLt))
      (two_pow_int_pos _)

theorem bv_is_zero_bv1 {w : Nat} (hw : 0 < w) (x : BitVec w) :
    ~~~(BitVec.extractLsb' (w - 1) 1 (x ||| (-x))) = BitVec.ofBool (x == 0#w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [Nat.lt_one_iff.mp hi]
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_ofBool, Nat.add_zero, Nat.zero_lt_one, decide_true, Bool.true_and]
  by_cases hx : x = 0#w
  · subst hx; simp [BitVec.neg_zero]
  · simp only [beq_eq_false_iff_ne.mpr hx]
    have hmsb : x.getLsbD (w - 1) = true ∨ (-x).getLsbD (w - 1) = true := by
      have hne : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq (by simpa using h0))
      by_cases h1 : x.getLsbD (w - 1) = true
      · exact Or.inl h1
      · right; have hbit : x.getLsbD (w - 1) = false := Bool.eq_false_iff.mpr h1
        rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide] at hbit
        have hlt := Nat.lt_of_not_le (of_decide_eq_false hbit)
        have hneg : (-x).toNat = 2 ^ w - x.toNat := by
          rw [BitVec.toNat_neg,
            Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) (Nat.pos_of_ne_zero hne))]
        rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, hneg]
        exact decide_eq_true (Nat.le_sub_of_add_le (by
          rw [two_pow_eq_two_mul hw, Nat.two_mul]; exact Nat.add_le_add_left (Nat.le_of_lt hlt) _))
    rcases hmsb with h1 | h1 <;> simp [h1]

theorem bv_smtUDiv_eq_or_mask {w : Nat} (_hw : 0 < w) (x y : BitVec w) :
    have hrep : w = 1 * w := (Nat.one_mul w).symm
    (x / y) ||| (hrep ▸ BitVec.replicate w (BitVec.ofBool (y == 0#w))) = BitVec.smtUDiv x y := by
  intro hrep; unfold BitVec.smtUDiv; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, bv_cast_getLsbD hrep _ i, BitVec.getLsbD_replicate]
  by_cases hy : y = 0#w
  · subst hy; simp [hi, Nat.mod_one]
  · simp [hy, hi, Nat.mod_one, beq_eq_false_iff_ne.mpr hy]

theorem bv_comp_eq_is_zero_xor {w : Nat} (x y : BitVec w) :
    BitVec.ofBool ((x ^^^ y) == 0#w) = BitVec.ofBool (x == y) := by
  congr 1; by_cases h : x = y
  · subst h; simp
  · simp [beq_eq_false_iff_ne.mpr h,
      beq_eq_false_iff_ne.mpr fun hz => h (BitVec.xor_eq_zero_iff.mp hz)]

private theorem bv_xor_intMin_eq_add {w : Nat} (hw : 0 < w) (z : BitVec w) :
    z ^^^ BitVec.intMin w = z + BitVec.intMin w := by
  have hcase0 (u : BitVec w) (hu : u.getLsbD (w - 1) = false) :
      u ^^^ BitVec.intMin w = u + BitVec.intMin w := by
    have hand : u &&& BitVec.intMin w = 0#w := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_intMin, BitVec.getLsbD_zero]
      by_cases htop : i + 1 = w
      · rw [show i = w - 1 by rw [← htop]; exact (Nat.add_sub_cancel i 1).symm, hu]; rfl
      · simp [htop]
    have hxo : u ^^^ BitVec.intMin w = u ||| BitVec.intMin w := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hbi := congrArg (fun v => v.getLsbD i) hand
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbi
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_or]
      cases h1 : u.getLsbD i <;> cases h2 : (BitVec.intMin w).getLsbD i <;> simp [h1, h2] at hbi ⊢
    rw [hxo, BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  by_cases h : z.getLsbD (w - 1) = false
  · exact hcase0 z h
  · have h1 : (z ^^^ BitVec.intMin w).getLsbD (w - 1) = false := by
      have hz : z.getLsbD (w - 1) = true := by
        cases hzb : z.getLsbD (w - 1) with | false => exact absurd hzb h | true => rfl
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_intMin, Nat.sub_add_cancel hw, hz, decide_eq_true rfl]
      rfl
    have heq := hcase0 (z ^^^ BitVec.intMin w) h1
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at heq
    have h2m : BitVec.intMin w + BitVec.intMin w = 0#w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_intMin, Nat.mod_eq_of_lt (two_pow_pred_lt hw),
        ← Nat.two_mul, ← two_pow_eq_two_mul hw, Nat.mod_self, BitVec.toNat_zero]
    rw [← BitVec.add_zero (z ^^^ BitVec.intMin w), ← h2m, ← BitVec.add_assoc, ← heq]

private theorem bv_slt_eq_ult_xor_intMin {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.slt y = (x ^^^ BitVec.intMin w).ult (y ^^^ BitVec.intMin w) := by
  have htop : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_intMin, Nat.mod_eq_of_lt (two_pow_pred_lt hw)]
  have hflip (z : BitVec w) : ((z ^^^ BitVec.intMin w).toNat : Int) = z.toInt + 2 ^ (w - 1) := by
    rw [bv_xor_intMin_eq_add hw, BitVec.toNat_add, htop, BitVec.toInt_eq_toNat_cond,
      int_natCast_two_pow]
    by_cases hlt : 2 * z.toNat < 2 ^ w
    · simp only [hlt, ↓reduceIte]
      have hz' := Nat.lt_of_mul_lt_mul_left (two_pow_eq_two_mul hw ▸ hlt)
      rw [Nat.mod_eq_of_lt (by
        rw [two_pow_eq_two_mul hw, Nat.two_mul]; exact Nat.add_lt_add_right hz' _),
        Int.natCast_add, int_natCast_two_pow]
    · simp only [hlt, ↓reduceIte]
      have hzGe :=
        Nat.le_of_mul_le_mul_left (two_pow_eq_two_mul hw ▸ Nat.le_of_not_lt hlt) (by decide)
      have hrew : z.toNat + 2 ^ (w - 1) = 2 ^ w + (z.toNat - 2 ^ (w - 1)) := by
        rw [two_pow_eq_two_mul hw, Nat.two_mul, Nat.add_assoc,
          Nat.add_comm (2 ^ (w - 1)), Nat.add_sub_cancel' hzGe]
      rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) z.isLt),
        Int.ofNat_sub hzGe, int_natCast_two_pow, two_pow_int_eq_two_mul hw,
        two_mul_int, int_sub_add, Int.sub_add_cancel]
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, BitVec.ult_iff_toNat_lt, ← Int.ofNat_lt, hflip x, hflip y]
  exact ⟨fun h => Int.add_lt_add_right h _, fun h => Int.lt_of_add_lt_add_right h⟩

theorem bv_negOverflow_eq_intMin {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.negOverflow = (x == BitVec.intMin w) := by
  unfold BitVec.negOverflow
  have him : (BitVec.intMin w).toInt = -(2 ^ (w - 1) : Int) := by
    rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (two_pow_pred_lt hw)]; simp
  rw [← him]; by_cases h : x = BitVec.intMin w
  · subst h; simp
  · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr fun he => h (BitVec.eq_of_toInt_eq he)]

theorem bv_uaddOverflow_eq_ult {w : Nat} (x y : BitVec w) :
    x.uaddOverflow y = (x + y).ult x := by
  apply Bool.eq_iff_iff.mpr; unfold BitVec.uaddOverflow
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add, decide_eq_true_iff]
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]
    exact ⟨fun hge => absurd h (Nat.not_lt.mpr hge),
      fun hlt => absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))⟩
  · have hge := Nat.le_of_not_lt h
    have hlt2 : x.toNat + y.toNat - 2 ^ w < x.toNat :=
      Nat.sub_lt_left_of_lt_add hge (Nat.add_comm (2 ^ w) x.toNat ▸ Nat.add_lt_add_left y.isLt _)
    have hm : (x.toNat + y.toNat) % 2 ^ w = x.toNat + y.toNat - 2 ^ w := by
      conv => lhs; rw [← Nat.add_sub_cancel' hge]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_trans hlt2 x.isLt)]
    rw [hm]; exact ⟨fun _ => hlt2, fun _ => hge⟩

theorem bv_usubOverflow_eq_ult {w : Nat} (x y : BitVec w) : x.usubOverflow y = x.ult y := by
  apply Bool.eq_iff_iff.mpr; unfold BitVec.usubOverflow
  rw [BitVec.ult_iff_toNat_lt, decide_eq_true_iff]

private theorem bv_msb_iff_toInt_neg {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.getLsbD (w - 1) = true ↔ x.toInt < 0 := by
  rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond,
    int_natCast_two_pow]
  by_cases h : 2 * x.toNat < 2 ^ w
  · have hnot := Nat.not_le.mpr (Nat.lt_of_mul_lt_mul_left (two_pow_eq_two_mul hw ▸ h))
    simp only [h, hnot, ↓reduceIte, decide_false, Bool.false_eq_true]
    exact ⟨False.elim, fun hlt => Int.not_le.mpr hlt (Int.natCast_nonneg _)⟩
  · have hge := Nat.le_of_mul_le_mul_left (two_pow_eq_two_mul hw ▸ Nat.le_of_not_lt h) (by decide)
    simp only [h, hge, ↓reduceIte, decide_true, true_iff]
    exact int_sub_neg_of_lt (int_natCast_two_pow _ ▸ Int.ofNat_lt.mpr x.isLt)

private theorem bmod_two_pow_eq {w : Nat} (hw : 0 < w) {a : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ a) (hhi : a < 2 ^ (w - 1)) : a.bmod (2 ^ w) = a := by
  refine Int.bmod_eq_of_le_mul_two ?_ ?_
  · rw [int_natCast_two_pow, two_pow_int_eq_two_mul hw, ← Int.mul_neg, Int.mul_comm a 2]
    exact Int.mul_le_mul_of_nonneg_left hlo (by decide)
  · rw [int_natCast_two_pow, two_pow_int_eq_two_mul hw, Int.mul_comm a 2]
    exact Int.mul_lt_mul_of_pos_left hhi (by decide)

private theorem bmod_add_two_pow {w : Nat} (a k : Int) :
    (a + k * (2 ^ w : Nat)).bmod (2 ^ w) = a.bmod (2 ^ w) := by
  simp only [Int.bmod_def, Int.add_mul_emod_self_right]

private theorem bmod_two_pow_3way {w : Nat} (hw : 0 < w) {a : Int}
    (hlo : -(2 ^ w : Int) ≤ a) (hhi : a < (2 ^ w : Int)) :
    a.bmod (2 ^ w) = if 2 ^ (w - 1) ≤ a then a - 2 ^ w
      else if a < -(2 ^ (w - 1) : Int) then a + 2 ^ w else a := by
  by_cases h1 : 2 ^ (w - 1) ≤ a
  · simp only [h1, ↓reduceIte]
    have hs := bmod_add_two_pow (w := w) a (-1)
    rw [int_natCast_two_pow, Int.neg_mul, Int.one_mul, ← Int.sub_eq_add_neg] at hs; rw [← hs]
    have heq : -(2 ^ (w - 1) : Int) = (2 ^ (w - 1) : Int) - 2 ^ w := by
      rw [two_pow_int_eq_two_mul hw, sub_two_mul_int]
    exact bmod_two_pow_eq hw (heq ▸ Int.sub_le_sub_right h1 _)
      (Int.lt_trans (int_sub_neg_of_lt hhi) (two_pow_int_pos _))
  · simp only [h1, ↓reduceIte]; by_cases h2 : a < -(2 ^ (w - 1) : Int)
    · simp only [h2, ↓reduceIte]
      have hs := bmod_add_two_pow (w := w) a 1
      rw [int_natCast_two_pow, Int.one_mul] at hs; rw [← hs]
      have heq : -(2 ^ (w - 1) : Int) + 2 ^ w = 2 ^ (w - 1) := by
        rw [two_pow_int_eq_two_mul hw, neg_add_two_mul_int]
      exact bmod_two_pow_eq hw
        (Int.le_trans (Int.neg_nonpos_of_nonneg (two_pow_int_nonneg _))
          (int_add_nonneg_of_neg_le hlo))
        (heq ▸ Int.add_lt_add_right h2 _)
    · simp only [h2, ↓reduceIte]
      exact bmod_two_pow_eq hw (int_le_of_not_lt h2) (int_lt_of_not_le h1)

private theorem int_ovf_msb_aux {M a r : Int} (hM : 0 < M)
    (hlo : -2 * M ≤ a) (hhi : a < 2 * M)
    (hr : r = if M ≤ a then a - 2 * M else if a < -M then a + 2 * M else a) :
    (0 ≤ a → ((decide (a ≥ M) || decide (a < -M)) = decide (r < 0))) ∧
    (a < 0 → ((decide (a ≥ M) || decide (a < -M)) = !decide (r < 0))) := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hnot := Int.not_lt.mpr (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.le_of_lt hM)) ha)
    by_cases hge : M ≤ a
    · simp only [ge_iff_le, hge, hnot, decide_true, decide_false, Bool.or_false, hr, ↓reduceIte]
      exact (decide_eq_true (int_sub_neg_of_lt hhi)).symm
    · simp only [ge_iff_le, hge, hnot, decide_false, Bool.or_false, hr, ↓reduceIte]
      exact (decide_eq_false (Int.not_lt.mpr ha)).symm
  · have hnot := Int.not_le.mpr (Int.lt_trans ha hM)
    by_cases hlt : a < -M
    · simp only [ge_iff_le, hnot, hlt, decide_false, decide_true, Bool.false_or, hr, ↓reduceIte]
      rw [decide_eq_false (Int.not_lt.mpr (int_add_nonneg_of_neg_le (Int.neg_mul 2 M ▸ hlo)))]; rfl
    · simp only [ge_iff_le, hnot, hlt, decide_false, Bool.false_or, hr, ↓reduceIte,
        decide_eq_true ha, Bool.not_true]

private theorem bv_msb_eq_decide_neg {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.getLsbD (w - 1) = decide (x.toInt < 0) :=
  Bool.eq_iff_iff.mpr ((bv_msb_iff_toInt_neg hw x).trans decide_eq_true_iff.symm)

theorem bv_saddOverflow_eq_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.saddOverflow y =
      ((x.getLsbD (w - 1) == y.getLsbD (w - 1)) &&
       (x.getLsbD (w - 1) ^^ (x + y).getLsbD (w - 1))) := by
  unfold BitVec.saddOverflow; have hpow := two_pow_int_eq_two_mul hw
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have hlo : -(2 ^ w : Int) ≤ x.toInt + y.toInt := by
    rw [hpow, two_mul_int, Int.neg_add]; exact Int.add_le_add hx0 hy0
  have hhi : x.toInt + y.toInt < 2 ^ w := by rw [hpow, two_mul_int]; exact Int.add_lt_add hx1 hy1
  have hr : (x + y).toInt =
      if 2 ^ (w - 1) ≤ x.toInt + y.toInt then x.toInt + y.toInt - 2 * 2 ^ (w - 1)
      else if x.toInt + y.toInt < -(2 ^ (w - 1) : Int) then x.toInt + y.toInt + 2 * 2 ^ (w - 1)
      else x.toInt + y.toInt := by rw [BitVec.toInt_add, bmod_two_pow_3way hw hlo hhi, hpow]
  have haux := int_ovf_msb_aux (two_pow_int_pos (w - 1))
    (by rwa [Int.neg_mul, ← hpow]) (by rwa [← hpow]) hr
  rw [bv_msb_eq_decide_neg hw x, bv_msb_eq_decide_neg hw y, bv_msb_eq_decide_neg hw (x + y)]
  by_cases hxn : x.toInt < 0 <;> by_cases hyn : y.toInt < 0
  · simp only [hxn, hyn, decide_true, beq_self_eq_true, Bool.true_and, Bool.true_bne]
    exact haux.2 (Int.add_neg hxn hyn)
  · have h1 : ¬ (x.toInt + y.toInt ≥ 2 ^ (w - 1)) := Int.not_le.mpr (Int.lt_of_lt_of_le
      (Int.add_lt_add_right hxn _) (by rw [Int.zero_add]; exact Int.le_of_lt hy1))
    have h2 := Int.not_lt.mpr (Int.le_trans hx0 (Int.le_add_of_nonneg_right (int_le_of_not_lt hyn)))
    simp [hxn, hyn, h1, h2]
  · have h1 : ¬ (x.toInt + y.toInt ≥ 2 ^ (w - 1)) := Int.not_le.mpr (Int.lt_of_lt_of_le
      (Int.add_lt_add_left hyn _) (by rw [Int.add_zero]; exact Int.le_of_lt hx1))
    have h2 := Int.not_lt.mpr (Int.le_trans hy0 (Int.le_add_of_nonneg_left (int_le_of_not_lt hxn)))
    simp [hxn, hyn, h1, h2]
  · simp only [hxn, hyn, decide_false, beq_self_eq_true, Bool.true_and, Bool.false_bne]
    exact haux.1 (Int.add_nonneg (int_le_of_not_lt hxn) (int_le_of_not_lt hyn))

theorem bv_ssubOverflow_eq_msb {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.ssubOverflow y =
      ((x.getLsbD (w - 1) ^^ y.getLsbD (w - 1)) &&
       (x.getLsbD (w - 1) ^^ (x - y).getLsbD (w - 1))) := by
  unfold BitVec.ssubOverflow; have hpow := two_pow_int_eq_two_mul hw
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have hlo : -(2 ^ w : Int) ≤ x.toInt - y.toInt := by
    rw [hpow, two_mul_int, Int.neg_add, Int.sub_eq_add_neg]
    exact Int.add_le_add hx0 (Int.le_of_lt (Int.neg_lt_neg hy1))
  have hhi : x.toInt - y.toInt < 2 ^ w := by
    rw [hpow, two_mul_int, Int.sub_eq_add_neg]
    exact Int.add_lt_add_of_lt_of_le hx1 (Int.neg_le_of_neg_le hy0)
  have hr : (x - y).toInt =
      if 2 ^ (w - 1) ≤ x.toInt - y.toInt then x.toInt - y.toInt - 2 * 2 ^ (w - 1)
      else if x.toInt - y.toInt < -(2 ^ (w - 1) : Int) then x.toInt - y.toInt + 2 * 2 ^ (w - 1)
      else x.toInt - y.toInt := by rw [BitVec.toInt_sub, bmod_two_pow_3way hw hlo hhi, hpow]
  have haux := int_ovf_msb_aux (two_pow_int_pos (w - 1))
    (by rwa [Int.neg_mul, ← hpow]) (by rwa [← hpow]) hr
  rw [bv_msb_eq_decide_neg hw x, bv_msb_eq_decide_neg hw y, bv_msb_eq_decide_neg hw (x - y)]
  by_cases hxn : x.toInt < 0 <;> by_cases hyn : y.toInt < 0
  · have h1 : ¬ (x.toInt - y.toInt ≥ 2 ^ (w - 1)) := Int.not_le.mpr (by
      rw [Int.sub_eq_add_neg]; exact Int.lt_of_lt_of_le (Int.add_lt_add_right hxn _)
        (by rw [Int.zero_add]; exact Int.neg_le_of_neg_le hy0))
    have h2 : ¬ (x.toInt - y.toInt < -(2 ^ (w - 1) : Int)) := Int.not_lt.mpr (by
      rw [Int.sub_eq_add_neg]
      exact Int.le_trans hx0 (Int.le_add_of_nonneg_right (Int.le_of_lt (Int.neg_pos_of_neg hyn))))
    simp [hxn, hyn, h1, h2]
  · simp only [hxn, hyn, decide_true, decide_false, Bool.bne_false, Bool.true_and, Bool.true_bne]
    exact haux.2 (int_sub_neg_of_lt (Int.lt_of_lt_of_le hxn (int_le_of_not_lt hyn)))
  · simp only [hxn, hyn, decide_false, decide_true, Bool.false_bne, Bool.true_and]
    exact haux.1 (Int.sub_nonneg.mpr (Int.le_of_lt (Int.lt_of_lt_of_le hyn (int_le_of_not_lt hxn))))
  · have h1 := Int.not_le.mpr (Int.lt_of_le_of_lt (Int.sub_le_self _ (int_le_of_not_lt hyn)) hx1)
    have h2 : ¬ (x.toInt - y.toInt < -(2 ^ (w - 1) : Int)) := Int.not_lt.mpr (by
      rw [Int.sub_eq_add_neg]
      exact Int.le_trans (Int.le_of_lt (Int.neg_lt_neg hy1))
        (Int.le_add_of_nonneg_left (int_le_of_not_lt hxn)))
    simp [hxn, hyn, h1, h2]

theorem bv_umulOverflow_eq_hi {w : Nat} (x y : BitVec w) :
    x.umulOverflow y =
      !(BitVec.extractLsb' w w
          (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) == 0#w) := by
  unfold BitVec.umulOverflow; have hx := x.isLt; have hy := y.isLt
  have hpowLe : 2 ^ w ≤ 2 ^ (w + w) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right w w)
  have hprod : (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y).toNat =
      x.toNat * y.toNat := by
    change (BitVec.setWidth (w + w) x * BitVec.setWidth (w + w) y).toNat = _
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hpowLe),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy hpowLe)]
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
        (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) ≠ 0#w := fun h0 => by
      have h0n := congrArg BitVec.toNat h0; rw [hhi, BitVec.toNat_zero] at h0n
      exact Nat.ne_of_gt (Nat.div_pos hov (Nat.two_pow_pos w)) h0n
    simp [beq_eq_false_iff_ne.mpr hne]
  · simp only [hov, decide_false]
    have heq : BitVec.extractLsb' w w
        (BitVec.zeroExtend (w + w) x * BitVec.zeroExtend (w + w) y) = 0#w :=
      BitVec.eq_of_toNat_eq (by
        rw [hhi, BitVec.toNat_zero]; exact Nat.div_eq_of_lt (Nat.lt_of_not_le hov))
    simp [heq]

private theorem int_natAbs_le_of_bounds {a : Int} {n : Nat}
    (hlo : -(n : Int) ≤ a) (hhi : a < (n : Int)) : a.natAbs ≤ n := by
  by_cases h : 0 ≤ a
  · exact Int.ofNat_le.mp (by rw [Int.natAbs_of_nonneg h]; exact Int.le_of_lt hhi)
  · exact Int.ofNat_le.mp (by
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge h))]
      exact Int.neg_le_of_neg_le hlo)

private theorem int_bounds_of_natAbs_lt {a : Int} {n : Nat} (h : a.natAbs < n) :
    -(n : Int) ≤ a ∧ a < (n : Int) := by
  by_cases h0 : 0 ≤ a
  · exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)) h0,
      by rw [← Int.natAbs_of_nonneg h0]; exact Int.ofNat_lt.mpr h⟩
  · have hneg := Int.le_of_lt (Int.lt_of_not_ge h0)
    have hlt : -a < n := by rw [← Int.ofNat_natAbs_of_nonpos hneg]; exact Int.ofNat_lt.mpr h
    exact ⟨Int.le_of_lt (int_neg_lt_of_lt_neg hlt),
      Int.lt_of_le_of_lt hneg (Int.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) h))⟩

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
  have hwLe : w ≤ w + w := Nat.le_add_right w w
  have hwm1 : w - 1 < w := Nat.sub_lt hw Nat.zero_lt_one
  have hp_toInt : p.toInt = x.toInt * y.toInt := by
    have hxa : x.toInt.natAbs ≤ 2 ^ (w - 1) := int_natAbs_le_of_bounds
      (int_natCast_two_pow _ ▸ bv_toInt_ge_neg hw x) (int_natCast_two_pow _ ▸ bv_toInt_lt_pos hw x)
    have hya : y.toInt.natAbs ≤ 2 ^ (w - 1) := int_natAbs_le_of_bounds
      (int_natCast_two_pow _ ▸ bv_toInt_ge_neg hw y) (int_natCast_two_pow _ ▸ bv_toInt_lt_pos hw y)
    have hpow2 : 2 ^ (w + w - 1) = 2 ^ (w - 1) * 2 ^ w := by
      rw [Nat.add_sub_assoc hw, Nat.add_comm, Nat.pow_add]
    have hprod_lt : (x.toInt * y.toInt).natAbs < 2 ^ (w + w - 1) :=
      Nat.lt_of_le_of_lt (Int.natAbs_mul x.toInt y.toInt ▸ Nat.mul_le_mul hxa hya)
        (hpow2 ▸ Nat.mul_lt_mul_of_pos_left (two_pow_pred_lt hw) (Nat.two_pow_pos _))
    obtain ⟨hlo, hhi⟩ := int_bounds_of_natAbs_lt hprod_lt; rw [int_natCast_two_pow] at hlo hhi
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le hwLe, BitVec.toInt_signExtend_of_le hwLe]
    exact bmod_two_pow_eq (w := w + w) (Nat.add_pos_left hw w) hlo hhi
  have hlo_eq : BitVec.signExtend (w + w) (BitVec.extractLsb' 0 w p) = p ↔
      BitVec.extractLsb' w w p = hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p) := by
    refine ⟨fun hse => BitVec.eq_of_getLsbD_eq fun j hj => ?_,
      fun hhi => BitVec.eq_of_getLsbD_eq fun j hj => ?_⟩
    · rw [BitVec.getLsbD_extractLsb', bv_cast_getLsbD hrep _ j, BitVec.getLsbD_replicate,
        BitVec.getLsbD_extractLsb']
      have := congrArg (fun v => v.getLsbD (w + j)) hse
      rw [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last] at this
      simp only [Nat.add_lt_add_left hj w, decide_true, Bool.true_and,
        Nat.not_lt.mpr (Nat.le_add_right w j), ↓reduceIte, BitVec.getLsbD_extractLsb',
        Nat.zero_add, hwm1] at this
      simp only [hj, Nat.one_mul w ▸ hj, Nat.mod_one, Nat.zero_lt_one, decide_true, Bool.true_and,
        Nat.add_zero]; exact this.symm
    · rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last,
        BitVec.getLsbD_extractLsb']
      by_cases hlt : j < w
      · simp [hj, hlt]
      · have hge := Nat.le_of_not_lt hlt; have hsubLt := Nat.sub_lt_left_of_lt_add hge hj
        have := congrArg (fun v => v.getLsbD (j - w)) hhi
        rw [BitVec.getLsbD_extractLsb', bv_cast_getLsbD hrep _ (j - w), BitVec.getLsbD_replicate,
          BitVec.getLsbD_extractLsb'] at this
        simp only [hsubLt, ← hrep, decide_true, Bool.true_and, Nat.mod_one,
          Nat.add_sub_cancel' hge, Nat.add_zero, Nat.zero_lt_one] at this
        simp only [hj, hlt, ↓reduceIte, decide_true, Bool.true_and, hwm1, Nat.zero_add]
        exact this.symm
  have hrange : (-(2 ^ (w - 1) : Int) ≤ p.toInt ∧ p.toInt < 2 ^ (w - 1)) ↔
      BitVec.signExtend (w + w) (BitVec.extractLsb' 0 w p) = p := by
    refine ⟨fun ⟨hlo, hhi⟩ => BitVec.eq_of_toInt_eq ?_, fun hse => by
      rw [← hse, BitVec.toInt_signExtend_of_le hwLe]
      exact ⟨bv_toInt_ge_neg hw _, bv_toInt_lt_pos hw _⟩⟩
    rw [BitVec.toInt_signExtend_of_le hwLe, BitVec.toInt_extractLsb', Nat.shiftRight_zero]
    have hmod : (p.toNat : Int).bmod (2 ^ w) = p.toInt.bmod (2 ^ w) := by
      rw [BitVec.toInt_eq_toNat_cond]; by_cases h2 : 2 * p.toNat < 2 ^ (w + w)
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        have h2p : ((2 ^ (w + w) : Nat) : Int) = (2 ^ w : Int) * ((2 ^ w : Nat) : Int) := by
          rw [Nat.pow_add, Int.natCast_mul, int_natCast_two_pow]
        have hs := bmod_add_two_pow (w := w) (p.toNat : Int) (-(2 ^ w : Int))
        rw [Int.neg_mul, ← h2p, ← Int.sub_eq_add_neg] at hs; exact hs.symm
    rw [hmod]; exact bmod_two_pow_eq hw hlo hhi
  rw [← hp_toInt]
  change (decide (p.toInt ≥ 2 ^ (w - 1)) || decide (p.toInt < -2 ^ (w - 1))) =
    !(BitVec.extractLsb' w w p == hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p))
  by_cases h : BitVec.extractLsb' w w p =
      hrep ▸ BitVec.replicate w (BitVec.extractLsb' (w - 1) 1 p)
  · have ⟨hlo, hhi⟩ := hrange.mpr (hlo_eq.mpr h)
    rw [beq_iff_eq.mpr h, Bool.not_true]; simp [Int.not_le.mpr hhi, Int.not_lt.mpr hlo]
  · have hnot := fun hr => h (hlo_eq.mp (hrange.mp hr))
    rw [beq_eq_false_iff_ne.mpr h, Bool.not_false]; simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hhi : 2 ^ (w - 1) ≤ p.toInt
    · exact Or.inl hhi
    · exact Or.inr (Int.lt_of_not_ge fun hlo => hnot ⟨hlo, Int.lt_of_not_ge hhi⟩)

theorem bv_sdivOverflow_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    x.sdivOverflow y = (x == BitVec.intMin w && y == BitVec.allOnes w) := by
  unfold BitVec.sdivOverflow
  have hx0 := bv_toInt_ge_neg hw x; have hx1 := bv_toInt_lt_pos hw x
  have hy0 := bv_toInt_ge_neg hw y; have hy1 := bv_toInt_lt_pos hw y
  have him : (BitVec.intMin w).toInt = -(2 ^ (w - 1) : Int) := by
    rw [BitVec.toInt_intMin, Nat.mod_eq_of_lt (two_pow_pred_lt hw)]; simp
  have hao : (BitVec.allOnes w).toInt = -1 := by rw [BitVec.toInt_allOnes]; simp [hw]
  by_cases hxy : x = BitVec.intMin w ∧ y = BitVec.allOnes w
  · rcases hxy with ⟨rfl, rfl⟩
    rw [him, hao, show (-(2 ^ (w - 1) : Int)) / (-1 : Int) = 2 ^ (w - 1) by
      rw [Int.ediv_neg, Int.ediv_one, Int.neg_neg]]; simp
  · have hfalse : (x == BitVec.intMin w && y == BitVec.allOnes w) = false := by
      by_cases h1 : x = BitVec.intMin w
      · simp [h1, beq_eq_false_iff_ne.mpr fun h2 => hxy ⟨h1, h2⟩]
      · simp [beq_eq_false_iff_ne.mpr h1]
    rw [hfalse]
    have hbounds : -(2 ^ (w - 1) : Int) ≤ x.toInt / y.toInt ∧ x.toInt / y.toInt < 2 ^ (w - 1) := by
      by_cases hyz : y.toInt = 0
      · rw [hyz, Int.ediv_zero]
        exact ⟨Int.neg_nonpos_of_nonneg (two_pow_int_nonneg _), two_pow_int_pos _⟩
      · by_cases hy1' : y.toInt = 1
        · rw [hy1', Int.ediv_one]; exact ⟨hx0, hx1⟩
        · by_cases hym1 : y.toInt = -1
          · have hxne : x.toInt ≠ -(2 ^ (w - 1) : Int) := fun heq => hxy
              ⟨BitVec.eq_of_toInt_eq (by rw [heq, him]), BitVec.eq_of_toInt_eq (by rw [hym1, hao])⟩
            rw [hym1, Int.ediv_neg, Int.ediv_one]
            exact ⟨Int.le_of_lt (Int.neg_lt_neg hx1),
              Int.neg_lt_of_neg_lt (int_lt_of_le_of_ne hx0 (Ne.symm hxne))⟩
          · have hw2 : 2 ≤ w := by
              by_cases hw1 : w = 1
              · generalize hyI : y.toInt = yi at hy0 hy1 hyz hy1' hym1
                rw [hw1] at hy0 hy1; simp only [Nat.sub_self, Int.pow_zero] at hy0 hy1
                have hlt0 := int_lt_of_le_of_ne (int_le_sub_one_of_lt hy1) hyz
                exact absurd (Int.le_antisymm (int_le_sub_one_of_lt hlt0) hy0) hym1
              · exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hw (Ne.symm hw1))
            have h2w : (2 : Int) ≤ 2 ^ (w - 1) := int_natCast_two_pow _ ▸ Int.ofNat_le.mpr
              (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_sub_of_add_le (b := 1) hw2))
            have hge2 (b : Int) (hb : 2 ≤ b) :
                -(2 ^ (w - 1) : Int) < x.toInt / b ∧ x.toInt / b < 2 ^ (w - 1) := by
              have hbPos : 0 < b := Int.lt_of_lt_of_le (by decide) hb
              have hlo : (-(2 ^ (w - 1) : Int) + 1) * b ≤ x.toInt := by
                have hmul := Int.mul_le_mul_of_nonneg_left hb
                  (Int.sub_nonneg.mpr (Int.le_trans (by decide : (1 : Int) ≤ 2) h2w))
                have h2m : (2 ^ (w - 1) : Int) ≤ ((2 ^ (w - 1) : Int) - 1) * 2 := by
                  rw [Int.sub_mul, Int.one_mul, Int.mul_comm, two_mul_int, Int.add_sub_assoc]
                  exact Int.le_add_of_nonneg_right (Int.sub_nonneg.mpr h2w)
                rw [show (-(2 ^ (w - 1) : Int) + 1) * b = -(((2 ^ (w - 1) : Int) - 1) * b) by
                  rw [← Int.neg_mul, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm]]
                exact Int.le_trans (Int.neg_le_neg (Int.le_trans h2m hmul)) hx0
              have hhi : x.toInt < (2 ^ (w - 1) : Int) * b := Int.lt_of_lt_of_le hx1 (by
                have h1 := Int.mul_le_mul_of_nonneg_left
                  (Int.le_trans (by decide : (1 : Int) ≤ 2) hb) (two_pow_int_nonneg (w - 1))
                rwa [Int.mul_one] at h1)
              exact ⟨Int.lt_of_lt_of_le (int_lt_add_one _) ((Int.le_ediv_iff_mul_le hbPos).mpr hlo),
                (Int.ediv_lt_iff_lt_mul hbPos).mpr hhi⟩
            by_cases hypos : 2 ≤ y.toInt
            · have h := hge2 y.toInt hypos; exact ⟨Int.le_of_lt h.1, h.2⟩
            · have hlem2 : y.toInt ≤ -2 := int_le_sub_one_of_lt (int_lt_of_le_of_ne
                (int_le_sub_one_of_lt (int_lt_of_le_of_ne
                  (int_le_sub_one_of_lt (int_lt_of_le_of_ne
                    (int_le_sub_one_of_lt (Int.lt_of_not_ge hypos)) hy1')) hyz)) hym1)
              have h := hge2 (-y.toInt) (Int.le_neg_of_le_neg hlem2)
              rw [show x.toInt / y.toInt = -(x.toInt / (-y.toInt)) by
                rw [← Int.ediv_neg, Int.neg_neg]]
              exact ⟨Int.le_of_lt (Int.neg_lt_neg h.2), Int.neg_lt_of_neg_lt h.1⟩
    simp [Int.not_le.mpr hbounds.2, Int.not_lt.mpr hbounds.1]

theorem bv_rotateLeft_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.rotateLeft (k % w) = x.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_rotateLeft]

theorem bv_rotateRight_mod {w : Nat} (x : BitVec w) (k : Nat) :
    x.rotateRight (k % w) = x.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_rotateRight]

theorem bv_ofInt_toInt_eq {w : Nat} (hw : 0 < w) {n : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ n) (hhi : n < 2 ^ (w - 1)) : (BitVec.ofInt w n).toInt = n := by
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
        rw [BitVec.toInt_eq_toNat_cond, Nat.lt_one_iff.mp x.isLt]; simp
      rw [h0, Int.bmod_def, Int.bmod_def]; simp [Int.zero_emod]
      have h2 : (2 : Int) ≤ (2 : Int) ^ w + 1 := Int.add_le_add_right (two_pow_int_pos w) 1
      have hpos : (0 : Int) < ((2 : Int) ^ w + 1) / 2 :=
        Int.lt_of_lt_of_le (by decide : (0 : Int) < 1)
          ((Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 2)).mpr (by rw [Int.one_mul]; exact h2))
      exact fun hle => absurd hpos (Int.not_lt.mpr hle)
    · have hxwPos : 0 < xw := Nat.pos_of_ne_zero hxw0
      have hwPos : 0 < w := Nat.lt_of_lt_of_le hxwPos h
      have hx0 := bv_toInt_ge_neg hxwPos x; have hx1 := bv_toInt_lt_pos hxwPos x
      have hle : (2 ^ (xw - 1) : Int) ≤ 2 ^ (w - 1) := by
        rw [← int_natCast_two_pow, ← int_natCast_two_pow]
        exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h 1))
      rw [bmod_two_pow_eq hwPos (Int.le_trans (Int.neg_le_neg hle) hx0)
            (Int.lt_of_lt_of_le hx1 hle), bmod_two_pow_eq hxwPos hx0 hx1]
  · rw [Nat.min_eq_left (Nat.le_of_not_ge h)]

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

theorem extractLitLimbs?_of_le (lits : Array UInt64) :
    ∀ (cnt off : Nat), off + cnt ≤ lits.size →
      ∃ limbs : List UInt64, extractLitLimbs? lits off cnt = some limbs ∧
        limbs.length = cnt ∧ ∀ m < cnt, limbs.getD m 0 = lits.getD (off + m) 0
  | 0, _, _ => ⟨[], rfl, rfl, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | cnt + 1, off, hle => by
    have hOff : off < lits.size := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle
    have hnext : off + 1 + cnt ≤ lits.size := by rwa [Nat.add_right_comm, Nat.add_assoc]
    rcases extractLitLimbs?_of_le lits cnt (off + 1) hnext with ⟨rest, hrec, hlen, hget⟩
    refine ⟨lits[off]'hOff :: rest, ?_, by simp [hlen], fun m hm => ?_⟩
    · unfold extractLitLimbs?; simp [hOff, hrec]
    · cases m with
      | zero => simp [List.getD, Array.getD, hOff]
      | succ m' =>
        simpa [List.getD, show off + (m' + 1) = off + 1 + m' by rw [Nat.add_assoc, Nat.add_comm 1]]
          using hget m' (Nat.lt_of_succ_lt_succ hm)

theorem limbsToNat_lt_pow64 (limbs : List UInt64) :
    limbsToNat limbs < 2 ^ (64 * limbs.length) := by
  induction limbs with
  | nil => simp [limbsToNat]
  | cons l ls ih =>
    simp only [limbsToNat, List.length_cons]
    have hpow : 2 ^ (64 * (ls.length + 1)) = 2 ^ 64 * 2 ^ (64 * ls.length) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    rw [hpow]
    have hmul : limbsToNat ls * 2 ^ 64 + 2 ^ 64 ≤ 2 ^ (64 * ls.length) * 2 ^ 64 := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right (2 ^ 64) ih
    rw [Nat.mul_comm (2 ^ 64)]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right l.toNat_lt _)
      (Nat.add_comm (2 ^ 64) _ ▸ hmul)

theorem limbsToNat_word32 (limbs : List UInt64) (j : Nat) :
    (limbsToNat limbs / 2 ^ (32 * j)) % 2 ^ 32 =
      if j / 2 < limbs.length then
        let limb := (limbs.getD (j / 2) 0).toNat
        if j % 2 = 0 then limb % 2 ^ 32 else limb / 2 ^ 32
      else 0 := by
  have hgen : ∀ (ls : List UInt64) (m : Nat),
      (limbsToNat ls / 2 ^ (64 * m)) % 2 ^ 64 =
        if m < ls.length then (ls.getD m 0).toNat else 0 := fun ls => by
    induction ls with
    | nil => intro m; simp [limbsToNat]
    | cons l rest ih =>
      intro m; unfold limbsToNat; cases m with
      | zero =>
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.length_cons, Nat.zero_lt_succ,
          ↓reduceIte, List.getD_cons_zero]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.toNat_lt]
      | succ m' =>
        rw [show 2 ^ (64 * (m' + 1)) = 2 ^ 64 * 2 ^ (64 * m') by
              rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add],
            ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64),
            Nat.div_eq_of_lt l.toNat_lt, Nat.zero_add, ih m']
        simp [List.length_cons, Nat.succ_lt_succ_iff]
  have hlimb := hgen limbs (j / 2)
  by_cases hpar : j % 2 = 0
  · have h32 : 32 * j = 64 * (j / 2) := by
      have h := Nat.div_add_mod j 2; rw [hpar, Nat.add_zero] at h
      conv => lhs; rw [← h, ← Nat.mul_assoc]
    rw [h32, hpar]; simp only [↓reduceIte]
    rw [show (limbsToNat limbs / 2 ^ (64 * (j / 2))) % 2 ^ 32 =
        ((limbsToNat limbs / 2 ^ (64 * (j / 2))) % 2 ^ 64) % 2 ^ 32 by
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))], hlimb]
    by_cases h : j / 2 < limbs.length <;> simp [h]
  · have hm1 : j % 2 = 1 := by
      cases hm : j % 2 with
      | zero => exact absurd hm hpar
      | succ k =>
        have hlt2 : j % 2 < 2 := Nat.mod_lt j (by decide); rw [hm] at hlt2
        exact congrArg Nat.succ (Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt2))
    have h32 : 32 * j = 64 * (j / 2) + 32 := by
      have h := Nat.div_add_mod j 2; rw [hm1] at h
      conv => lhs; rw [← h, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]
    rw [h32, Nat.pow_add, ← Nat.div_div_eq_div_mul]; simp only [hpar, ↓reduceIte]
    rw [show ∀ n : Nat, (n / 2 ^ 32) % 2 ^ 32 = (n % 2 ^ 64) / 2 ^ 32 from fun n => by
      rw [show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_div_self], hlimb]
    by_cases h : j / 2 < limbs.length <;> simp [h]

theorem bvpEvalBool_root_eval {bs : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 bs vars cwords nodes prog) {assign : BVExpr.Assignment}
    (h : BvpEvalBool nodes assign (u32At bs 5) True) :
    prog.eval assign = true := by
  obtain ⟨e, he, hev⟩ := h
  rw [hp.root_get] at he; injection he with hpe; injection hpe with hpe'
  subst hpe'; exact hev.mpr trivial

private theorem bvp_var_width_of_valid {bs : List UInt8} (hv : ValidBVP1 bs) {nid slot : Nat}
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
    {prog : BVLogicalExpr} {nVars nid slot tid w : Nat} (hp : ParsedBVP1 bs vars cwords nodes prog)
    (hvmap : ArtDagVmapValid d bs vmapBs nVars)
    (hnid : nid < u32At bs 3) (hop : bvpNodeField bs nid 0 = opVar)
    (ha : bvpNodeField bs nid 2 = slot) (hvtid : (auxRd32 vmapBs (4 * slot)).toNat = tid)
    (hsort : d.nodeSortExt tid = .bv w) (bval : (w : Nat) → Nat → BitVec w) (holds : Nat → Prop) :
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
    (hp : ParsedBVP1 bs vars cwords nodes prog) (hvmap : ArtDagVmapValid d bs vmapBs nVars)
    (hbn : bvpNid < u32At bs 3) (hbop : bvpNodeField bs bvpNid 0 = opGetLsbD)
    (hbw : bvpNodeField bs bvpNid 1 = 1) (hba : bvpNodeField bs bvpNid 2 = vn)
    (hbb : bvpNodeField bs bvpNid 3 = 0)
    (hvn : vn < u32At bs 3) (hvop : bvpNodeField bs vn 0 = opVar)
    (hva : bvpNodeField bs vn 2 = slot) (hvtid : (auxRd32 vmapBs (4 * slot)).toNat = tid)
    (hsort : d.nodeSortExt tid = .bool) (bval : (w : Nat) → Nat → BitVec w) (holds : Nat → Prop) :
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
      cs.length = cnt ∧ ∀ j (_hj : j < cnt) (hp : off + j < pool.size),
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
          rw [hrec] at h; dsimp only [Bind.bind, Option.bind] at h; injection h with hcs; subst hcs
          obtain ⟨hlen, hget⟩ := extractPoolChildren?_spec pool bound cnt (off + 1) rest hrec
          refine ⟨by simp [hlen], fun j hj hp => ?_⟩
          cases j with
          | zero => simp
          | succ j' =>
            have hidx : off + (j' + 1) = off + 1 + j' := by rw [Nat.add_assoc, Nat.add_comm 1]
            simp only [List.getElem?_cons_succ, hidx]
            exact hget j' (Nat.lt_of_succ_lt_succ hj) (hidx ▸ hp)
      · simp [hLt] at h
    · simp [hOff] at h

private theorem foldLeft1_snoc_loc {α : Type} (f : α → α → α) (u : α) :
    ∀ (rest : List α) (a y : α),
      foldLeft1 f u (a :: (rest ++ [y])) = f (foldLeft1 f u (a :: rest)) y
  | [], _, _ => by unfold foldLeft1; unfold foldLeft1; rfl
  | b :: tl, a, y => by simp only [List.cons_append]; rw [foldLeft1, foldLeft1, foldLeft1_snoc_loc]

theorem foldLeft1_take_one {α : Type} (f : α → α → α) (u : α) (xs : List α)
    (h : 0 < xs.length) : foldLeft1 f u (xs.take 1) = xs[0]'h := by
  cases xs with | nil => cases h | cons _ _ => unfold foldLeft1; rfl

theorem foldLeft1_take_succ {α : Type} (f : α → α → α) (u : α) (xs : List α)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k < xs.length) :
    foldLeft1 f u (xs.take (k + 1)) = f (foldLeft1 f u (xs.take k)) (xs[k]'hk) := by
  have htk := List.take_succ_eq_append_getElem hk
  cases hxs : xs.take k with
  | nil =>
    have h0 : (xs.take k).length = 0 := by rw [hxs]; rfl
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at h0
    rw [h0] at hk1; exact absurd hk1 (Nat.not_succ_le_zero 0)
  | cons _ _ => rw [htk, hxs, List.cons_append, foldLeft1_snoc_loc]

theorem evalDagBvConcatList_take_one (d : DagView) (bval : (w : Nat) → Nat → BitVec w)
    {cs : List Nat} (h0 : 0 < cs.length) {w0 : Nat} (hs0 : d.nodeSortExt (cs[0]'h0) = .bv w0) :
    evalDagBvConcatList d bval (cs.take 1) = ⟨w0, bval w0 (cs[0]'h0)⟩ := by
  cases cs with
  | nil => cases h0
  | cons _ _ =>
    simp only [List.take, evalDagBvConcatList]
    simp only [List.getElem_cons_zero] at hs0 ⊢; rw [hs0]

theorem evalDagBvConcatList_take_succ (d : DagView) (bval : (w : Nat) → Nat → BitVec w)
    {cs : List Nat} {k : Nat} (hk1 : 1 ≤ k) (hk : k < cs.length)
    {wk : Nat} (hsk : d.nodeSortExt (cs[k]'hk) = .bv wk) :
    let prev := evalDagBvConcatList d bval (cs.take k)
    evalDagBvConcatList d bval (cs.take (k + 1)) = ⟨prev.1 + wk, prev.2 ++ bval wk (cs[k]'hk)⟩ := by
  intro prev; have htk := List.take_succ_eq_append_getElem hk
  cases hcs : cs.take k with
  | nil =>
    have h0 : (cs.take k).length = 0 := by rw [hcs]; rfl
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at h0
    rw [h0] at hk1; exact absurd hk1 (Nat.not_succ_le_zero 0)
  | cons c0 rest =>
    have hprev : prev = evalDagBvConcatList d bval (c0 :: rest) := by dsimp only [prev]; rw [hcs]
    rw [htk, hcs, hprev]
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, evalDagBvConcatList, List.foldl]
      rw [hsk]; rfl
    | cons _ _ =>
      simp only [List.cons_append, evalDagBvConcatList, List.foldl_append, List.foldl]
      rw [hsk]; rfl

theorem bvpEval_bv_slt {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {cmp w : Nat} {vl vr : BitVec w} (hw : 0 < w) (h : BvpEvalBool nodes assign cmp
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

theorem bvpEval_signed_div_4way_true {nodes : BinTree ProgNode} {assign : BVExpr.Assignment}
    {cj w : Nat} {vx vy : BitVec w} {PTT PTF PFT PFF : Prop} (_hw : 0 < w)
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
