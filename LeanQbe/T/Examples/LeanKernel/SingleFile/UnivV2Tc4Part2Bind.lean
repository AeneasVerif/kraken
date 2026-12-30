/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillHasBVar
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeAbstract
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
import LeanQbe.T.Examples.LeanKernel.Core.Abstract
import LeanQbe.T.Examples.LeanKernel.Core.Cert
import LeanQbe.T.Examples.LeanKernel.Core.FullCert
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Bind
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 16: General Exact-RC `mk_pi` & `mk_lambda` in `semAt`
(`SingleFile/UnivV2Tc4Part2Bind`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2Tc4_sfCanonΓL1_has_lctx_mk_pi_lambda`**: lifts ALL 7 general exact-RC DFS/binding C0
   functions (`lk_expr_has_loose_bvar`, `lk_expr_shift_loose_bvars_core`,
   `lk_expr_lower_loose_bvars`, `lk_expr_abstract`, `lk_lctx_mk_binding`, `lk_lctx_mk_pi`,
   `lk_lctx_mk_lambda` — ZERO `LkExprBindFastOk` restriction!) directly into real compiled
   `sfCanonΓL1 lkSfRtLiveMod ro`!
2. **`v2Sem_lctxMkPi_semAt_ok`** & **`v2Sem_lctxMkLambda_semAt_ok`**: execute real compiled
   `lk_lctx_mk_pi` / `lk_lctx_mk_lambda` in `semAt Γ1b k` directly on `v2TcSemInvB` +
   `ObjVecTok`, returning exact `LiveExprIn H' r (lkLctxMkBindingFold ...)`!
3. **`v2Tc4_noLitProjMData_abstractPure`** & **`v2Tc4_noLitProjMData_lowerLooseBVarsPure`**:
   structural preservation of `tcNoLitProjMData` across abstraction & dead-let lowering.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt Runtime.ProofsContainers
open Core.Spec Core.Name Core.Expr Core.Replace Core.Abstract Core.Cert Core.FullCert
  Core.ProofsTwoZone
open Core.ProofsCoreAlgPset (lkPsetInsertStrongSpec)
open TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open Spec Spec.Model Spec.ModelCastBase
open Kernel FullWpCanon FullWpEmbed FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWp
open UnivTcCicEnvWpBase (SfFVarStore liveCtor_sep liveCtor_field_cell64
  liveNameIn_to_lkNameMemAt lkNatPairCompat_of_liveHeapInv lkNameMemAt_det_of_wf)
open UnivTcCicEnvWpState (liveExpr_ptr_props)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs sfLowerCompiledEnv)
open UnivTcCicUnifiedWp (sfUnifiedCompiledEnv)
open UnivTcCicUnifiedWpBase (LiveVLCtxChainWfCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp rc_le_add1 rcAdd1_self_pos heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveFootprint_reach LkHeapNoDanglingH)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans msStep_of_heapExt RcReachMs
  liveExprIn_ne_zero ObjVecTok)
open UnivMpzBoundLePart2Bind (lkExprNatsBound_abstractPure_live
  lkExprNatsBound_lowerLooseBVarsPure_live)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivAlgExprWpBase (lkPinBase_empty lkHeapPin_empty)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeCtors (lkAlgLe_expr_mk_binder lkAlgLe_expr_mk_let)
open UnivMpzBoundLeNats (liveExprIn_natsBound_mpzOnReach liveExprIn_to_natsBound
  liveNameIn_to_natsBound lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeAbstract (lkExprAbstractLeSpec lkExprAbstractLeSpec_mono
  lkExprLowerLooseBVarsLeSpec lkExprLowerLooseBVarsLeSpec_mono)
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivAlgExprWpBeta (sfAlgExprCompiledEnv sfAlgExprExtraSpecs)
open UnivAlgLctxWpBase (lkExprMkBinderExtSpec lkExprMkLetExtSpec)
open UnivAlgLctxWpEnv (sfAlgLctxCompiledEnv sfAlgLctxExtraSpecs)
open UnivAlgLctxWpBindCore (lkLctxMkBindingExtSpec lkLctxMkBindingLoopExtSpec
  lkLctxMkPiExtSpec lkLctxMkLambdaExtSpec lk_lctx_mk_binding_ext_wp lk_lctx_mk_pi_ext_wp
  lk_lctx_mk_lambda_ext_wp)
open UnivAlgLctxWpBind (LkBindingDecl lkLctxMkBindingFold)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcRemExtKillHasBVar (lkExprHasLooseBVarRcSpec lkExprHasLooseBVarRcSpec_mono
  lkExprHasLooseBVarRcSpec_xfree lk_expr_has_loose_bvar_rc_wp)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapStrictSub_le lkHeapStrictSub_wf lkHeapReachPart
  lkHeapReachPart_strictSub lkHeapStrictSub_msStep LkHeapMpzBoundWfOnReach
  lkHeapMpzBoundWfOnReach_of_leOn)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone msStep_mask liveExprIn_mask_iff liveNameIn_mask_iff
  lkTwoZoneCtor_mask_iff lkHeapMpzBoundWfOnReach_of_subPay)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_full sfMpzBoundLe_lift_extra sfMpzBoundLeExtraSpecs)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns sfTcReachL1Mod sfTcReachL1Fns_sublist_rtCore
  sfL1L2_checks_all)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Vec2
open UnivV2Tc4Part2Lctx1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Bind leaked arch imports: {arch.toList}"

/-! ## 1. Lifting All 7 General Exact-RC DFS/Binding Functions into `sfCanonΓL1 lkSfRtLiveMod ro` -/

local macro "mem_spec_bd" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem bdMem_appL (e : Fn) (l r : List Fn) (h : e ∈ l) : e ∈ l ++ r :=
  List.mem_append_left r h
private theorem bdMem_appR (e : Fn) (l r : List Fn) (h : e ∈ r) : e ∈ l ++ r :=
  List.mem_append_right l h
private theorem bdMem_consH (hd : Fn) (tl : List Fn) : hd ∈ hd :: tl := List.mem_cons_self
private theorem bdMem_consT (e hd : Fn) (tl : List Fn) (h : e ∈ tl) : e ∈ hd :: tl :=
  List.mem_cons_of_mem hd h

private meta def buildMemReachL1Bd (fnExpr : Lean.Expr) (fnName : String) :
    Nat → Lean.Expr → Lean.Meta.MetaM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, e => do
    if e.isAppOfArity ``List.append 3 || e.isAppOfArity ``HAppend.hAppend 6 then
      let l := e.appFn!.appArg!
      let r := e.appArg!
      if let some p ← buildMemReachL1Bd fnExpr fnName fuel l then
        return some (Lean.mkApp4 (Lean.mkConst ``bdMem_appL) fnExpr l r p)
      if let some p ← buildMemReachL1Bd fnExpr fnName fuel r then
        return some (Lean.mkApp4 (Lean.mkConst ``bdMem_appR) fnExpr l r p)
      return none
    else if e.isAppOfArity ``List.cons 3 then
      let hd := e.appFn!.appArg!
      let tl := e.appArg!
      if hd.isConst && hd.constName!.getString! == fnName then
        return some (Lean.mkApp2 (Lean.mkConst ``bdMem_consH) hd tl)
      if let some p ← buildMemReachL1Bd fnExpr fnName fuel tl then
        return some (Lean.mkApp4 (Lean.mkConst ``bdMem_consT) fnExpr hd tl p)
      return none
    else return none

local elab "mem_reach_l1_bd" : tactic => do
  let tgt ← Lean.Elab.Tactic.getMainTarget
  if !tgt.isAppOfArity ``Membership.mem 5 then throwError "expected mem, got {tgt}"
  let lhs := tgt.appArg!
  let some c := lhs.constName? | throwError "expected Fn const, got {lhs}"
  let some ci := (← Lean.getEnv).find? ``sfTcReachL1Fns | throwError "missing sfTcReachL1Fns"
  let some val := ci.value? | throwError "sfTcReachL1Fns has no value"
  let some pf ← buildMemReachL1Bd lhs c.getString! 2000 val
    | throwError "not found in sfTcReachL1Fns: {c.getString!}"
  Lean.Elab.Tactic.closeMainGoal `mem_reach_l1_bd pf

private theorem bd_sat_split {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem bd_has_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem bd_allFns_of_forall {P : Fn → Prop} {fs : List Fn}
    (h : ∀ f ∈ fs, P f) : AllFns P fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

private theorem bd_rtCoreSpecs_nodup : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem bd_lowerExtra_nodup :
    ((sfLowerExtraSpecs sfBotCodeSpec).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs sfBotCodeSpec).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem bd_algExprExtra_nodup : (sfAlgExprExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgExprExtraSpecs.map SpecEntry.name =
      [ "lk_expr_mk_bvar", "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let"
      , "lk_expr_mk_mdata", "lk_expr_mk_proj", "lk_level_mk_max_raw", "lk_level_mk_imax_raw"
      , "lk_level_get_level_offset", "lk_level_mk_max", "lk_level_mk_imax"
      , "lk_tc_mk_dont_care", "lk_tc_obj_vec_free", "lk_tc_mk_app_slice"
      , "lk_expr_update_app", "lk_expr_update_lam", "lk_expr_update_forall", "lk_expr_update_let"
      , "lk_expr_update_mdata", "lk_expr_update_proj"
      , "lk_rep_cache_destroy", "lk_rep_cache_grow", "lk_rep_cache_insert"
      , "lk_expr_shift_loose_bvars_core", "lk_expr_lift_loose_bvars"
      , "lk_expr_instantiate_from", "lk_expr_instantiate_core"
      , "lk_expr_instantiate", "lk_expr_instantiate_rev", "lk_expr_instantiate1"
      , "lk_expr_cheap_beta_reduce" ] := rfl
  rw [hEq]; decide

private theorem bd_algLctxExtra_nodup : (sfAlgLctxExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgLctxExtraSpecs.map SpecEntry.name =
      [ "lk_name_mk_num", "lk_expr_mk_fvar", "lk_expr_mk_lam", "lk_expr_mk_forall"
      , "lk_expr_mk_let", "lk_ngen_next", "lk_ldecl_mk_cdecl", "lk_ldecl_mk_ldecl"
      , "lk_lctx_mk_cdecl", "lk_lctx_mk_ldecl", "lk_lctx_mk_cdecl_fresh"
      , "lk_lctx_mk_ldecl_fresh", "lk_lctx_validate_fvars", "lk_expr_abstract"
      , "lk_expr_has_loose_bvar", "lk_expr_shift_loose_bvars_core"
      , "lk_expr_lower_loose_bvars", "lk_lctx_mk_binding", "lk_lctx_mk_pi"
      , "lk_lctx_mk_lambda" ] := rfl
  rw [hEq]; decide

attribute [local irreducible] sfCanonΓL1

private theorem bd_sfCanonΓL1_has_of_reachL1 (ro : RoState) {f : Fn} (hf : f ∈ sfTcReachL1Fns)
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hwfAll : AllFns Fn.Wf sfTcReachL1Mod.fns :=
    bd_allFns_of_forall fun g hg => lkSfRtCoreEnv_fns_wf g (sfTcReachL1Fns_sublist_rtCore.subset hg)
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  have htr := module_callsOk_of_checkAcyclicTrie sfL1L2_checks_all.1 hwfAll pre f post hsp
  have hNoInd := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.1 f hf
  have hSubPre : (pre ++ [f]).Sublist sfTcReachL1Fns := by
    rw [hsp]; exact (List.Sublist.refl pre).append (List.Sublist.cons_cons f (List.nil_sublist
      post))
  have hSub0 : (pre ++ [f]).Sublist lkSfRtLiveMod.fns := hSubPre.trans sfL1L2_checks_all.2.2.2.2.1
  have hcalls : f.callsOk (pre.map Fn.sig ++ []) [] := by simpa [sfTcReachL1Mod] using htr.2
  have hnd := lkSfRtLiveMod_fns_nodup
  unfold sfCanonΓL1 at hWp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hWp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    htr.1 hcalls hNoInd hxf hWp

private theorem bd_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

public section

/-- Direct compiled soundness of general exact-RC `lk_lctx_mk_pi` and `lk_lctx_mk_lambda`
(ZERO `LkExprBindFastOk` restriction!) inside real `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem v2Tc4_sfCanonΓL1_has_lctx_mk_pi_lambda (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_pi"
      (lkLctxMkPiExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsLeSpec) ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_lctx_mk_lambda"
      (lkLctxMkLambdaExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsLeSpec) := by
  let Γ := sfCanonΓL1 lkSfRtLiveMod ro
  have hLFull : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      (sfFullCompiledTcEnv sfBotCodeSpec).Has f.name S → Γ.Has f.name S :=
    fun hf hS xs m Q _ h => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
      (fun _ _ _ _ _ _ _ _ _ hx _ => False.elim hx) hf (sfMpzBoundLe_lift_full hS xs m Q _ h)
  have hLExtra : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      ⟨f.name, f.as, f.rs, S, false⟩ ∈ sfMpzBoundLeExtraSpecs → Γ.Has f.name S :=
    fun hf hmem xs m Q _ h => sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
      (fun _ _ _ _ _ _ _ _ _ hx _ => False.elim hx) hf
      (sfMpzBoundLe_lift_extra (Ψ := sfBotCodeSpec) hmem xs m Q _ h)
  have hLExpr : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      (sfAlgExprCompiledEnv sfBotCodeSpec).Has f.name S → Γ.Has f.name S :=
    fun hf h => hLFull hf (fun xs m Q X hs => Or.inr (Or.inl (Or.inl (Or.inr (h xs m Q X hs)))))
  have hLLctx : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      (sfAlgLctxCompiledEnv sfBotCodeSpec).Has f.name S → Γ.Has f.name S :=
    fun hf h => hLFull hf (fun xs m Q X hs => Or.inr (Or.inl (Or.inr (h xs m Q X hs))))
  have hLUni : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      (sfUnifiedCompiledEnv sfBotCodeSpec).Has f.name S → Γ.Has f.name S :=
    fun hf h => hLExpr hf (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLLow : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      (sfLowerCompiledEnv sfBotCodeSpec).Has f.name S → Γ.Has f.name S :=
    fun hf h => hLUni hf (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLCore : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      lkUnivRtCoreEnv.Has f.name S → Γ.Has f.name S :=
    fun hf h => hLLow hf (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLExLow : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      (Env.ofTable (sfLowerExtraSpecs sfBotCodeSpec)).Has f.name S → Γ.Has f.name S :=
    fun hf h => hLLow hf (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExLctx : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      (Env.ofTable sfAlgLctxExtraSpecs).Has f.name S → Γ.Has f.name S :=
    fun hf h => hLLctx hf (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self bd_rtCoreSpecs_nodup
  obtain ⟨hsatFull, _⟩ := bd_sat_split hSatCoreAll
  obtain ⟨hF0, _⟩ := bd_sat_split hsatFull
  obtain ⟨hF1, _⟩ := bd_sat_split hF0
  obtain ⟨hF2, _⟩ := bd_sat_split hF1
  obtain ⟨hsatCore, hsatHM⟩ := bd_sat_split hF2
  obtain ⟨hC0, _⟩ := bd_sat_split hsatCore
  obtain ⟨hC1, hsatExpr⟩ := bd_sat_split hC0
  obtain ⟨hC2, _⟩ := bd_sat_split hC1
  obtain ⟨hsatMH, hsatObj⟩ := bd_sat_split hC2
  have hSatExLow := Env.Sat.ofTable_self bd_lowerExtra_nodup
  have hSatExLctx := Env.Sat.ofTable_self bd_algLctxExtra_nodup
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hLCore (f := LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_malloc) (by mem_reach_l1_bd)
      (bd_has_mem hsatMH (by mem_spec_bd multiHeapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec :=
    hLCore (f := LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_realloc) (by mem_reach_l1_bd)
      (bd_has_mem hsatMH (by mem_spec_bd multiHeapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    hLCore (f := LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap.c0_mheap_free) (by mem_reach_l1_bd)
      (bd_has_mem hsatMH (by mem_spec_bd multiHeapSpecs))
  have hPsetInit : Γ.Has "lk_pset_init" lkPsetInitSpec :=
    hLCore (f := Runtime.HashMap.lk_pset_init) (by mem_reach_l1_bd)
      (bd_has_mem hsatHM (by mem_spec_bd lkCoreHashMapSpecs))
  have hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec :=
    hLCore (f := Runtime.HashMap.lk_pset_destroy) (by mem_reach_l1_bd)
      (bd_has_mem hsatHM (by mem_spec_bd lkCoreHashMapSpecs))
  have hPsetIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec :=
    hLCore (f := Runtime.HashMap.lk_pset_insert) (by mem_reach_l1_bd)
      (bd_has_mem hsatHM (by mem_spec_bd lkCoreHashMapSpecs))
  have hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec :=
    hLCore (f := lk_is_scalar) (by mem_reach_l1_bd)
      (bd_has_mem hsatObj (by mem_spec_bd lkCoreLeanObjSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    hLCore (f := lk_obj_tag) (by mem_reach_l1_bd)
      (bd_has_mem hsatObj (by mem_spec_bd lkCoreLeanObjSpecs))
  have hInc : Γ.Has "lk_inc" lkIncSpec :=
    hLCore (f := lk_inc) (by mem_reach_l1_bd)
      (bd_has_mem hsatObj (by mem_spec_bd lkCoreLeanObjSpecs))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    hLCore (f := lk_ctor_get) (by mem_reach_l1_bd)
      (bd_has_mem hsatObj (by mem_spec_bd lkCoreLeanObjSpecs))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    hLCore (f := lk_ctor_get_uint8) (by mem_reach_l1_bd)
      (bd_has_mem hsatObj (by mem_spec_bd lkCoreLeanObjSpecs))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    hLCore (f := lk_is_likely_unshared) (by mem_reach_l1_bd)
      (bd_has_mem hsatExpr (by mem_spec_bd lkCoreExprReplaceSpecs))
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    hLCore (f := lk_expr_loose_bvar_range) (by mem_reach_l1_bd)
      (bd_has_mem hsatExpr (by mem_spec_bd lkCoreExprReplaceSpecs))
  have hDec : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (f := lk_dec) (by mem_reach_l1_bd)
      (bd_has_mem hSatExLow (by mem_spec_bd sfLowerExtraSpecs))
  have hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec :=
    hLExLow (f := TypeChecker.LocalCtx.lk_lctx_find_decl) (by mem_reach_l1_bd)
      (bd_has_mem hSatExLow (by mem_spec_bd sfLowerExtraSpecs))
  have hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderExtSpec 6 29#32) :=
    hLExLctx (f := lk_expr_mk_lam) (by mem_reach_l1_bd)
      (bd_has_mem hSatExLctx (by mem_spec_bd sfAlgLctxExtraSpecs))
  have hMkFor : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderExtSpec 7 31#32) :=
    hLExLctx (f := lk_expr_mk_forall) (by mem_reach_l1_bd)
      (bd_has_mem hSatExLctx (by mem_spec_bd sfAlgLctxExtraSpecs))
  have hMkLet : Γ.Has "lk_expr_mk_let" lkExprMkLetExtSpec :=
    hLExLctx (f := lk_expr_mk_let) (by mem_reach_l1_bd)
      (bd_has_mem hSatExLctx (by mem_spec_bd sfAlgLctxExtraSpecs))
  have hVal : Γ.Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec :=
    hLExLctx (f := TypeChecker.LocalCtx.lk_lctx_validate_fvars) (by mem_reach_l1_bd)
      (bd_has_mem hSatExLctx (by mem_spec_bd sfAlgLctxExtraSpecs))
  have hHasBVar : Γ.Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarRcSpec :=
    bd_sfCanonΓL1_has_of_reachL1 ro (f := Core.Instantiate.lk_expr_has_loose_bvar)
      (by mem_reach_l1_bd) lkExprHasLooseBVarRcSpec_xfree fun xs m Q h =>
        lk_expr_has_loose_bvar_rc_wp Γ hMalloc hRealloc hFree hTag hGet hBvr hUnsh
          hPsetInit hPsetIns hPsetDest xs m Q _ h
  have hLow : Γ.Has "lk_expr_lower_loose_bvars" lkExprLowerLooseBVarsLeSpec :=
    hLExtra (f := Core.Instantiate.lk_expr_lower_loose_bvars) (by mem_reach_l1_bd)
      (by mem_spec_bd sfMpzBoundLeExtraSpecs)
  have hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractLeSpec :=
    hLExtra (f := Core.Abstract.lk_expr_abstract) (by mem_reach_l1_bd)
      (by mem_spec_bd sfMpzBoundLeExtraSpecs)
  have hBindXf : (lkLctxMkBindingExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
      lkExprLowerLooseBVarsLeSpec).XFree := by xfree
  have hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec lkExprAbstractLeSpec
      lkExprHasLooseBVarRcSpec lkExprLowerLooseBVarsLeSpec) :=
    bd_sfCanonΓL1_has_of_reachL1 ro (f := TypeChecker.LocalCtx.lk_lctx_mk_binding)
      (by mem_reach_l1_bd) hBindXf fun xs m Q h =>
        lk_lctx_mk_binding_ext_wp Γ
          (absSpec := lkExprAbstractLeSpec) (hasBVarSpec := lkExprHasLooseBVarRcSpec)
          (lowSpec := lkExprLowerLooseBVarsLeSpec)
          (fun _ _ _ _ _ _ h1 hi => lkExprAbstractLeSpec_mono _ _ _ _ _ _ h1 hi)
          (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarRcSpec_mono _ _ _ _ _ _ h1 hi)
          (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsLeSpec_mono _ _ _ _ _ _ h1 hi)
          hVal hAbs hIsSc hTag hGet hGetU8 hFind hHasBVar hLow hInc hDec hMkLet hMkLam hMkFor
          xs m Q _ h
  have hPiXf : (lkLctxMkPiExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
      lkExprLowerLooseBVarsLeSpec).XFree := by xfree
  have hLamXf : (lkLctxMkLambdaExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
      lkExprLowerLooseBVarsLeSpec).XFree := by xfree
  exact ⟨bd_sfCanonΓL1_has_of_reachL1 ro (f := TypeChecker.LocalCtx.lk_lctx_mk_pi)
      (by mem_reach_l1_bd) hPiXf fun xs m Q h =>
        lk_lctx_mk_pi_ext_wp Γ
          (absSpec := lkExprAbstractLeSpec) (hasBVarSpec := lkExprHasLooseBVarRcSpec)
          (lowSpec := lkExprLowerLooseBVarsLeSpec)
          (fun _ _ _ _ _ _ h1 hi => lkExprAbstractLeSpec_mono _ _ _ _ _ _ h1 hi)
          (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarRcSpec_mono _ _ _ _ _ _ h1 hi)
          (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsLeSpec_mono _ _ _ _ _ _ h1 hi)
          hBind xs m Q _ h,
    bd_sfCanonΓL1_has_of_reachL1 ro (f := TypeChecker.LocalCtx.lk_lctx_mk_lambda)
      (by mem_reach_l1_bd) hLamXf fun xs m Q h =>
        lk_lctx_mk_lambda_ext_wp Γ
          (absSpec := lkExprAbstractLeSpec) (hasBVarSpec := lkExprHasLooseBVarRcSpec)
          (lowSpec := lkExprLowerLooseBVarsLeSpec)
          (fun _ _ _ _ _ _ h1 hi => lkExprAbstractLeSpec_mono _ _ _ _ _ _ h1 hi)
          (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarRcSpec_mono _ _ _ _ _ _ h1 hi)
          (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsLeSpec_mono _ _ _ _ _ _ h1 hi)
          hBind xs m Q _ h⟩

end

/-! ## 2. Exact-RC Primitive Step Helpers on `v2TcSemInvB` -/

private theorem bd_rcAdd1_eq (R_loc R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    (fun q => R_loc q + rcFull R_env (rcAdd1 R x) q) =
      rcAdd1 (fun q => R_loc q + rcFull R_env R q) x := by
  funext q; unfold rcFull rcAdd1; dsimp only; split <;> omega

private theorem bd_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq => by
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _,
    _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hqR := hLive q (by unfold rcSupp at hq ⊢; dsimp only; omega)
  rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
  rcases hqR with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root (by
      unfold rcSupp at hq ⊢; dsimp only; omega)) ho⟩)

private theorem bd_listBvr_of_live {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {fids : List LkName} (hlen : ps.length = fids.length),
      (∀ (i : Nat) (hi : i < ps.length), LiveExprIn H ps[i] (.fvar (fids[i]'(by omega)))) →
      LkExprListLiveBvr H (fids.map LkExpr.fvar) ps
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hlen, hrel => by
    refine ⟨?_, bd_listBvr_of_live (by simpa using hlen) fun i hi => by
      have := hrel (i + 1) (Nat.succ_lt_succ hi); simpa using this⟩
    exact hrel 0 (Nat.zero_lt_succ _)

private theorem bd_listBvr_mono {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {ss : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H ss ps → LkExprListLiveBvr H' ss ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨he, htl⟩ => ⟨liveExprIn_mono hle he, bd_listBvr_mono hle htl⟩

private theorem bd_array64_cell {data : BitVec 64} {ps : List (BitVec 64)} {Rf : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 data ps ⋆ Rf) m) (hfit : ps.length * 8 < 2 ^ 64)
    {j : Nat} (hj : j < ps.length) :
    ∃ R1, (cell64 (data + BitVec.ofNat 64 j * 8#64) ps[j] ⋆ R1) m := by
  have haux : ∀ (xs : List (BitVec 64)) (base : BitVec 64) (P : Mem 64 → Prop) (m0 : Mem 64),
      (array64 base xs ⋆ P) m0 → xs.length * 8 < 2 ^ 64 →
      ∀ (i : Nat) (hi : i < xs.length),
        ∃ R1, (cell64 (base + BitVec.ofNat 64 i * 8#64) xs[i] ⋆ R1) m0 := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | cons x rest ih =>
      intro base P m0 hm0 hlt i hi
      rw [array64_cons] at hm0
      cases i with
      | zero =>
        refine ⟨array64 (base + 8#64) rest ⋆ P, ?_⟩
        rw [show base + BitVec.ofNat 64 0 * 8#64 = base by simp]; fperm hm0
      | succ k =>
        obtain ⟨R1, hR1⟩ := ih (base + 8#64) (cell64 base x ⋆ P) m0 (by fperm hm0)
          (by simp at hlt; omega) k (Nat.lt_of_succ_lt_succ hi)
        refine ⟨R1, ?_⟩
        have hEq : base + BitVec.ofNat 64 (k + 1) * 8#64 =
            base + 8#64 + BitVec.ofNat 64 k * 8#64 := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8#64 : BitVec 64).toNat = 8 from rfl]
          have hlt' : (rest.length + 1) * 8 < 2 ^ 64 := hlt
          have hki : k + 1 < rest.length + 1 := hi
          have h1 : k + 1 < 2 ^ 64 := by omega
          have h2 : k * 8 < 2 ^ 64 := by omega
          have h3 : (k + 1) * 8 < 2 ^ 64 := by omega
          have hkLt : k < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt hkLt,
            Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hEq]; exact hR1
  exact haux ps data Rf m hm hfit j hj

private theorem bd_step_with_head {cfg : UnivTcTotalTermBase.SfTcMemSafeCfg}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin R_ext R R' : BitVec 64 → Nat} {ngPfx : BitVec 64}
    {H_sub H_sub' H_real H_real' : LkHeapMap}
    (hSub : LkHeapStrictSub H_sub H_real
      (rcSupp (fun q => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)))
    (hSub' : LkHeapStrictSub H_sub' H_real'
      (rcSupp (fun q => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R' q)))
    (hnd : LkHeapNoDanglingH H_real)
    (hLive : ∀ q, rcSupp (fun q => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
      rcFull cfg.R_env R q) q → LkLiveObjAtH H_real q)
    (hle : LkHeapLeOn
      (HeapReach H_real (rcSupp (fun q =>
        (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
      H_real H_real') :
    LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H_sub) (Eq dyn.head))
      (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') := by
  let R_tot := fun q => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
    rcFull cfg.R_env R q
  have hfp := liveFootprint_reach hnd hLive
  have hReachLe : ∀ {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}, H0 ⊆_heap H1 →
      ∀ p, HeapReach H0 S p → HeapReach H1 S p := by
    intro H0 H1 S h01 p hr; induction hr with
    | root h => exact TwoZoneReach.root h
    | step _ he ih =>
      rcases he with ⟨t, os, sc, hc, hm⟩ | ⟨es, ha, hm⟩
      · exact TwoZoneReach.step ih
          (Or.inl ⟨t, os, sc,
            lkTwoZoneCtor_monoOn (h01.to_on (S := fun _ => True)).to_lkHeapMonoOn trivial hc, hm⟩)
      · exact TwoZoneReach.step ih
          (Or.inr ⟨es,
            lkArrayPtrs_monoOn (h01.to_on (S := fun _ => True)).to_lkHeapMonoOn trivial ha, hm⟩)
  refine UnivMpzBoundLeReach.lkHeapLeOn_mask fun p o hSp hp => ?_
  have hqReal : HeapReach H_real (Eq dyn.head) p :=
    hReachLe (lkHeapStrictSub_le hSub) p (UnivMpzBoundLeReach.heapReach_mask_iff.mp hSp)
  have hqR : HeapReach H_real (rcSupp R_tot) p :=
    heapReach_mono_root (fun x hx => by
      cases hx; unfold rcSupp; dsimp only [R_tot]
      unfold UnivTcTotalTermEnv.msLocRc UnivTcCicUnifiedWpBase.rcUnit; simp; omega) p hqReal
  have hqR' : HeapReach H_real'
      (rcSupp (fun q => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R' q)) p :=
    heapReach_mono_root (fun x hx => by
      cases hx; simp only [rcSupp, UnivTcTotalTermEnv.msLocRc, UnivTcCicUnifiedWpBase.rcUnit,
        ↓reduceIte]; omega)
      p (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle
        (fun x hx => TwoZoneReach.root (by
          cases hx; simp only [rcSupp, UnivTcTotalTermEnv.msLocRc,
            UnivTcCicUnifiedWpBase.rcUnit, ↓reduceIte]; omega)) p hqReal)
  obtain ⟨o', ho', hpay, ht, hot, hcs⟩ := hle p o hqR (hSub.1 p o hp)
  exact ⟨o', hSub'.2.2.2 p o' hqR' ho', hpay, ht, hot, hcs⟩

private theorem bd_array64_split (base : BitVec 64) :
    ∀ (xs ys : List (BitVec 64)),
      array64 base (xs ++ ys) = (array64 base xs ⋆ array64 (base +
        BitVec.ofNat 64 (xs.length * 8)) ys)
  | [], ys => by simp [array64_nil, emp_sep]
  | x :: xs, ys => by
    simp only [List.cons_append, array64_cons, List.length_cons]
    rw [bd_array64_split (base + 8) xs ys, sep_assoc]
    congr 2; rw [BitVec.add_assoc]; congr 1; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 8 + xs.length * 8 = (xs.length +
      1) * 8 by omega]

private theorem bd_array64_det (base : BitVec 64) :
    ∀ (xs : List (BitVec 64)) {m1 m2 : Mem 64},
      array64 base xs m1 → array64 base xs m2 → m1 = m2
  | [], _, _, h1, h2 => by
    rw [array64_nil, ← eq_empty_eq_emp] at h1 h2; exact h1.symm.trans h2
  | x :: xs, m1, m2, h1, h2 => by
    rw [array64_cons] at h1 h2
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
    have ha : a1 = a2 := by
      unfold cell64 at ha1 ha2; exact ha1.symm.trans ha2
    have hb : b1 = b2 := bd_array64_det (base + 8) xs hb1 hb2
    rw [← hu1, ← hu2, ha, hb]

private theorem bd_abs_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k ep eE fvars ps} {fids : List LkName} {n : BitVec 64} {m} {Q : Post [i64]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H ep eE)
    (harr : ∀ mF, F mF → ∃ Rf, (array64 fvars ps ⋆ Rf) mF)
    (hfit : ps.length * 8 < 2 ^ 64)
    (hlen : ps.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ps.length), LiveExprIn H ps[i] (.fvar (fids[i]'(by omega))))
    (hn : n.toNat ≤ ps.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      LkHeapLeOn (HeapReach H (Eq dyn.head)) H H' →
      ((r = 0#64 ∧ v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0
          fvSt dyn H' R A F Δ k m') ∨
       (r ≠ 0#64 ∧ LiveExprIn H' r (eE.abstractPure 0 ((fids.map LkExpr.fvar).take n.toNat)) ∧
        v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (rcAdd1 R r) A F Δ k m')) → Q (r, ()) m') :
    lkExprAbstractLeSpec (cfg.rt, cfg.pool, ep, n, fvars, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, _, _, _, hlenN,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  subst hH
  let R_loc := fun q => UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := UnivTcWhnfDeepWpInstBase.allocMapUnion rawBase
    (UnivTcWhnfDeepWpInstBase.allocMapUnion A_ext cs.bufLive)
  let F_rest : Mem 64 → Prop :=
    UnivMpzBoundLeBase.msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
    Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hExtFr := UnivMpzBoundLeBase.msReachEx_extFramed (cfg := cfg) (H_real := H_real)
    (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFr
  have hSt0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot) :=
    ⟨hmpzB, fun p o a s d ls c hr hp hpay => hSub.2.1 p o a s d ls c (hSub.2.2.2 p o hr hp) hpay⟩
  have heSub := liveExprIn_mask_iff.mp he
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) heSub
  have heNb : UnivMpzBoundLeNats.LkExprNatsBound eE := liveExprIn_to_natsBound hSub.2.1 heSub
  have hrelR : ∀ (i : Nat) (hi : i < (ps.take n.toNat).length),
      LiveExprIn H_real (ps.take n.toNat)[i]
        (.fvar ((fids.take n.toNat)[i]'(by simp [List.length_take] at hi ⊢; omega))) := fun i hi =>
          by
    simp only [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take]
    exact liveExprIn_mono (lkHeapStrictSub_le hSub)
      (liveExprIn_mask_iff.mp (hrel i (by omega)))
  obtain ⟨Rf0, hRf0⟩ := harr mF hmF
  have hspPs : ps = ps.take n.toNat ++ ps.drop n.toNat := (List.take_append_drop n.toNat ps).symm
  rw [hspPs, bd_array64_split] at hRf0
  obtain ⟨mPre, mSufRest, huF, hdF, hmPre, hmSufRest⟩ := sep_iff.mp
    (by fperm hRf0 : (array64 fvars (ps.take n.toNat) ⋆ _) mF)
  let F_abs : Mem 64 → Prop :=
    UnivMpzBoundLeBase.msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
    Eq mEnv ⋆ Eq mExt ⋆ Eq mSufRest
  have hEqF : ∀ m0, (array64 fvars (ps.take n.toNat) ⋆ F_abs) m0 ↔ F_rest m0 := fun m0 => by
    constructor
    · intro h0
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp
        (by dsimp only [F_abs] at h0; fperm h0 :
          ((array64 fvars (ps.take n.toNat) ⋆ Eq mSufRest) ⋆
            (UnivMpzBoundLeBase.msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
              Eq mEnv ⋆ Eq mExt)) m0)
      obtain ⟨ma1, ma2, hua, _, hma1, rfl⟩ := sep_iff.mp hma
      have haEq : ma1 = mPre := bd_array64_det fvars (ps.take n.toNat) hma1 hmPre
      have hmaF : Eq mF ma := by rw [← hua, haEq, huF]
      have h0' := sep_iff.mpr ⟨ma, mb, hu, hd, hmaF, hmb⟩
      dsimp only [F_rest]; fperm h0'
    · intro h0
      obtain ⟨m1, m2, hu, hd, rfl, hm2⟩ := sep_iff.mp
        (by dsimp only [F_rest] at h0; fperm h0 :
          (Eq mF ⋆ (UnivMpzBoundLeBase.msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆
            Eq mEnv ⋆ Eq mExt)) m0)
      have h1 : (array64 fvars (ps.take n.toNat) ⋆ Eq mSufRest) mF :=
        sep_iff.mpr ⟨mPre, mSufRest, huF, hdF, hmPre, rfl⟩
      have h2 := sep_iff.mpr ⟨mF, m2, hu, hd, h1, hm2⟩
      dsimp only [F_abs]; fperm h2
  have hExtFrAbs : LkExtFramed (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A)
      (array64 fvars (ps.take n.toNat) ⋆ F_abs) :=
    fun p c hp m0 hm0 => hExtFr p c hp m0 ((hEqF m0).mp hm0)
  have hmemAbs : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
      (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A) ⋆
      array64 fvars (ps.take n.toNat) ⋆ F_abs) m := by
    have h1 : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A) ⋆ F_rest) m := hmem
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h1
    have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, (hEqF m2).mpr hm2⟩
    fperm h2
  have hMapTake : (fids.take n.toNat).map LkExpr.fvar = (fids.map LkExpr.fvar).take n.toNat := by
    rw [List.map_take]
  refine ⟨cfg.M, H_real, R_tot, UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A, eE,
    (fids.map LkExpr.fvar).take n.toNat, ps.take n.toNat, F_abs, hExtFrAbs, hSt0, heR,
    hMapTake ▸ bd_listBvr_of_live (by simp; omega) hrelR,
    by simp; omega, by simp; omega, hmemAbs, fun r H_real' m' hle hSt' hmAbs' hr => ?_⟩
  have hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
      (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A) ⋆ F_rest) m' := by
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hmAbs' :
      (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
        (UnivTcWhnfDeepWpInstBase.allocMapUnion A_base A) ⋆
        (array64 fvars (ps.take n.toNat) ⋆ F_abs)) m')
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, (hEqF m2).mp hm2⟩
  have hBBase : LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLive hB0 (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  by_cases hr0 : r = 0#64
  · subst hr0
    simp only [↓reduceIte] at hSt'
    let H_sub' := lkHeapReachPart H_real' (rcSupp R_tot)
    have hSub' := lkHeapReachPart_strictSub hBBase
    have hst' : MsStep cfg.R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') :=
      msStep_mask (lkHeapStrictSub_msStep hSub hle.to_on fun q hq => by
        simp only [rcSupp, R_tot] at hq ⊢; omega)
    have hLeHd : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H_sub) (Eq dyn.head))
        (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') :=
      bd_step_with_head hSub hSub' hnd hLive hle.to_on
    exact hQ 0#64 (lkHeapMaskTwoZone H_sub') m' hst' hLeHd (Or.inl ⟨rfl,
      v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC
        hdisjBA hnd hLive hcsWf hfl herr0 hlenN hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
        hsem6 hsem7 hsem8 hsem9 hle.to_on hSt' hSub' hm' (by ext k; simp)⟩)
  · simp only [hr0, ↓reduceIte] at hSt'
    have hEqR : rcAdd1 R_tot r = fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R r) q :=
      (bd_rcAdd1_eq R_loc cfg.R_env R r).symm
    let R_tot1 := fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R r) q
    have hrLive := hr hr0
    have hrNb := lkExprNatsBound_abstractPure_live heNb hrLive
    have hB1 : LkHeapMpzBoundWfOnReach H_real' (rcSupp R_tot1) := by
      dsimp only [R_tot1]; rw [← hEqR]
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBBase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrLive
          (hSt'.2.2.1 r _ hrLive).2 hrNb)
    let H_sub' := lkHeapReachPart H_real' (rcSupp R_tot1)
    have hSub' := lkHeapReachPart_strictSub hB1
    have hst' : MsStep cfg.R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') :=
      msStep_mask (lkHeapStrictSub_msStep hSub hle.to_on fun q hq => by
        simp only [rcSupp, R_tot1, rcFull, rcAdd1] at hq ⊢; omega)
    have hLeHd : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H_sub) (Eq dyn.head))
        (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') :=
      bd_step_with_head hSub hSub' hnd hLive hle.to_on
    have hrSub : LiveExprIn (lkHeapMaskTwoZone H_sub') r
        (eE.abstractPure 0 ((fids.map LkExpr.fvar).take n.toNat)) :=
      liveExprIn_mask_iff.mpr (liveExprIn_mono_on
        (fun p o hreach hp => ⟨o, hSub'.2.2.2 p o hreach hp, rfl, rfl, rfl, rfl⟩)
        (heapClosed_reach H_real' _)
        (TwoZoneReach.root (by simp only [rcSupp, R_tot1, rcFull, rcAdd1, ↓reduceIte]; omega))
        hrLive)
    exact hQ r (lkHeapMaskTwoZone H_sub') m' hst' hLeHd (Or.inr ⟨hr0, hrSub,
      v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC
        hdisjBA hnd hLive hcsWf hfl herr0 hlenN hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5
        hsem6 hsem7 hsem8 hsem9 hle.to_on (hEqR ▸ hSt') hSub' hm' (by ext k; simp)⟩)

private theorem bd_hasBVar_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k ep eE idx m} {Q : Post [i32]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (he : LiveExprIn H ep eE)
    (hQ : ∀ res m',
      (res = (if eE.hasLooseBVar idx.toNat then 1#32 else 0#32) ∨ res = 2#32) →
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H R A F Δ k m' → Q (res, ()) m') :
    lkExprHasLooseBVarRcSpec (cfg.rt, ep, idx, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlenN,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp (hH ▸ he))
  exact ⟨H_real, _, eE, _, hwf, heR, hmem, fun res m' hm' hres =>
    hQ res m' hres ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hH, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
      hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1,
      hd2, hd3, hlenN, hch, hlp, hng, hngIdx, hm',
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩⟩

private theorem bd_low_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k ep eE s d m} {Q : Post [i64]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H ep eE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((r = 0#64 ∧ v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0
          fvSt dyn H' R A F Δ k m') ∨
       (r ≠ 0#64 ∧ LiveExprIn H' r (eE.lowerLooseBVarsPure s.toNat d.toNat) ∧
        v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (rcAdd1 R r) A F Δ k m')) → Q (r, ()) m') :
    lkExprLowerLooseBVarsLeSpec (cfg.rt, ep, s, d, ()) m Q (fun _ _ _ _ => False) := by
  refine v2Sem_algLe_add1 hm extMono extFramed
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  have heSub := liveExprIn_mask_iff.mp (hH ▸ he)
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) heSub
  have heNb : UnivMpzBoundLeNats.LkExprNatsBound eE := liveExprIn_to_natsBound hSub.2.1 heSub
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    ⟨hSt.2.2.2.2.1, fun p o a s d ls c hr hp hpay => hSub.2.1 p o a s d ls c (hSub.2.2.2 p o hr hp)
      hpay⟩
  refine ⟨cfg.M, H_real, fun q => R_loc q + rcFull cfg.R_env R q, ext, eE, F_rest, hFr, hSt, heR,
    hmTZ, fun r H_real' m' hPin hSt' hm' hr => ?_⟩
  have hBBase : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0 (fun _ h => h)
      hPin.1.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (if r = 0#64 then (fun q => R_loc q + rcFull cfg.R_env R q)
        else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBBase
    · rw [ite_eq_right hr0]
      have hrL := hr hr0
      have hrNb := lkExprNatsBound_lowerLooseBVarsPure_live heNb hrL
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBBase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrL (hSt'.2.2.1 r _ hrL).2 hrNb)
  obtain ⟨H_sub', hst', hSub', hm'⟩ := hRep r H_real' m' hPin.1.to_on hSt' hB' hm'
  by_cases hr0 : r = 0#64
  · subst hr0; have hm1 := hm' (by ext k; simp); simp only [↓reduceIte] at hm1
    exact hQ 0#64 (lkHeapMaskTwoZone H_sub') m' hst' (Or.inl ⟨rfl, hm1⟩)
  · have hm1 := hm' (by ext k; simp); simp only [hr0, ↓reduceIte] at hm1 hSub'
    have hrSub : LiveExprIn (lkHeapMaskTwoZone H_sub') r (eE.lowerLooseBVarsPure s.toNat d.toNat) :=
      liveExprIn_mask_iff.mpr (liveExprIn_mono_on
        (fun p o hreach hp => ⟨o, hSub'.2.2.2 p o hreach hp, rfl, rfl, rfl, rfl⟩)
        (heapClosed_reach H_real' _) (TwoZoneReach.root (rcAdd1_self_pos _ r)) (hr hr0))
    exact hQ r (lkHeapMaskTwoZone H_sub') m' hst' (Or.inr ⟨hr0, hrSub, hm1⟩)

private theorem bd_mkBinder_spec (isFor : Bool)
    {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k nm ty body nmN tyE bdE biE m} {Q : Post [i64]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE) (hbd : LiveExprIn H body bdE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((r = 0#64 ∧ v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0
          fvSt dyn H' R A F Δ k m') ∨
       (r ≠ 0#64 ∧
        LiveExprIn H' r (if isFor then .forallE nmN tyE bdE biE else .lam nmN tyE bdE biE) ∧
        v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (rcAdd1 R r) A F Δ k m')) → Q (r, ()) m') :
    lkExprMkBinderExtSpec (if isFor then 7 else 6) (if isFor then 31#32 else 29#32)
      (cfg.rt, nm, ty, body, biE.toU8.setWidth 32, ()) m Q (fun _ _ _ _ => False) := by
  refine v2Sem_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm extMono extFramed
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  have hEq : (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) body) q) =
      rcAdd1 (rcAdd1 (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) nm) ty) body := by
    funext q; simp only [rcFull, rcAdd1]; omega
  have hnmSub := liveNameIn_mask_iff.mp (hH ▸ hnm)
  have hnmR := liveNameIn_mono (lkHeapStrictSub_le hSub) hnmSub
  have hnmNb := liveNameIn_to_natsBound hSub.2.1 hnmSub
  have htySub := liveExprIn_mask_iff.mp (hH ▸ hty)
  have hbdSub := liveExprIn_mask_iff.mp (hH ▸ hbd)
  have htyR := liveExprIn_mono (lkHeapStrictSub_le hSub) htySub
  have hbdR := liveExprIn_mono (lkHeapStrictSub_le hSub) hbdSub
  have htyNb := liveExprIn_to_natsBound hSub.2.1 htySub
  have hbdNb := liveExprIn_to_natsBound hSub.2.1 hbdSub
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    ⟨hSt.2.2.2.2.1, fun p o a s d ls c hr hp hpay => hSub.2.1 p o a s d ls c (hSub.2.2.2 p o
      (heapReach_mono_root (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) p hr)
      hp) hpay⟩
  refine lkAlgLe_expr_mk_binder (X := fun _ _ _ _ => False) isFor hFr lkPinBase_empty
    (lkHeapPin_empty H_real) (fun _ => Nat.zero_le _)
    (hEq ▸ hSt) hnmR htyR hbdR hmTZ fun r H_real' m' _ hle _ hSt' hm' hr => ?_
  have hBBase : LkHeapMpzBoundWfOnReach H_real' (rcSupp (fun q =>
    R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1
      (fun q hq => hSt.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega))
      hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (if r = 0#64 then (fun q => R_loc q + rcFull cfg.R_env R q)
        else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBBase
    · rw [ite_eq_right hr0]
      have hrL := (hr hr0).2
      have hrNb : UnivMpzBoundLeNats.LkExprNatsBound
          (if isFor then .forallE nmN tyE bdE biE else .lam nmN tyE bdE biE) := by
        cases isFor <;> exact ⟨hnmNb, htyNb, hbdNb⟩
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBBase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrL (hSt'.2.2.1 r _ hrL).2 hrNb)
  obtain ⟨H_sub', hst', hSub', hm'⟩ := hRep r H_real' m' hle hSt' hB' hm'
  by_cases hr0 : r = 0#64
  · subst hr0; have hm1 := hm' (by ext k; simp); simp only [↓reduceIte] at hm1
    exact hQ 0#64 (lkHeapMaskTwoZone H_sub') m' hst' (Or.inl ⟨rfl, hm1⟩)
  · have hm1 := hm' (by ext k; simp); simp only [hr0, ↓reduceIte] at hm1 hSub'
    have hrSub : LiveExprIn (lkHeapMaskTwoZone H_sub') r
        (if isFor then .forallE nmN tyE bdE biE else .lam nmN tyE bdE biE) :=
      liveExprIn_mask_iff.mpr (liveExprIn_mono_on
        (fun p o hreach hp => ⟨o, hSub'.2.2.2 p o hreach hp, rfl, rfl, rfl, rfl⟩)
        (heapClosed_reach H_real' _) (TwoZoneReach.root (rcAdd1_self_pos _ r)) (hr hr0).2)
    exact hQ r (lkHeapMaskTwoZone H_sub') m' hst' (Or.inr ⟨hr0, hrSub, hm1⟩)

private theorem bd_mkLet_spec
    {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k nm ty val body nmN tyE valE bdE m} {Q : Post [i64]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hnm : LiveNameIn H nm nmN) (hty : LiveExprIn H ty tyE)
    (hval : LiveExprIn H val valE) (hbd : LiveExprIn H body bdE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((r = 0#64 ∧ v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0
          fvSt dyn H' R A F Δ k m') ∨
       (r ≠ 0#64 ∧ LiveExprIn H' r (.letE nmN tyE valE bdE false) ∧
        v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H' (rcAdd1 R r) A F Δ k m')) → Q (r, ()) m') :
    lkExprMkLetExtSpec (cfg.rt, nm, ty, val, body, 0#32, ()) m Q (fun _ _ _ _ => False) := by
  refine v2Sem_algLe_consume (R_out := R) (fun p => by unfold rcAdd1; omega) hm extMono extFramed
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  have hEq : (fun q => R_loc q +
        rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) ty) val) body) q) =
      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (fun q => R_loc q +
        rcFull cfg.R_env R q) nm) ty) val) body := by
    funext q; simp only [rcFull, rcAdd1]; omega
  have hnmSub := liveNameIn_mask_iff.mp (hH ▸ hnm)
  have hnmR := liveNameIn_mono (lkHeapStrictSub_le hSub) hnmSub
  have hnmNb := liveNameIn_to_natsBound hSub.2.1 hnmSub
  have htySub := liveExprIn_mask_iff.mp (hH ▸ hty)
  have hvalSub := liveExprIn_mask_iff.mp (hH ▸ hval)
  have hbdSub := liveExprIn_mask_iff.mp (hH ▸ hbd)
  have htyR := liveExprIn_mono (lkHeapStrictSub_le hSub) htySub
  have hvalR := liveExprIn_mono (lkHeapStrictSub_le hSub) hvalSub
  have hbdR := liveExprIn_mono (lkHeapStrictSub_le hSub) hbdSub
  have htyNb := liveExprIn_to_natsBound hSub.2.1 htySub
  have hvalNb := liveExprIn_to_natsBound hSub.2.1 hvalSub
  have hbdNb := liveExprIn_to_natsBound hSub.2.1 hbdSub
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    ⟨hSt.2.2.2.2.1, fun p o a s d ls c hr hp hpay => hSub.2.1 p o a s d ls c (hSub.2.2.2 p o
      (heapReach_mono_root (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) p hr)
      hp) hpay⟩
  refine lkAlgLe_expr_mk_let (X := fun _ _ _ _ => False) (nd := false) hFr lkPinBase_empty
    (lkHeapPin_empty H_real)
    (fun _ => Nat.zero_le _) (hEq ▸ hSt) hnmR htyR hvalR hbdR hmTZ
    fun r H_real' m' _ hle _ hSt' hm' hr => ?_
  have hBBase : LkHeapMpzBoundWfOnReach H_real' (rcSupp (fun q =>
    R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1
      (fun q hq => hSt.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega))
      hB0 (fun _ h => h) hle hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (if r = 0#64 then (fun q => R_loc q + rcFull cfg.R_env R q)
        else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBBase
    · rw [ite_eq_right hr0]
      have hrL := (hr hr0).2
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBBase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrL (hSt'.2.2.1 r _ hrL).2
          ⟨hnmNb, htyNb, hvalNb, hbdNb⟩)
  obtain ⟨H_sub', hst', hSub', hm'⟩ := hRep r H_real' m' hle hSt' hB' hm'
  by_cases hr0 : r = 0#64
  · subst hr0; have hm1 := hm' (by ext k; simp); simp only [↓reduceIte] at hm1
    exact hQ 0#64 (lkHeapMaskTwoZone H_sub') m' hst' (Or.inl ⟨rfl, hm1⟩)
  · have hm1 := hm' (by ext k; simp); simp only [hr0, ↓reduceIte] at hm1 hSub'
    have hrSub : LiveExprIn (lkHeapMaskTwoZone H_sub') r (.letE nmN tyE valE bdE false) :=
      liveExprIn_mask_iff.mpr (liveExprIn_mono_on
        (fun p o hreach hp => ⟨o, hSub'.2.2.2 p o hreach hp, rfl, rfl, rfl, rfl⟩)
        (heapClosed_reach H_real' _) (TwoZoneReach.root (rcAdd1_self_pos _ r)) (hr hr0).2)
    exact hQ r (lkHeapMaskTwoZone H_sub') m' hst' (Or.inr ⟨hr0, hrSub, hm1⟩)

private theorem bd_chain_mask_rev {bud env lkenv lps v H_sub} :
    ∀ {es head},
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        (lkHeapMaskTwoZone H_sub) head es →
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        H_sub head es
  | [], _, h => h
  | (_, .vlam _) :: _, _, ⟨dp, np, ip, fp, up, tp, ix, fid, un, tyE, bi, u,
      hc, hdc, hi, hf, hu, ht, hfv, hlc, hcoh, htr, hbu, hts, hrest⟩ =>
    ⟨dp, np, ip, fp, up, tp, ix, fid, un, tyE, bi, u,
     lkTwoZoneCtor_mask_iff.mp hc, lkTwoZoneCtor_mask_iff.mp hdc,
     UnivMpzBoundLeReach.liveNatIn_mask_iff.mp hi, liveNameIn_mask_iff.mp hf,
     liveNameIn_mask_iff.mp hu, liveExprIn_mask_iff.mp ht, hfv, hlc, hcoh, htr, hbu, hts,
     bd_chain_mask_rev hrest⟩
  | (_, .vlet _ _) :: _, _, ⟨dp, np, ip, fp, up, tp, vp, ix, fid, un, tyE, valE, u,
      hc, hdc, hi, hf, hu, ht, hv, hfv, hlcT, hlcV, hcohT, hcohV, htrT, htrV, hbu, hts, hvt,
      hrest⟩ =>
    ⟨dp, np, ip, fp, up, tp, vp, ix, fid, un, tyE, valE, u,
     lkTwoZoneCtor_mask_iff.mp hc, lkTwoZoneCtor_mask_iff.mp hdc,
     UnivMpzBoundLeReach.liveNatIn_mask_iff.mp hi, liveNameIn_mask_iff.mp hf,
     liveNameIn_mask_iff.mp hu, liveExprIn_mask_iff.mp ht, liveExprIn_mask_iff.mp hv,
     hfv, hlcT, hlcV, hcohT, hcohV, htrT, htrV, hbu, hts, hvt, bd_chain_mask_rev hrest⟩

private theorem bd_chain_store_entry {rt : BitVec 64} {m : Mem 64}
    {bud env lkenv lps v fvSt H_sub}
    (hwf : LkHeapWf H_sub) (hinv : LkLiveHeapInv rt H_sub m) :
    ∀ {es head} (fid : LkName),
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v
        H_sub head es →
      v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) head es.length →
      ∀ vd, (some fid, vd) ∈ es →
        ∃ (nds : List LkLctxNode),
          lkLctxChainAt (LiveNatIn H_sub) m nds head ∧
          let decl := lkLctxChainLookup fid.hash fid nds
          decl ≠ 0#64 ∧ HeapReach H_sub (Eq head) decl ∧
          ∃ (idxp fidp unp typ : BitVec 64) (un : LkName) (tyE : LkExpr) (dtag : BitVec 8),
            LiveNameIn H_sub unp un ∧ LiveExprIn H_sub typ tyE ∧
            ((dtag = 0#8 ∧ ∃ bi : LkBinderInfo,
                fvSt fid = some (.cdecl tyE) ∧
                LkTwoZoneCtor H_sub LkPersistMap.empty decl 0 [idxp, fidp, unp, typ]
                  [bi.toU8.toNat.toUInt8]) ∨
             (dtag = 1#8 ∧ ∃ (valp : BitVec 64) (valE : LkExpr),
                fvSt fid = some (.ldecl tyE valE) ∧
                LkTwoZoneCtor H_sub LkPersistMap.empty decl 1 [idxp, fidp, unp, typ, valp] [] ∧
                LiveExprIn H_sub valp valE)) := by
  have hDetCtor : ∀ {p t1 os1 sc1 t2 os2 sc2},
      LkTwoZoneCtor H_sub LkPersistMap.empty p t1 os1 sc1 →
      LkTwoZoneCtor H_sub LkPersistMap.empty p t2 os2 sc2 →
      t1 = t2 ∧ os1 = os2 ∧ sc1 = sc2 := by
    intro p t1 os1 sc1 t2 os2 sc2 c1 c2
    rcases c1.2.2 with ⟨o1, ho1, ht1, _, hp1⟩ | ⟨_, hp, _⟩
    · rcases c2.2.2 with ⟨o2, ho2, ht2, _, hp2⟩ | ⟨_, hp, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with h1 h2
        exact ⟨ht1.symm.trans ht2, h1, h2⟩
      · cases hp
    · cases hp
  intro es; induction es with
  | nil => intro _ _ _ _ _ h; cases h
  | cons hd tl ih =>
    intro head fid hch hst vd hmem
    rcases hd with ⟨fv?, decl0⟩
    rcases hst with ⟨dpM, npM, fidpM, fidM, typM, tyEM, hcM, hfidM, htyM, hdecM, hstTl⟩
    have hcM' := lkTwoZoneCtor_mask_iff.mp hcM
    have hfidM' := liveNameIn_mask_iff.mp hfidM
    have htyM' := liveExprIn_mask_iff.mp htyM
    have hStep : ∀ {dp np ip fp up tp : BitVec 64} {fid0 un : LkName} {tyE : LkExpr}
        {hNode : LkTwoZoneCtor H_sub LkPersistMap.empty head 0 [dp, np]
          (scalarToBytes i64 fid0.hash)}
        {hFid : LiveNameIn H_sub fp fid0} {hUn : LiveNameIn H_sub up un}
        {hTy : LiveExprIn H_sub tp tyE} {hFv : fv? = some fid0}
        {hChTl : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          lkenv lps v H_sub np tl}
        (hBody :
          (∃ (bi : LkBinderInfo),
            LkTwoZoneCtor H_sub LkPersistMap.empty dp 0 [ip, fp, up, tp] [bi.toU8.toNat.toUInt8] ∧
            fvSt fid0 = some (.cdecl tyE)) ∨
          (∃ (vp : BitVec 64) (valE : LkExpr),
            LkTwoZoneCtor H_sub LkPersistMap.empty dp 1 [ip, fp, up, tp, vp] [] ∧
            LiveExprIn H_sub vp valE ∧ fvSt fid0 = some (.ldecl tyE valE))),
        ∃ (nds : List LkLctxNode),
          lkLctxChainAt (LiveNatIn H_sub) m nds head ∧
          let decl := lkLctxChainLookup fid.hash fid nds
          decl ≠ 0#64 ∧ HeapReach H_sub (Eq head) decl ∧
          ∃ (idxp fidp unp typ : BitVec 64) (un : LkName) (tyE : LkExpr) (dtag : BitVec 8),
            LiveNameIn H_sub unp un ∧ LiveExprIn H_sub typ tyE ∧
            ((dtag = 0#8 ∧ ∃ bi : LkBinderInfo,
                fvSt fid = some (.cdecl tyE) ∧
                LkTwoZoneCtor H_sub LkPersistMap.empty decl 0 [idxp, fidp, unp, typ]
                  [bi.toU8.toNat.toUInt8]) ∨
             (dtag = 1#8 ∧ ∃ (valp : BitVec 64) (valE : LkExpr),
                fvSt fid = some (.ldecl tyE valE) ∧
                LkTwoZoneCtor H_sub LkPersistMap.empty decl 1 [idxp, fidp, unp, typ, valp] [] ∧
                LiveExprIn H_sub valp valE)) := by
      intro dp np ip fp up tp fid0 un tyE hNode hFid hUn hTy hFv hChTl hBody
      obtain ⟨_, hosEq, _⟩ := hDetCtor hNode hcM'
      injection hosEq with hdpEq hnpRest; injection hnpRest with hnpEq _
      subst hdpEq; subst hnpEq
      have hNodeStep : ∀ {hd1 dp1 np1 fp1 : BitVec 64} {fid1 : LkName}
          {t1 : Nat} {os1 : List (BitVec 64)} {sc1 : List UInt8}
          (hN : LkTwoZoneCtor H_sub LkPersistMap.empty hd1 0 [dp1,
            np1] (scalarToBytes i64 fid1.hash))
          (hD : LkTwoZoneCtor H_sub LkPersistMap.empty dp1 t1 os1 sc1)
          (hOs1 : os1[1]? = some fp1) (hF : LiveNameIn H_sub fp1 fid1)
          (ndsTail : List LkLctxNode), lkLctxChainAt (LiveNatIn H_sub) m ndsTail np1 →
          lkLctxChainAt (LiveNatIn H_sub) m
            ({ hashVal := fid1.hash, declPtr := dp1, fvarIdPtr := fp1, fvarName :=
              fid1 } :: ndsTail)
            hd1 := by
        intro hd1 dp1 np1 fp1 fid1 t1 os1 sc1 hN hD hOs1 hF ndsTail hTail
        obtain ⟨_, _, _, _, _, hmN⟩ := liveCtor_sep hinv hN
        obtain ⟨F1, hC0⟩ := liveCtor_field_cell64 hinv hN (i := 0) (by simp)
        obtain ⟨F2, hC1⟩ := liveCtor_field_cell64 hinv hN (i := 1) (by simp)
        have hSc : ∃ R0, (cell64 (hd1 + 24#64) fid1.hash ⋆ R0) m := by
          simp only [List.length_cons, List.length_nil] at hmN
          rw [show hd1 + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = hd1 + 24#64 from rfl] at hmN
          exact ⟨_, by change (bytes (hd1 + 24#64) (scalarToBytes i64 fid1.hash) ⋆ _) m; fperm hmN⟩
        have hFpC : ∃ R0, (cell64 (dp1 + 16#64) fp1 ⋆ R0) m := by
          have h1lt : 1 < os1.length := by
            cases hlen1 : os1.length with
            | zero => rw [List.getElem?_eq_none (by omega)] at hOs1; cases hOs1
            | succ n =>
              cases n with
              | zero => rw [List.getElem?_eq_none (by omega)] at hOs1; cases hOs1
              | succ _ => omega
          obtain ⟨F3, hF3⟩ := liveCtor_field_cell64 hinv hD (i := 1) h1lt
          have hEqFp : os1[1]'h1lt = fp1 := by
            rw [List.getElem?_eq_getElem h1lt] at hOs1; exact Option.some.inj hOs1
          rw [hEqFp] at hF3
          exact ⟨F3, by simpa only [show dp1 + BitVec.ofNat 64 (8 + 8 * 1) = dp1 +
            16#64 from rfl] using hF3⟩
        exact ⟨hN.1, hN.2.1, hSc,
          ⟨F1, by simpa only [show hd1 + BitVec.ofNat 64 (8 + 0 * 8) = hd1 + 8#64 from rfl,
            List.getElem_cons_zero] using hC0⟩,
          hFpC, liveNameIn_to_lkNameMemAt hinv hF,
          np1, F2, by simpa only [show hd1 + BitVec.ofNat 64 (8 + 1 * 8) = hd1 + 16#64 from rfl,
            List.getElem_cons_succ, List.getElem_cons_zero] using hC1,
          hTail⟩
      have hNodeStepCur : ∀ (ndsTail : List LkLctxNode),
        lkLctxChainAt (LiveNatIn H_sub) m ndsTail np →
          lkLctxChainAt (LiveNatIn H_sub) m
            ({ hashVal := fid0.hash, declPtr := dp, fvarIdPtr := fp, fvarName := fid0 } :: ndsTail)
            head := fun ndsTail hTail => by
        rcases hBody with ⟨_, hdc, _⟩ | ⟨_, _, hdc, _, _⟩
        · exact hNodeStep hNode hdc rfl hFid ndsTail hTail
        · exact hNodeStep hNode hdc rfl hFid ndsTail hTail
      by_cases hEqFid : fid0 = fid
      · subst hEqFid
        obtain ⟨ndsTl, hTlAt⟩ : ∃ ndsTl, lkLctxChainAt (LiveNatIn H_sub) m ndsTl np := by
          have hchA : ∀ (es1 : List (Option LkName × VLocalDecl)) (h1 : BitVec 64),
              LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H_sub h1 es1 →
              ∃ nds1, lkLctxChainAt (LiveNatIn H_sub) m nds1 h1 := by
            intro es1; induction es1 with
            | nil =>
              intro h1 hnil
              exact ⟨[], by
                simp [lkLctxChainAt]; exact Or.inr (by rw [hnil]; decide)⟩
            | cons e1 rest1 ihr =>
              intro h1 h1c
              rcases e1 with ⟨_, d1⟩
              cases d1 with
              | vlam _ =>
                rcases h1c with ⟨dp1, np1, _, fp1, _, _, _, f1, _, _, _, _, hN1, hD1, _, hF1, _, _,
                  _, _, _, _, _, _, hR1⟩
                obtain ⟨ndsR, hndsR⟩ := ihr np1 hR1
                exact ⟨_, hNodeStep hN1 hD1 rfl hF1 ndsR hndsR⟩
              | vlet _ _ =>
                rcases h1c with ⟨dp1, np1, _, fp1, _, _, _, _, f1, _, _, _, _, hN1, hD1, _, hF1, _,
                  _, _, _, _, _, _, _, _, _, _, _, _, hR1⟩
                obtain ⟨ndsR, hndsR⟩ := ihr np1 hR1
                exact ⟨_, hNodeStep hN1 hD1 rfl hF1 ndsR hndsR⟩
          exact hchA tl np hChTl
        refine ⟨{ hashVal := fid0.hash, declPtr := dp, fvarIdPtr := fp, fvarName := fid0 } :: ndsTl,
          hNodeStepCur ndsTl hTlAt, ?_⟩
        simp only [lkLctxChainLookup, beq_self_eq_true, ↓reduceIte]
        have hReachDp : HeapReach H_sub (Eq head) dp :=
          TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨0, [dp, np], _, hNode, by simp⟩)
        rcases hBody with ⟨bi, hdc, hfvS⟩ | ⟨vp, valE, hdc, hvalL, hfvS⟩
        · exact ⟨hdc.1, hReachDp, ip, fp, up, tp, un, tyE, 0#8, hUn, hTy, Or.inl ⟨rfl, bi, hfvS,
          hdc⟩⟩
        · exact ⟨hdc.1, hReachDp, ip, fp, up, tp, un, tyE, 1#8, hUn, hTy,
            Or.inr ⟨rfl, vp, valE, hfvS, hdc, hvalL⟩⟩
      · have hmemTl : (some fid, vd) ∈ tl := by
          rcases List.mem_cons.mp hmem with hEq | hTl
          · injection hEq with hfEq _; rw [hFv] at hfEq; injection hfEq with hff
            exact absurd hff.symm hEqFid
          · exact hTl
        obtain ⟨ndsTl, hTlAt, hD0, hReachTl, hRest⟩ := ih (head := np) fid hChTl hstTl vd hmemTl
        refine ⟨{ hashVal := fid0.hash, declPtr := dp, fvarIdPtr := fp, fvarName := fid0 } :: ndsTl,
          hNodeStepCur ndsTl hTlAt, ?_⟩
        have hbf : (fid0 == fid) = false := beq_eq_false_iff_ne.mpr hEqFid
        simp only [lkLctxChainLookup, hbf, Bool.false_eq_true, ↓reduceIte, ite_self]
        have hReachNp : HeapReach H_sub (Eq head) np :=
          TwoZoneReach.step (TwoZoneReach.root rfl) (Or.inl ⟨0, [dp, np], _, hNode, by simp⟩)
        have hReachHd : HeapReach H_sub (Eq head) (lkLctxChainLookup fid.hash fid ndsTl) := by
          generalize lkLctxChainLookup fid.hash fid ndsTl = dTl at hReachTl ⊢
          induction hReachTl with
          | root hr => cases hr; exact hReachNp
          | step _ he ihR => exact TwoZoneReach.step ihR he
        exact ⟨hD0, hReachHd, hRest⟩
    cases decl0 with
    | vlam ty' =>
      rcases hch with ⟨dp, np, ip, fp, up, tp, ix, fid0, un, tyE, bi, u,
        hNode, hdc, _, hFid, hUn, hTy, hFv, _, _, _, _, _, hChTl⟩
      obtain ⟨_, hosEq, _⟩ := hDetCtor hNode hcM'
      injection hosEq with hdpEq _; subst hdpEq
      have hfvS : fvSt fid0 = some (.cdecl tyE) := by
        rcases hdecM with ⟨_, _, _, hdcM, hfvM⟩ | ⟨_, _, _, _, hdcM, _, _⟩
        · obtain ⟨_, hosD, _⟩ := hDetCtor hdc (lkTwoZoneCtor_mask_iff.mp hdcM)
          injection hosD with _ h1; injection h1 with hfpEq h2; injection h2 with _ h3
          injection h3 with htpEq _; subst hfpEq; subst htpEq
          have hfEq := liveNameIn_func hwf hFid hfidM'
          have htEq := liveExprIn_func hwf hTy htyM'
          rw [hfEq, htEq]; exact hfvM
        · obtain ⟨htEq, _, _⟩ := hDetCtor hdc (lkTwoZoneCtor_mask_iff.mp hdcM); cases htEq
      exact hStep (hNode := hNode) (hFid := hFid) (hUn := hUn) (hTy := hTy) (hFv := hFv)
        (hChTl := hChTl) (Or.inl ⟨bi, hdc, hfvS⟩)
    | vlet ty' val' =>
      rcases hch with ⟨dp, np, ip, fp, up, tp, vp, ix, fid0, un, tyE, valE, u,
        hNode, hdc, _, hFid, hUn, hTy, hVal, hFv, _, _, _, _, _, _, _, _, _, hChTl⟩
      obtain ⟨_, hosEq, _⟩ := hDetCtor hNode hcM'
      injection hosEq with hdpEq _; subst hdpEq
      have hfvS : fvSt fid0 = some (.ldecl tyE valE) := by
        rcases hdecM with ⟨_, _, _, hdcM, _⟩ | ⟨_, _, vpM, valEM, hdcM, hvalM, hfvM⟩
        · obtain ⟨htEq, _, _⟩ := hDetCtor hdc (lkTwoZoneCtor_mask_iff.mp hdcM); cases htEq
        · obtain ⟨_, hosD, _⟩ := hDetCtor hdc (lkTwoZoneCtor_mask_iff.mp hdcM)
          injection hosD with _ h1; injection h1 with hfpEq h2; injection h2 with _ h3
          injection h3 with htpEq h4; injection h4 with hvpEq _
          subst hfpEq; subst htpEq; subst hvpEq
          have hfEq := liveNameIn_func hwf hFid hfidM'
          have htEq := liveExprIn_func hwf hTy htyM'
          have hvEq := liveExprIn_func hwf hVal (liveExprIn_mask_iff.mp hvalM)
          rw [hfEq, htEq, hvEq]; exact hfvM
      exact hStep (hNode := hNode) (hFid := hFid) (hUn := hUn) (hTy := hTy) (hFv := hFv)
        (hChTl := hChTl) (Or.inr ⟨vp, valE, hdc, hVal, hfvS⟩)

private theorem bd_findDecl_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k fidp fid m} {Q : Post [i64]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (hfid : LiveNameIn H fidp fid) (hmem : ∃ vd, (some fid, vd) ∈ Δ.entries)
    (hQ : ∀ decl, decl ≠ 0#64 → HeapReach H (Eq dyn.head) decl →
      ∀ (idxp fidp0 unp typ : BitVec 64) (un : LkName) (tyE : LkExpr) (dtag : BitVec 8),
        LiveNameIn H unp un → LiveExprIn H typ tyE →
        ((dtag = 0#8 ∧ ∃ bi : LkBinderInfo, fvSt fid = some (.cdecl tyE) ∧
            LkTwoZoneCtor H LkPersistMap.empty decl 0 [idxp, fidp0, unp, typ]
              [bi.toU8.toNat.toUInt8]) ∨
         (dtag = 1#8 ∧ ∃ (valp : BitVec 64) (valE : LkExpr), fvSt fid = some (.ldecl tyE valE) ∧
            LkTwoZoneCtor H LkPersistMap.empty decl 1 [idxp, fidp0, unp, typ, valp] [] ∧
            LiveExprIn H valp valE)) →
        Q (decl, ()) m) :
    lkLctxFindDeclSpec (cfg.tc + 8#64, fidp, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, _, _, _, H_real, cs, _, _, _, ngPfx, ngIdx, _, _, hH, _,
    _, _, _, _, _, _, hSub, _, _, _, _, hwf, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hmem0, _, _, _, _, hchSem, _, _, _, hstSem⟩
  have hinvR := lkTwoZoneExt_to_liveHeapInv hmem0 hcsSz
  have hinvSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hinvR hSub.1
  have hwfSub := lkHeapStrictSub_wf hSub hwf
  have hfidSub := liveNameIn_mask_iff.mp (hH ▸ hfid)
  have hfidNe : fidp ≠ 0#64 := by
    cases fid with
    | anonymous => rw [hfidSub]; decide
    | str _ _ => rcases hfidSub with ⟨_, _, hnc, _⟩; exact hnc.1
    | num _ _ => rcases hfidSub with ⟨_, _, hnc, _⟩; exact hnc.1
  dsimp only [lkLctxFindDeclSpec]
  rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hfidNe)]
  obtain ⟨vd, hvd⟩ := hmem
  obtain ⟨nds, hchainAt, hd0, hReach, idxp, fidp0, unp, typ, un, tyE, dtag, hUn, hTy, hCase⟩ :=
    bd_chain_store_entry hwfSub hinvSub fid (bd_chain_mask_rev hchSem) hstSem vd hvd
  have hlcMem : ∃ Rctx,
      (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rctx) m := by
    unfold UnivMpzBoundLeBase.msTcFixedMem lkTypeCheckerMem at hmem0; exact ⟨_, by fperm hmem0⟩
  obtain ⟨Rctx, hRctx⟩ := hlcMem
  refine ⟨LiveNatIn H_sub, fid, dyn.head, dyn.numIdx, cfg.pool, nds, Rctx,
    lkNatPairCompat_of_liveHeapInv hinvSub hSub.2.1, lkNameMemAt_det_of_wf hwfSub,
    liveNameIn_to_lkNameMemAt hinvSub hfidSub, hRctx, hchainAt, ?_⟩
  exact hQ _ hd0 (hH ▸ UnivMpzBoundLeReach.heapReach_mask_iff.mpr hReach)
    idxp fidp0 unp typ un tyE dtag
    (hH ▸ liveNameIn_mask_iff.mpr hUn) (hH ▸ liveExprIn_mask_iff.mpr hTy)
    (hCase.imp
      (fun ⟨ht0, bi, hfvS, hdc⟩ => ⟨ht0, bi, hfvS, hH ▸ lkTwoZoneCtor_mask_iff.mpr hdc⟩)
      (fun ⟨ht1, vp, vE, hfvS, hdc, hvL⟩ =>
        ⟨ht1, vp, vE, hfvS, hH ▸ lkTwoZoneCtor_mask_iff.mpr hdc,
         hH ▸ liveExprIn_mask_iff.mpr hvL⟩))

private theorem bd_ctor_cells {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k p tag objs sc m}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    (∃ hdr R0, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R0) m ∧ hdr.tag.toNat = tag) ∧
    (∀ (i : Nat) (hi : i < objs.length),
      ∃ R0, (cell64 (p + BitVec.ofNat 64 (8 + i * 8)) objs[i] ⋆ R0) m) ∧
    (∀ (b : BitVec 8), objs.length = 4 → sc = [b.toNat.toUInt8] →
      ∃ R0, (cell (t := i8) (p + 40#64) b ⋆ R0) m) := by
  rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
    hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0, _⟩
  have hinvSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub
    (lkTwoZoneExt_to_liveHeapInv hmem0 hcsSz) hSub.1
  have hcSub := lkTwoZoneCtor_mask_iff.mp (hH ▸ hc)
  obtain ⟨hdr, F0, htag, _, _, hmD⟩ := liveCtor_sep hinvSub hcSub
  refine ⟨⟨hdr, _, by fperm hmD, htag⟩, fun i hi => ?_, fun b hlen4 hsc => ?_⟩
  · exact liveCtor_field_cell64 hinvSub hcSub hi
  · have hall : ∀ u : BitVec 8, scalarToBytes i8 u = [u.toNat.toUInt8] := by decide
    rw [hlen4, hsc, ← hall b, show 8 + 4 * 8 = 40 from rfl,
      show p + BitVec.ofNat 64 40 = p + 40#64 from rfl] at hmD
    exact ⟨_, by change (bytes (p + 40#64) (scalarToBytes i8 b) ⋆ _) m; fperm hmD⟩

private theorem bd_dec_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k x m} {Q : Post [i32]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R x) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H' R A F Δ k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.rt, x, ()) m Q (fun _ _ _ _ => False) := by
  refine v2Sem_algLe_consume (R_out := R) (rc_le_add1 R x) hm extMono extFramed
    fun H_sub H_real _ R_loc _ _ hSub hFr hRc0 hmTZ hRep => ?_
  have hpayWf := v2Sem_twoZoneExt_payWf hmTZ
  have hB0 : LkHeapMpzBoundWfOnReach H_real
      (rcSupp (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) x)) :=
    ⟨hRc0.2.2.2.2.1, fun p o a s d ls c hr hp hpay =>
      hSub.2.1 p o a s d ls c (hSub.2.2.2 p o (by
        rw [bd_rcAdd1_eq R_loc cfg.R_env R x]; exact hr) hp) hpay⟩
  refine lkAlgLe_dec hFr (bd_rcAdd1_eq R_loc cfg.R_env R x ▸ hRc0) hmTZ
    fun r H_real' m' hle hsub hRc' hm' => ?_
  have hB' : LkHeapMpzBoundWfOnReach H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_subPay hRc0.1 hpayWf hB0 hRc'.2.2.2.2.1 hsub fun q hq => by
      unfold rcSupp at hq ⊢; unfold rcAdd1; omega
  obtain ⟨H_sub', hst', _, hRep'⟩ := hRep 0#64 H_real' m' hle
    (by rw [ite_eq_left rfl]; exact hRc') (by rw [ite_eq_left rfl]; exact hB') hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst' (by
    have h1 := hRep' (by ext k; simp); rw [ite_eq_left rfl] at h1; exact h1)

private theorem bd_inc_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k o m} {Q : Post []}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (ho : LkLiveObjAtH H o)
    (hQ : ∀ H' m', LkHeapExt H H' →
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H' (rcAdd1 R o) A F Δ k m' → Q () m') :
    lkIncSpec (o, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, _, _, _, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let R_tot := fun q => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
    rcFull cfg.R_env R q
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hoSub : LkLiveObjAtH H_sub o := UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mp (hH ▸ ho)
  have hoR : LkLiveObjAtH H_real o :=
    UnivTcDefEqDeltaWpBase.lkLiveObjAtH_mono_on (S := fun _ => True)
      (lkHeapStrictSub_le hSub).to_on trivial hoSub
  have hpayWf := v2Sem_twoZoneExt_payWf hmem
  refine lkAlgLe_inc hRc0 hoR hmem fun m' hle1 hRc1 hm' => ?_
  have hEq1 : rcAdd1 R_tot o =
      fun q => (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env (rcAdd1 R o) q :=
    (bd_rcAdd1_eq (fun q => UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q)
      cfg.R_env R o).symm
  let H_sub' := UnivMpzBoundLeBase.lkHeapUnionReach H_sub (H_real.incAtN o 1) (rcSupp (rcAdd1 R_tot
    o))
  have hSub' := UnivMpzBoundLeBase.lkHeapUnionReach_strictSub hSub hnd hRc1.1 hle1
    (v2Sem_mpzOnReach_incAtN hSub hwf hpayWf hmpzB hoSub)
  have hExtSub : LkHeapExt H_sub H_sub' :=
    UnivMpzBoundLeBase.lkHeapUnionReach_ext hSub (UnivTcDefEqDeltaWpRc.lkHeapExt_of_incAtN H_real o)
  exact hQ (lkHeapMaskTwoZone H_sub') m' (hH ▸ UnivMpzBoundLeReach.lkHeapExt_mask hExtSub)
    (v2Sem_repack_sameMeta extMono hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC hdisjEC hdisjBA
      hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7
      hsem8 hsem9 hle1.to_on (hEq1 ▸ hRc1) (hEq1 ▸ hSub') hm' (by ext k; simp))

private theorem bd_liveNameIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp

private theorem bd_fold_take_append (isLam remDead : Bool) (fvs : List LkExpr)
    (dNew : LkBindingDecl) (ds : List LkBindingDecl) (acc : LkExpr)
    (hLen : ds.length + 1 ≤ fvs.length) :
    lkLctxMkBindingFold isLam remDead (fvs.take (ds.length + 1)) (ds ++ [dNew]) acc =
      lkLctxMkBindingFold isLam remDead (fvs.take ds.length) ds
        (lkLctxMkBindingFold isLam remDead (fvs.take (ds.length + 1)) [dNew] acc) := by
  have haux : ∀ (prefixLen : Nat) (xs : List LkBindingDecl) (acc0 : LkExpr),
      prefixLen + 1 + xs.length ≤ fvs.length →
      lkLctxMkBindingFold isLam remDead (fvs.take (prefixLen + 1 + xs.length)) (xs ++ [dNew]) acc0 =
        lkLctxMkBindingFold isLam remDead (fvs.take (prefixLen + xs.length)) xs
          (lkLctxMkBindingFold isLam remDead (fvs.take (prefixLen + 1 +
            xs.length)) [dNew] acc0) := by
    intro prefixLen xs; induction xs generalizing prefixLen with
    | nil => intro acc0 _; rfl
    | cons d0 rest ih =>
      intro acc0 hle
      simp only [List.cons_append, lkLctxMkBindingFold, List.length_append, List.length_cons,
        List.length_nil, Nat.zero_add]
      have hRec := ih (prefixLen + 1) acc0 (by simp at hle; omega)
      have hAdd1 : prefixLen + 1 + 1 + rest.length = prefixLen + 1 + (rest.length + 1) := by omega
      have hAdd2 : prefixLen + 1 + rest.length = prefixLen + (rest.length + 1) := by omega
      rw [hAdd1, hAdd2] at hRec; rw [hRec]
      have hIdxEq : (fvs.take (prefixLen + 1 + (rest.length + 1))).length - (rest.length + 1 + 1) =
          (fvs.take (prefixLen + (rest.length + 1))).length - (rest.length + 1) := by
        rw [List.length_take, List.length_take, Nat.min_eq_left (by simp at hle; omega),
          Nat.min_eq_left (by simp at hle; omega)]
        omega
      have hTakeEq : ∀ n, n ≤ prefixLen + (rest.length + 1) →
          (fvs.take (prefixLen + 1 + (rest.length + 1))).take n =
            (fvs.take (prefixLen + (rest.length + 1))).take n := by
        intro n hn; rw [List.take_take, List.take_take, Nat.min_eq_left (by omega),
          Nat.min_eq_left (by omega)]
      have hIdxLe : (fvs.take (prefixLen + (rest.length + 1))).length - (rest.length + 1) ≤
          prefixLen + (rest.length + 1) := by
        rw [List.length_take, Nat.min_eq_left (by simp at hle; omega)]; omega
      cases d0 with
      | cdecl _ _ _ =>
        dsimp only; rw [hIdxEq, hTakeEq _ hIdxLe]
        cases isLam <;> rfl
      | ldecl _ _ _ =>
        dsimp only; rw [hIdxEq, hTakeEq _ hIdxLe]
        cases remDead <;> rfl
  have h0 := haux 0 ds acc (by omega)
  simpa only [Nat.zero_add, Nat.add_comm 1 ds.length] using h0

private theorem bd_loop_ok {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    A F Δ k0 fvars} {ps : List (BitVec 64)} {fids : List LkName} {isLam remDead}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (harr : ∀ mF, F mF → ∃ Rf, (array64 fvars ps ⋆ Rf) mF)
    (hfit : ps.length * 8 < 2 ^ 64)
    (hlen : ps.length = fids.length)
    (hmemΔ : ∀ (i : Nat) (hi : i < fids.length), ∃ vd, (some fids[i], vd) ∈ Δ.entries) :
    ∀ (n : Nat) (_hn : n ≤ ps.length) {H R curR curE m} {Q : Post [i64]},
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R curR) A F Δ k0 m →
      LiveExprIn H curR curE →
      (∀ (i : Nat) (hi : i < ps.length),
        LiveExprIn H ps[i] (.fvar (fids[i]'(by omega))) ∧ RcReachMs cfg.R_env R H ps[i]) →
      (∀ r H' m', MsStep cfg.R_env R H H' →
        ((r = 0#64 ∧ v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0
            fvSt dyn H' R A F Δ k0 m') ∨
         (r ≠ 0#64 ∧ ∃ (ds : List LkBindingDecl) (_hds : ds.length = n),
           (∀ (i : Nat) (hi : i < n),
             match fvSt (fids[i]'(by omega)), ds[i]'(by omega) with
             | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
             | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
             | _, _ => False) ∧
           LiveExprIn H' r
             (lkLctxMkBindingFold isLam remDead ((fids.map LkExpr.fvar).take n) ds curE) ∧
           v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
             H' (rcAdd1 R r) A F Δ k0 m')) → Q (r, ()) m') →
      lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsLeSpec cfg.rt (cfg.tc + 8#64) cfg.pool fvars isLam remDead
        n curR m Q := by
  intro n; induction n with
  | zero =>
    intro _ H R curR curE m Q hm hcur _ hQ
    exact hQ curR H m (msStep_refl _ _ _) (Or.inr ⟨liveExprIn_ne_zero hcur, [], rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _), hcur, hm⟩)
  | succ k ih =>
    intro hkLe H R curR curE m Q hm hcur hrel hQ
    have hkLt : k < ps.length := by omega
    have hnd0 := v2Sem_to_noDangling hm
    have hL0 := bd_live_full hm
    have hLR : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
      hL0 q (by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
    have hclR := heapClosed_reach H (rcSupp (rcFull cfg.R_env R))
    have hclRC := heapClosed_reach H (rcSupp (rcFull cfg.R_env (rcAdd1 R curR)))
    have hclHd := heapClosed_reach H (Eq dyn.head)
    have hHeadLive : LkLiveObjAtH H dyn.head := by
      rcases hm with ⟨H_sub, _, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, _, _, _, _, _, _,
        hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
      have hR := hLive dyn.head (by
        unfold rcSupp UnivTcTotalTermEnv.msLocRc UnivTcCicUnifiedWpBase.rcUnit; simp; omega)
      rcases hR with h0 | hsc | ⟨o, ho⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 dyn.head o (TwoZoneReach.root (by
          unfold rcSupp UnivTcTotalTermEnv.msLocRc UnivTcCicUnifiedWpBase.rcUnit; simp; omega)) ho⟩)
    have hArrM : ∃ Rf, (array64 fvars ps ⋆ Rf) m := by
      rcases hm with ⟨_, mF, _, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0, _⟩
      obtain ⟨Rf0, hRf0⟩ := harr mF hmF
      obtain ⟨m1, m2, hu, hd, hm1, rfl⟩ := sep_iff.mp (by fperm hmem0 : (_ ⋆ Eq mF) m)
      have hsep := sep_iff.mpr ⟨m1, mF, hu, hd, hm1, hRf0⟩
      exact ⟨_, by fperm hsep⟩
    obtain ⟨Rf0, hRf0⟩ := hArrM
    obtain ⟨Rcell, hCell⟩ := bd_array64_cell hRf0 hfit hkLt
    refine ⟨ps[k], Rcell, hCell, ?_⟩
    have hfvK := (hrel k hkLt).1
    have hfvP := liveExpr_ptr_props hfvK
    have hnotSc : ¬ (ps[k] = 0#64 ∨ isTaggedScalar ps[k] = true) := fun h =>
      h.elim hfvP.1 (fun h1 => by rw [hfvP.2.1] at h1; cases h1)
    rw [ite_eq_right hnotSc]
    have hFvCtor : ∃ fidp sc, LkTwoZoneCtor H LkPersistMap.empty ps[k] 1 [fidp] sc ∧
        LiveNameIn H fidp (fids[k]'(by omega)) := by
      rcases hfvK with ⟨fidp, hc, hfid⟩; exact ⟨fidp, _, hc, hfid⟩
    obtain ⟨fidp, _, hcFv, hFidLive⟩ := hFvCtor
    obtain ⟨⟨hdrF, RF0, hHdrF, hTagF1⟩, hFvFields, _⟩ := bd_ctor_cells hm hcFv
    have hTagF1' : hdrF.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hTagF1)
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hfvP.2.1]; decide)]
    refine ⟨hdrF, RF0, hHdrF, ?_⟩
    rw [ite_eq_right (by rw [hTagF1']; decide)]
    obtain ⟨Rfid, hFidc⟩ := hFvFields 0 (by simp)
    dsimp only [List.getElem_cons_zero] at hFidc
    have hAddr0 : ps[k] + BitVec.ofNat 64 (8 + 0 * 8) =
        ps[k] + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) := by
      rw [BitVec.add_assoc]; rfl
    refine ⟨fidp, Rfid, by rw [← hAddr0]; exact hFidc, ?_⟩
    refine bd_findDecl_spec hm hFidLive (hmemΔ k (by omega))
      fun decl hd0 hReachD idxp fidp0 unp typ un tyE dtag hUn hTy hCase => ?_
    rw [ite_eq_right hd0]
    have hLiftRel : ∀ {H1}, MsStep cfg.R_env R H H1 →
        ∀ (i : Nat) (hi : i < ps.length),
          LiveExprIn H1 ps[i] (.fvar (fids[i]'(by omega))) ∧ RcReachMs cfg.R_env R H1 ps[i] := by
      intro H1 hst i hi
      have hfpR := liveFootprint_reach hnd0 hLR
      exact ⟨liveExprIn_mono_on hst hclR (hrel i hi).2 (hrel i hi).1,
        UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpR.2, hfpR.1⟩
          hst (fun _ h => TwoZoneReach.root h) _ (hrel i hi).2⟩
    have hStepFold : ∀ (dNew : LkBindingDecl) (nextE : LkExpr) (nextR : BitVec 64)
        (H_next : LkHeapMap) (m_next : Mem 64),
        MsStep cfg.R_env R H H_next →
        (match fvSt (fids[k]'(by omega)), dNew with
         | some (.cdecl ty0), .cdecl _ ty' _ => ty' = ty0
         | some (.ldecl ty0 val0), .ldecl _ ty' val' => ty' = ty0 ∧ val' = val0
         | _, _ => False) →
        lkLctxMkBindingFold isLam remDead ((fids.map LkExpr.fvar).take (k + 1)) [dNew] curE =
          nextE →
        v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H_next (rcAdd1 R nextR) A F Δ k0 m_next →
        LiveExprIn H_next nextR nextE →
        lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
          lkExprLowerLooseBVarsLeSpec cfg.rt (cfg.tc + 8#64) cfg.pool fvars isLam remDead
          k nextR m_next Q := by
      intro dNew nextE nextR H_next m_next hstN hMatchN hOneEq hmN hnextL
      refine ih (by omega) hmN hnextL (hLiftRel hstN) fun r Hfin mfin hstF hresF => ?_
      have hstAll := msStep_trans hnd0 hLR hstN hstF
      rcases hresF with ⟨rfl, hmFin⟩ | ⟨hr0, ds, hdsLen, hdsMatch, hrLive, hmFin⟩
      · exact hQ 0#64 Hfin mfin hstAll (Or.inl ⟨rfl, hmFin⟩)
      · refine hQ r Hfin mfin hstAll (Or.inr ⟨hr0, ds ++ [dNew], by simp [hdsLen], ?_, ?_, hmFin⟩)
        · intro i hi
          by_cases hik : i < k
          · rw [List.getElem_append_left (by omega)]; exact hdsMatch i hik
          · have heq : i = k := by omega
            subst heq; rw [List.getElem_append_right (by omega)]
            simpa [hdsLen] using hMatchN
        · have hFA := bd_fold_take_append isLam remDead (fids.map LkExpr.fvar) dNew ds curE
            (by simp; omega)
          rw [hdsLen] at hFA; rw [hFA, hOneEq]; exact hrLive
    have hbvK : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hTakeK : ((fids.map LkExpr.fvar).take (k + 1)).take
        (((fids.map LkExpr.fvar).take (k + 1)).length - 1) = (fids.map LkExpr.fvar).take k := by
      rw [List.length_take, List.length_map, Nat.min_eq_left (by omega), Nat.add_sub_cancel,
        List.take_take, Nat.min_eq_left (Nat.le_succ k)]
    rcases hCase with ⟨rfl, bi, hfvS, hdc⟩ | ⟨rfl, valp, valE, hfvS, hdc, hVal⟩
    · obtain ⟨⟨hdrD, Rd, hHdrD, hDtag⟩, hFields, _⟩ := bd_ctor_cells hm hdc
      have hDtag0 : hdrD.tag = 0#8 := BitVec.eq_of_toNat_eq (by simpa using hDtag)
      obtain ⟨Ru, hCu⟩ := hFields 2 (by simp)
      obtain ⟨Rt, hCt⟩ := hFields 3 (by simp)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hCu hCt
      refine ⟨unp, Ru, by simpa only [show decl + BitVec.ofNat 64 (8 + 2 * 8) =
          decl + 8#64 + ((2#32 : BitVec 32).setWidth 64 <<< 3) by rw [BitVec.add_assoc]; rfl]
          using hCu,
        typ, Rt, by simpa only [show decl + BitVec.ofNat 64 (8 + 3 * 8) =
          decl + 8#64 + ((3#32 : BitVec 32).setWidth 64 <<< 3) by rw [BitVec.add_assoc]; rfl]
          using hCt, ?_⟩
      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hdc.2.1]; decide)]
      refine ⟨hdrD, Rd, hHdrD, ?_⟩
      rw [ite_eq_right (by rw [hDtag0]; decide)]
      refine bd_abs_spec hm extMono extFramed hTy harr hfit hlen (fun i hi => (hrel i hi).1)
        (by rw [hbvK]; omega) fun at0 H1 m1 hst01 hLeHd1 hres1 => ?_
      have hst01R : MsStep cfg.R_env R H H1 := hst01.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
      rcases hres1 with ⟨rfl, hm1⟩ | ⟨ha0, hat1, hm1⟩
      · rw [ite_eq_left rfl]
        exact bd_dec_spec hm1 extMono extFramed fun _ H2 m2 hst12 hm2 =>
          hQ 0#64 H2 m2 (msStep_trans hnd0 hLR hst01R hst12) (Or.inl ⟨rfl, hm2⟩)
      · rw [ite_eq_right ha0]
        have hdc1 : LkTwoZoneCtor H1 LkPersistMap.empty decl 0 [idxp, fidp0, unp, typ]
            [bi.toU8.toNat.toUInt8] :=
          lkTwoZoneCtor_monoOn hLeHd1.to_lkHeapMonoOn hReachD hdc
        obtain ⟨_, _, hBiCell1⟩ := bd_ctor_cells hm1 hdc1
        obtain ⟨Rbi, hBiC1⟩ := hBiCell1 bi.toU8 rfl rfl
        refine ⟨bi.toU8, Rbi, by
          rw [show decl + 8#64 + (32#32 : BitVec 32).setWidth 64 = decl + 40#64 by
            rw [BitVec.add_assoc]; rfl]; exact hBiC1, ?_⟩
        have hUnReach : HeapReach H (Eq dyn.head) unp :=
          TwoZoneReach.step hReachD (Or.inl ⟨0, [idxp, fidp0, unp, typ], _, hdc, by simp⟩)
        have hUn1 : LiveNameIn H1 unp un := liveNameIn_mono_on hLeHd1 hclHd hUnReach hUn
        have hCur1 : LiveExprIn H1 curR curE :=
          liveExprIn_mono_on hst01 hclRC
            (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hcur
        refine bd_inc_spec hm1 extMono (bd_liveNameIn_liveObjAt hUn1)
          fun H2 m2 hext12 hm2 => ?_
        have hRot : rcAdd1 (rcAdd1 (rcAdd1 R curR) at0) unp =
            rcAdd1 (rcAdd1 (rcAdd1 R unp) at0) curR := by
          funext q; unfold rcAdd1; by_cases h1 : q = curR <;> by_cases h2 : q = at0 <;>
            by_cases h3 : q = unp <;> simp [h1, h2, h3] <;> omega
        have hNotLam : (if !isLam then 7 else 6) = (if isLam then 6 else 7) ∧
            (if !isLam then (31#32 : BitVec 32) else 29#32) =
              (if isLam then 29#32 else 31#32) := by cases isLam <;> simp
        rw [← hNotLam.1, ← hNotLam.2]
        refine bd_mkBinder_spec (ro := ro) (extInv := extInv) (!isLam) (hRot ▸ hm2) extMono
          extFramed (liveNameIn_mono hext12.1 hUn1) (liveExprIn_mono hext12.1 hat1)
          (liveExprIn_mono hext12.1 hCur1) fun nr H3 m3 hst23 hres3 => ?_
        have hst02R := msStep_trans hnd0 hLR hst01R (msStep_of_heapExt hext12)
        have hst03R := msStep_trans hnd0 hLR hst02R hst23
        rcases hres3 with ⟨rfl, hm3⟩ | ⟨hnr0, hnrLive, hm3⟩
        · rw [ite_eq_left rfl]; exact hQ 0#64 H3 m3 hst03R (Or.inl ⟨rfl, hm3⟩)
        · rw [ite_eq_right hnr0]
          have hnrLive' : LiveExprIn H3 nr
              (if isLam then .lam un (tyE.abstractPure 0 ((fids.map LkExpr.fvar).take k)) curE bi
               else .forallE un (tyE.abstractPure 0 ((fids.map LkExpr.fvar).take k)) curE bi) := by
            rw [hbvK] at hnrLive; cases isLam <;> simpa using hnrLive
          exact hStepFold (.cdecl un tyE bi) _ nr H3 m3 hst03R (by rw [hfvS])
            (by simp only [lkLctxMkBindingFold, List.length_nil, Nat.zero_add, hTakeK])
            hm3 hnrLive'
    · obtain ⟨⟨hdrD, Rd, hHdrD, hDtag⟩, hFields, _⟩ := bd_ctor_cells hm hdc
      have hDtag1 : hdrD.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hDtag)
      obtain ⟨Ru, hCu⟩ := hFields 2 (by simp)
      obtain ⟨Rt, hCt⟩ := hFields 3 (by simp)
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hCu hCt
      refine ⟨unp, Ru, by simpa only [show decl + BitVec.ofNat 64 (8 + 2 * 8) =
          decl + 8#64 + ((2#32 : BitVec 32).setWidth 64 <<< 3) by rw [BitVec.add_assoc]; rfl]
          using hCu,
        typ, Rt, by simpa only [show decl + BitVec.ofNat 64 (8 + 3 * 8) =
          decl + 8#64 + ((3#32 : BitVec 32).setWidth 64 <<< 3) by rw [BitVec.add_assoc]; rfl]
          using hCt, ?_⟩
      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hdc.2.1]; decide)]
      refine ⟨hdrD, Rd, hHdrD, ?_⟩
      rw [ite_eq_left (by rw [hDtag1]; rfl)]
      have hUnReach : HeapReach H (Eq dyn.head) unp :=
        TwoZoneReach.step hReachD (Or.inl ⟨1, [idxp, fidp0, unp, typ, valp], _, hdc, by simp⟩)
      have hValReach : HeapReach H (Eq dyn.head) valp :=
        TwoZoneReach.step hReachD (Or.inl ⟨1, [idxp, fidp0, unp, typ, valp], _, hdc, by simp⟩)
      have hContLet : ∀ (keep : BitVec 32) (m7 : Mem 64),
          (keep = 0#32 → remDead = true ∧ curE.hasLooseBVar 0 = false) →
          (keep ≠ 0#32 → remDead = false ∨ curE.hasLooseBVar 0 = true) →
          v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
            H (rcAdd1 R curR) A F Δ k0 m7 →
          (if keep ≠ 0#32 then
             lkExprAbstractLeSpec (cfg.rt, cfg.pool, typ, BitVec.ofNat 64 k, fvars, ()) m7
               (fun (atype, ()) m8 =>
                 if atype = 0#64 then
                   lkDecExtCoreSpec (cfg.rt, curR, ()) m8 (fun _ m9 => Q (0#64, ()) m9)
                     (fun _ _ _ _ => False)
                 else
                   lkCtorGetSpec (decl, 4#32, ()) m8
                     (fun (dval, ()) m9 =>
                       lkExprAbstractLeSpec (cfg.rt, cfg.pool, dval, BitVec.ofNat 64 k, fvars, ())
                         m9 (fun (aval, ()) m10 =>
                           if aval = 0#64 then
                             lkDecExtCoreSpec (cfg.rt, atype, ()) m10
                               (fun _ m11 =>
                                 lkDecExtCoreSpec (cfg.rt, curR, ()) m11
                                   (fun _ m12 => Q (0#64, ()) m12) (fun _ _ _ _ => False))
                               (fun _ _ _ _ => False)
                           else
                             lkIncSpec (unp, ()) m10
                               (fun () m11 =>
                                 lkExprMkLetExtSpec (cfg.rt, unp, atype, aval, curR, 0#32, ()) m11
                                   (fun (nextR, ()) m12 =>
                                     if nextR = 0#64 then Q (0#64, ()) m12
                                     else
                                       lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec
                                         lkExprHasLooseBVarRcSpec lkExprLowerLooseBVarsLeSpec
                                         cfg.rt (cfg.tc + 8#64) cfg.pool fvars isLam remDead
                                         k nextR m12 Q)
                                   (fun _ _ _ _ => False))
                               (fun _ _ _ _ => False))
                         (fun _ _ _ _ => False))
                     (fun _ _ _ _ => False))
               (fun _ _ _ _ => False)
           else
             lkExprLowerLooseBVarsLeSpec (cfg.rt, curR, 1#64, 1#64, ()) m7
               (fun (nextR, ()) m8 =>
                 if nextR = 0#64 then
                   lkDecExtCoreSpec (cfg.rt, curR, ()) m8 (fun _ m9 => Q (0#64, ()) m9)
                     (fun _ _ _ _ => False)
                 else
                   lkDecExtCoreSpec (cfg.rt, curR, ()) m8
                     (fun _ m9 =>
                       lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
                         lkExprLowerLooseBVarsLeSpec cfg.rt (cfg.tc + 8#64) cfg.pool fvars isLam
                         remDead k nextR m9 Q)
                     (fun _ _ _ _ => False))
               (fun _ _ _ _ => False)) := by
        intro keep m7 hK0 hK1 hm7
        by_cases hkNe : keep ≠ 0#32
        · rw [ite_eq_left hkNe]
          have hNotDead : (remDead && !(curE.hasLooseBVar 0)) = false := by
            rcases hK1 hkNe with hF | hT
            · simp [hF]
            · simp [hT]
          refine bd_abs_spec hm7 extMono extFramed hTy harr hfit hlen (fun i hi => (hrel i hi).1)
            (by rw [hbvK]; omega) fun at0 H1 m8 hst01 hLeHd1 hres1 => ?_
          have hst01R : MsStep cfg.R_env R H H1 := hst01.anti (heapReach_mono_root fun q hq => by
            unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
          rcases hres1 with ⟨rfl, hm8⟩ | ⟨ha0, hat1, hm8⟩
          · dsimp only; rw [ite_eq_left rfl]
            exact bd_dec_spec hm8 extMono extFramed fun _ H2 m9 hst12 hm9 =>
              hQ 0#64 H2 m9 (msStep_trans hnd0 hLR hst01R hst12) (Or.inl ⟨rfl, hm9⟩)
          · dsimp only; rw [ite_eq_right ha0]
            have hdc1 : LkTwoZoneCtor H1 LkPersistMap.empty decl 1 [idxp, fidp0, unp, typ,
              valp] [] :=
              lkTwoZoneCtor_monoOn hLeHd1.to_lkHeapMonoOn hReachD hdc
            obtain ⟨_, hFields1, _⟩ := bd_ctor_cells hm8 hdc1
            obtain ⟨Rv1, hCv1⟩ := hFields1 4 (by simp)
            dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hCv1
            have hAddr4 : decl + BitVec.ofNat 64 (8 + 4 * 8) =
                decl + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) := by
              rw [BitVec.add_assoc]; rfl
            refine ⟨valp, Rv1, by rw [← hAddr4]; exact hCv1, ?_⟩
            have hVal1 : LiveExprIn H1 valp valE := liveExprIn_mono_on hLeHd1 hclHd hValReach hVal
            have hUn1 : LiveNameIn H1 unp un := liveNameIn_mono_on hLeHd1 hclHd hUnReach hUn
            have hCur1 : LiveExprIn H1 curR curE :=
              liveExprIn_mono_on hst01 hclRC
                (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hcur
            have hclHd1 := heapClosed_reach H1 (Eq dyn.head)
            have hcl1At := heapClosed_reach H1 (rcSupp (rcFull cfg.R_env (rcAdd1 (rcAdd1 R curR)
              at0)))
            refine bd_abs_spec hm8 extMono extFramed hVal1 harr hfit hlen
              (fun i hi => (hLiftRel hst01R i hi).1) (by rw [hbvK]; omega)
              fun av H2 m10 hst12 hLeHd2 hres2 => ?_
            have hst12R : MsStep cfg.R_env R H1 H2 := hst12.anti (heapReach_mono_root fun q hq => by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
            have hst02R := msStep_trans hnd0 hLR hst01R hst12R
            rcases hres2 with ⟨rfl, hm10⟩ | ⟨hav0, hav2, hm10⟩
            · rw [ite_eq_left rfl]
              exact bd_dec_spec hm10 extMono extFramed fun _ H3 m11 hst23 hm11 =>
                bd_dec_spec hm11 extMono extFramed fun _ H4 m12 hst34 hm12 =>
                  hQ 0#64 H4 m12
                    (msStep_trans hnd0 hLR hst02R (msStep_trans (v2Sem_to_noDangling hm10)
                      (fun q hq => bd_live_full hm10 q
                        (by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega))
                      (hst23.anti (heapReach_mono_root fun q hq => by
                        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)) hst34))
                    (Or.inl ⟨rfl, hm12⟩)
            · rw [ite_eq_right hav0]
              have hUnReach1 : HeapReach H1 (Eq dyn.head) unp := by
                have hfpH := liveFootprint_reach hnd0 (fun q (hq : Eq dyn.head q) => by
                  cases hq; exact hHeadLive)
                exact UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpH.2, hfpH.1⟩
                  hLeHd1 (fun _ h => TwoZoneReach.root h) _ hUnReach
              have hUn2 : LiveNameIn H2 unp un := liveNameIn_mono_on hLeHd2 hclHd1 hUnReach1 hUn1
              have hat2 : LiveExprIn H2 at0 (tyE.abstractPure 0 ((fids.map LkExpr.fvar).take
                (BitVec.ofNat 64 k).toNat)) :=
                liveExprIn_mono_on hst12 hcl1At
                  (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hat1
              have hCur2 : LiveExprIn H2 curR curE :=
                liveExprIn_mono_on hst12 hcl1At
                  (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hCur1
              refine bd_inc_spec hm10 extMono (bd_liveNameIn_liveObjAt hUn2)
                fun H3 m11 hext23 hm11 => ?_
              have hRot4 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R curR) at0) av) unp =
                  rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R unp) at0) av) curR := by
                funext q; unfold rcAdd1
                by_cases h1 : q = curR <;> by_cases h2 : q = at0 <;>
                  by_cases h3 : q = av <;> by_cases h4 : q = unp <;>
                  simp [h1, h2, h3, h4] <;> omega
              refine bd_mkLet_spec (ro := ro) (extInv := extInv) (hRot4 ▸ hm11) extMono extFramed
                (liveNameIn_mono hext23.1 hUn2) (liveExprIn_mono hext23.1 hat2)
                (liveExprIn_mono hext23.1 hav2) (liveExprIn_mono hext23.1 hCur2)
                fun nr H4 m12 hst34 hres4 => ?_
              have hst04R := msStep_trans hnd0 hLR (msStep_trans hnd0 hLR hst02R (msStep_of_heapExt
                hext23)) hst34
              rcases hres4 with ⟨rfl, hm12⟩ | ⟨hnr0, hnrLive, hm12⟩
              · rw [ite_eq_left rfl]; exact hQ 0#64 H4 m12 hst04R (Or.inl ⟨rfl, hm12⟩)
              · rw [ite_eq_right hnr0]
                rw [hbvK] at hnrLive
                exact hStepFold (.ldecl un tyE valE) _ nr H4 m12 hst04R (by rw [hfvS]; exact ⟨rfl,
                  rfl⟩)
                  (by simp only [lkLctxMkBindingFold, List.length_nil, Nat.zero_add, hNotDead,
                        Bool.false_eq_true, ↓reduceIte, hTakeK])
                  hm12 hnrLive
        · rw [ite_eq_right hkNe]
          have hkeep0 : keep = 0#32 := Classical.byContradiction hkNe
          obtain ⟨hRemT, hNoB0⟩ := hK0 hkeep0
          refine bd_low_spec hm7 extMono extFramed hcur fun nr H1 m8 hst01 hres1 => ?_
          have hst01R : MsStep cfg.R_env R H H1 := hst01.anti (heapReach_mono_root fun q hq => by
            unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
          rcases hres1 with ⟨rfl, hm8⟩ | ⟨hnr0, hnrLive, hm8⟩
          · dsimp only; rw [ite_eq_left rfl]
            exact bd_dec_spec hm8 extMono extFramed fun _ H2 m9 hst12 hm9 =>
              hQ 0#64 H2 m9 (msStep_trans hnd0 hLR hst01R hst12) (Or.inl ⟨rfl, hm9⟩)
          · dsimp only; rw [ite_eq_right hnr0]
            have hSwap : rcAdd1 (rcAdd1 R curR) nr = rcAdd1 (rcAdd1 R nr) curR := by
              funext q; unfold rcAdd1; by_cases h1 : q = curR <;> by_cases h2 : q = nr <;>
                simp [h1, h2] <;> omega
            refine bd_dec_spec (ro := ro) (extInv := extInv) (hSwap ▸ hm8) extMono extFramed
              fun _ H2 m9 hst12 hm9 => ?_
            have hst02R := msStep_trans hnd0 hLR hst01R (hst12.anti (heapReach_mono_root fun q hq =>
              by
              unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega))
            have hnrLive2 : LiveExprIn H2 nr (curE.lowerLooseBVarsPure 1 1) :=
              liveExprIn_mono_on hst12 (heapClosed_reach H1 _)
                (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega))
                (by simpa using hnrLive)
            exact hStepFold (.ldecl un tyE valE) (curE.lowerLooseBVarsPure 1 1) nr H2 m9 hst02R
              (by rw [hfvS]; exact ⟨rfl, rfl⟩)
              (by simp only [lkLctxMkBindingFold, hRemT, hNoB0, Bool.not_false, Bool.and_self,
                    ↓reduceIte])
              hm9 hnrLive2
      cases hRD : remDead with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simpa only [hRD] using
          hContLet 1#32 m (fun h => absurd h (by decide)) (fun _ => Or.inl hRD) hm
      | true =>
        simp only [↓reduceIte]
        refine bd_hasBVar_spec hm hcur fun has0 m7 hres7 hm7 => ?_
        by_cases h2 : has0 = 2#32
        · rw [ite_eq_left h2]
          exact bd_dec_spec hm7 extMono extFramed fun _ H1 m8 hst01 hm8 =>
            hQ 0#64 H1 m8 hst01 (Or.inl ⟨rfl, hm8⟩)
        · rw [ite_eq_right h2]
          have hEq : has0 = if curE.hasLooseBVar 0 then 1#32 else 0#32 := by
            simpa using hres7.resolve_right h2
          simpa only [hRD] using hContLet has0 m7
            (fun h0 => ⟨hRD, by
              cases hb : curE.hasLooseBVar 0 <;> simp [hb] at hEq <;> simp [hEq] at h0; rfl⟩)
            (fun hne => Or.inr (by
              cases hb : curE.hasLooseBVar 0 <;> simp [hb] at hEq <;> simp [hEq] at hne; rfl))
            hm7

private theorem bd_mkBinding_core {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A_base F_base A F Δ k0 data sz cap capB} {ps : List (BitVec 64)} {fids : List LkName}
    {bodyP bodyE flags m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ps A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k0 m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hbody : LiveExprIn H bodyP bodyE)
    (hlen : ps.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ps.length),
      LiveExprIn H ps[i] (.fvar (fids[i]'(by omega))) ∧ RcReachMs cfg.R_env R H ps[i])
    (hmemΔ : ∀ (i : Nat) (hi : i < fids.length), ∃ vd, (some fids[i], vd) ∈ Δ.entries)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((r = 0#64 ∧ (m'.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k0 m')) ∨
       (r ≠ 0#64 ∧ ∃ (ds : List LkBindingDecl) (_hds : ds.length = fids.length),
         (∀ (i : Nat) (hi : i < fids.length),
           match fvSt fids[i], ds[i]'(by omega) with
           | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
           | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
           | _, _ => False) ∧
         LiveExprIn H' r
           (lkLctxMkBindingFold (decide ((flags &&& 1#32) ≠ 0#32))
             (decide ((flags &&& 2#32) ≠ 0#32)) (fids.map LkExpr.fvar) ds
             (bodyE.abstractPure 0 (fids.map LkExpr.fvar))) ∧
         (m'.inter ro.mem = ∅ →
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
             H' (rcAdd1 R r) A F Δ k0 m'))) → Q (r, ()) m') :
    lkLctxMkBindingExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
      lkExprLowerLooseBVarsLeSpec (cfg.rt, cfg.tc + 8#64, sz, data, bodyP, flags, ()) m Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkLctxMkBindingExtSpec]
  have hbody0 : bodyP ≠ 0#64 := liveExprIn_ne_zero hbody
  rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hbody0)]
  have hmNR := v2Sem_drop_ro hm
  have hnd0 := v2Sem_to_noDangling hmNR
  have hL0 := bd_live_full hmNR
  have hclR := heapClosed_reach H (rcSupp (rcFull cfg.R_env R))
  have hszLen : sz.toNat = ps.length := htok.1
  have hfit : ps.length * 8 < 2 ^ 64 := by
    rcases htok with ⟨_, hle, hcapMax, _, _⟩; omega
  have harrF : ∀ mF, F mF → ∃ Rf, (array64 data ps ⋆ Rf) mF := by
    intro mF hmF
    by_cases hd0 : data = 0#64
    · obtain ⟨_, _, _, hps0, _, _⟩ := htok.2.2.2.1 hd0
      rw [hps0]; exact ⟨F, by simp only [array64_nil, emp_sep]; exact hmF⟩
    · obtain ⟨_, _, _, _, _, _, hF⟩ := htok.2.2.2.2 hd0
      rw [hF] at hmF; unfold UnivTcWhnfDeepWpBase.u64VecMem at hmF; exact ⟨_, by fperm hmF⟩
  have hValSpec : lkLctxValidateFvarsSpec (cfg.tc + 8#64, sz, data, ()) m
      (fun (ok, ()) m1 =>
        if ok = 0#32 then Q (0#64, ()) m1
        else
          ∃ (pool : BitVec 64) (Rp : Mem 64 → Prop),
            (cell64 (cfg.tc + 8#64 + 16#64) pool ⋆ Rp) m1 ∧
            lkExprAbstractLeSpec (cfg.rt, pool, bodyP, sz, data, ()) m1
              (fun (r0, ()) m2 =>
                if r0 = 0#64 then Q (0#64, ()) m2
                else
                  lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
                    lkExprLowerLooseBVarsLeSpec cfg.rt (cfg.tc + 8#64) pool data
                    (decide ((flags &&& 1#32) ≠ 0#32)) (decide ((flags &&& 2#32) ≠ 0#32))
                    sz.toNat r0 m2 Q)
              (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
    rcases hmNR.to_memSafe with ⟨H0, hm0, hH0⟩
    dsimp only [lkLctxValidateFvarsSpec]
    rw [ite_eq_right cfg.tc8Ne]
    have hRun : ∀ (ok : BitVec 32),
        if ok = 0#32 then Q (0#64, ()) m
        else
          ∃ (pool : BitVec 64) (Rp : Mem 64 → Prop),
            (cell64 (cfg.tc + 8#64 + 16#64) pool ⋆ Rp) m ∧
            lkExprAbstractLeSpec (cfg.rt, pool, bodyP, sz, data, ()) m
              (fun (r0, ()) m2 =>
                if r0 = 0#64 then Q (0#64, ()) m2
                else
                  lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
                    lkExprLowerLooseBVarsLeSpec cfg.rt (cfg.tc + 8#64) pool data
                    (decide ((flags &&& 1#32) ≠ 0#32)) (decide ((flags &&& 2#32) ≠ 0#32))
                    sz.toNat r0 m2 Q)
              (fun _ _ _ _ => False) := by
      intro ok; by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0]
        exact hQ 0#64 H m (msStep_refl _ _ _) (Or.inl ⟨rfl, fun _ => hm⟩)
      · rw [ite_eq_right hok0]
        have hPoolM : ∃ Rp, (cell64 (cfg.tc + 8#64 + 16#64) cfg.pool ⋆ Rp) m := by
          rcases hmNR with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0, _⟩
          unfold UnivMpzBoundLeBase.msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem0
          exact ⟨_, by fperm hmem0⟩
        obtain ⟨Rp, hRp⟩ := hPoolM
        refine ⟨cfg.pool, Rp, hRp, ?_⟩
        refine bd_abs_spec hmNR extMono extFramed hbody harrF hfit hlen (fun i hi => (hrel i hi).1)
          (by omega) fun r0 H1 m1 hst01 _ hres1 => ?_
        rcases hres1 with ⟨rfl, hm1⟩ | ⟨hr0, hr0Live, hm1⟩
        · dsimp only; rw [ite_eq_left rfl]
          exact hQ 0#64 H1 m1 hst01 (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm1 hD⟩)
        · dsimp only; rw [ite_eq_right hr0]
          have hTakeAll : (fids.map LkExpr.fvar).take sz.toNat = fids.map LkExpr.fvar := by
            rw [hszLen, hlen]; exact List.take_of_length_le (by simp)
          rw [hTakeAll] at hr0Live
          have hrel1 : ∀ (i : Nat) (hi : i < ps.length),
              LiveExprIn H1 ps[i] (.fvar (fids[i]'(by omega))) ∧
                RcReachMs cfg.R_env R H1 ps[i] := by
            intro i hi
            have hfp0 := liveFootprint_reach hnd0 hL0
            exact ⟨liveExprIn_mono_on hst01 hclR (hrel i hi).2 (hrel i hi).1,
              UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩
                hst01 (fun _ h => TwoZoneReach.root h) _ (hrel i hi).2⟩
          refine bd_loop_ok (ro := ro) (extInv := extInv) extMono extFramed harrF hfit hlen hmemΔ
            sz.toNat (by omega) hm1 hr0Live hrel1 fun r H2 m2 hst12 hres2 => ?_
          have hst02 := msStep_trans hnd0 hL0 hst01 hst12
          rcases hres2 with ⟨rfl, hm2⟩ | ⟨hr2, ds, hdsLen, hdsMatch, hr2Live, hm2⟩
          · exact hQ 0#64 H2 m2 hst02 (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm2 hD⟩)
          · rw [hTakeAll] at hr2Live
            exact hQ r H2 m2 hst02 (Or.inr ⟨hr2, ds, by omega,
              fun i hi => hdsMatch i (by omega), hr2Live, fun hD => v2Sem_add_ro hm2 hD⟩)
    by_cases hsz0 : sz = 0#64
    · rw [ite_eq_left hsz0]; exact hRun 1#32
    · rw [ite_eq_right hsz0]
      by_cases hd0 : data = 0#64
      · rw [ite_eq_left hd0]; exact hRun 0#32
      · rw [ite_eq_right hd0]
        have hmNR0 := hmNR
        rcases hmNR with ⟨H_sub, mF, _, _, H_real, _, _, _, _, _, _, _, _, hH, _, hmF, _, _, _,
          _, _, hSub, _, _, _, _, _, _, _, _, _, hcsSz, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hmem0, _⟩
        have hArrM : ∃ Rarr, (array64 data ps ⋆ Rarr) m := by
          obtain ⟨Rf0, hRf0⟩ := harrF mF hmF
          obtain ⟨m1, m2, hu, hd, hm1, rfl⟩ := sep_iff.mp (by fperm hmem0 : (_ ⋆ Eq mF) m)
          have hsep := sep_iff.mpr ⟨m1, mF, hu, hd, hm1, hRf0⟩
          exact ⟨_, by fperm hsep⟩
        obtain ⟨Rarr, hRarr⟩ := hArrM
        refine ⟨ps, Rarr, hszLen.symm, hfit, hRarr, ?_⟩
        suffices ∀ (xs : List (BitVec 64)),
            (∀ p ∈ xs, ∃ fid, LiveExprIn H p (.fvar fid) ∧ ∃ vd, (some fid, vd) ∈ Δ.entries) →
            lkLctxValidateFvarsList (cfg.tc + 8#64) xs m (fun (ok, ()) m1 =>
              if ok = 0#32 then Q (0#64, ()) m1
              else
                ∃ (pool : BitVec 64) (Rp : Mem 64 → Prop),
                  (cell64 (cfg.tc + 8#64 + 16#64) pool ⋆ Rp) m1 ∧
                  lkExprAbstractLeSpec (cfg.rt, pool, bodyP, sz, data, ()) m1
                    (fun (r0, ()) m2 =>
                      if r0 = 0#64 then Q (0#64, ()) m2
                      else
                        lkLctxMkBindingLoopExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarRcSpec
                          lkExprLowerLooseBVarsLeSpec cfg.rt (cfg.tc + 8#64) pool data
                          (decide ((flags &&& 1#32) ≠ 0#32)) (decide ((flags &&& 2#32) ≠ 0#32))
                          sz.toNat r0 m2 Q)
                    (fun _ _ _ _ => False)) from
          this ps fun p hp => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
            exact ⟨fids[i]'(by omega), (hrel i hi).1, hmemΔ i (by omega)⟩
        intro xs; induction xs with
        | nil => intro _; exact hRun 1#32
        | cons a rest ih =>
          intro hall
          obtain ⟨fid, haE, hmemA⟩ := hall a List.mem_cons_self
          dsimp only [lkLctxValidateFvarsList, TypeChecker.EngineWpState.lkCps,
            lkLctxFindDeclFvarSpec]
          have haP := liveExpr_ptr_props haE
          have hnotBad : ¬ (cfg.tc + 8#64 = 0#64 ∨ a = 0#64 ∨ isTaggedScalar a = true) := fun h =>
            h.elim cfg.tc8Ne (fun h1 => h1.elim haP.1 (fun h2 => by rw [haP.2.1] at h2; cases h2))
          rw [ite_eq_right hnotBad]
          rcases haE with ⟨fidp, hcA, hfidA⟩
          obtain ⟨⟨hdrA, RA0, hHdrA, hTagA⟩, hAFields, _⟩ := bd_ctor_cells hmNR0 hcA
          have hTagA1 : hdrA.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hTagA)
          refine ⟨hdrA, RA0, hHdrA, ?_⟩
          rw [ite_eq_right (by rw [hTagA1]; decide)]
          obtain ⟨RfidA, hFidAc⟩ := hAFields 0 (by simp)
          dsimp only [List.getElem_cons_zero] at hFidAc
          refine ⟨fidp, RfidA, hFidAc, ?_⟩
          refine bd_findDecl_spec hmNR0 hfidA hmemA fun decl hdNe _ _ _ _ _ _ _ _ _ _ _ => ?_
          dsimp only; rw [ite_eq_right hdNe]
          exact ih fun q hq => hall q (List.mem_cons_of_mem _ hq)
  exact hValSpec

public section

/-- General exact-RC `lk_lctx_mk_pi` directly in `semAt Γ1b kb` on `v2TcSemInvB` + `ObjVecTok`
(ZERO `LkExprBindFastOk` restriction!). -/
theorem v2Sem_lctxMkPi_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ1b : CodeSpecEnv} {kb : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A_base F_base A F Δ k0 data sz cap capB} {ps : List (BitVec 64)} {fids : List LkName}
    {bodyP bodyE remDead m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ps A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k0 m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hbody : LiveExprIn H bodyP bodyE)
    (hlen : ps.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ps.length),
      LiveExprIn H ps[i] (.fvar (fids[i]'(by omega))) ∧ RcReachMs cfg.R_env R H ps[i])
    (hmemΔ : ∀ (i : Nat) (hi : i < fids.length), ∃ vd, (some fids[i], vd) ∈ Δ.entries)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((r = 0#64 ∧ (m'.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k0 m')) ∨
       (r ≠ 0#64 ∧ ∃ (ds : List LkBindingDecl) (_hds : ds.length = fids.length),
         (∀ (i : Nat) (hi : i < fids.length),
           match fvSt fids[i], ds[i]'(by omega) with
           | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
           | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
           | _, _ => False) ∧
         LiveExprIn H' r
           (lkLctxMkBindingFold false (decide (remDead ≠ 0#32)) (fids.map LkExpr.fvar) ds
             (bodyE.abstractPure 0 (fids.map LkExpr.fvar))) ∧
         (m'.inter ro.mem = ∅ →
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
             H' (rcAdd1 R r) A F Δ k0 m'))) → Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kb
      "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, sz, data, bodyP, remDead, ()) m Q (fun _ _ _ _ => False) := by
  have hExtMem : ("lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], [i64]) ∈
      lkSfTcEngineSccMod.externs.map Extern.sig := List.mem_of_elem_eq_true (by t_kernel_rfl)
  have hNotScc : "lk_lctx_mk_pi" ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
    have hchk : (lkSfTcEngineSccMod.fns.map Fn.name).elem "lk_lctx_mk_pi" = false := by t_kernel_rfl
    intro hm0; rw [List.elem_eq_true_of_mem hm0] at hchk; cases hchk
  have hfl : (decide (((if remDead ≠ 0#32 then (2#32 : BitVec 32) else 0#32) &&& 1#32) ≠ 0#32)) =
      false ∧
      (decide (((if remDead ≠ 0#32 then (2#32 : BitVec 32) else 0#32) &&& 2#32) ≠ 0#32)) =
      decide (remDead ≠ 0#32) := by
    by_cases h : remDead ≠ 0#32 <;> simp [h]
  have hSpec := bd_mkBinding_core (flags := if remDead ≠ 0#32 then 2#32 else 0#32) htok hm
    extMono extFramed hbody hlen hrel hmemΔ (by rw [hfl.1, hfl.2]; exact hQ)
  exact api.has_ext hExtMem hNotScc (fun xs m0 Q0 X0 hs =>
    bd_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m0 Q0 X0
      ((v2Tc4_sfCanonΓL1_has_lctx_mk_pi_lambda ro).1 xs m0 Q0 X0 hs)) _ _ _ _ hSpec

/-- General exact-RC `lk_lctx_mk_lambda` directly in `semAt Γ1b kb` on `v2TcSemInvB` + `ObjVecTok`
(ZERO `LkExprBindFastOk` restriction!). -/
theorem v2Sem_lctxMkLambda_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ1b : CodeSpecEnv} {kb : Nat}
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R A_base F_base A F Δ k0 data sz cap capB} {ps : List (BitVec 64)} {fids : List LkName}
    {bodyP bodyE remDead m} {Q : Post [i64]}
    (htok : ObjVecTok A_base F_base data sz cap capB ps A F)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k0 m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hbody : LiveExprIn H bodyP bodyE)
    (hlen : ps.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ps.length),
      LiveExprIn H ps[i] (.fvar (fids[i]'(by omega))) ∧ RcReachMs cfg.R_env R H ps[i])
    (hmemΔ : ∀ (i : Nat) (hi : i < fids.length), ∃ vd, (some fids[i], vd) ∈ Δ.entries)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((r = 0#64 ∧ (m'.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k0 m')) ∨
       (r ≠ 0#64 ∧ ∃ (ds : List LkBindingDecl) (_hds : ds.length = fids.length),
         (∀ (i : Nat) (hi : i < fids.length),
           match fvSt fids[i], ds[i]'(by omega) with
           | some (.cdecl tyE), .cdecl _ ty' _ => ty' = tyE
           | some (.ldecl tyE valE), .ldecl _ ty' val' => ty' = tyE ∧ val' = valE
           | _, _ => False) ∧
         LiveExprIn H' r
           (lkLctxMkBindingFold true (decide (remDead ≠ 0#32)) (fids.map LkExpr.fvar) ds
             (bodyE.abstractPure 0 (fids.map LkExpr.fvar))) ∧
         (m'.inter ro.mem = ∅ →
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
             H' (rcAdd1 R r) A F Δ k0 m'))) → Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kb
      "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, sz, data, bodyP, remDead, ()) m Q (fun _ _ _ _ => False) := by
  have hExtMem : ("lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], [i64]) ∈
      lkSfTcEngineSccMod.externs.map Extern.sig := List.mem_of_elem_eq_true (by t_kernel_rfl)
  have hNotScc : "lk_lctx_mk_lambda" ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
    have hchk : (lkSfTcEngineSccMod.fns.map Fn.name).elem "lk_lctx_mk_lambda" =
      false := by t_kernel_rfl
    intro hm0; rw [List.elem_eq_true_of_mem hm0] at hchk; cases hchk
  have hfl : (decide (((if remDead ≠ 0#32 then (3#32 : BitVec 32) else 1#32) &&& 1#32) ≠ 0#32)) =
      true ∧
      (decide (((if remDead ≠ 0#32 then (3#32 : BitVec 32) else 1#32) &&& 2#32) ≠ 0#32)) =
      decide (remDead ≠ 0#32) := by
    by_cases h : remDead ≠ 0#32 <;> simp [h]
  have hSpec := bd_mkBinding_core (flags := if remDead ≠ 0#32 then 3#32 else 1#32) htok hm
    extMono extFramed hbody hlen hrel hmemΔ (by rw [hfl.1, hfl.2]; exact hQ)
  exact api.has_ext hExtMem hNotScc (fun xs m0 Q0 X0 hs =>
    bd_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m0 Q0 X0
      ((v2Tc4_sfCanonΓL1_has_lctx_mk_pi_lambda ro).2 xs m0 Q0 X0 hs)) _ _ _ _ hSpec

/-- Save & restore `(lctx.head, lctx.next_idx)` directly on `v2TcSemInvB`, preserving
`v2TcSemCachesValidB` across arbitrary monotone `fvSt → fvSt'` extensions! -/
theorem v2Sem_inv_lctx_save {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R1, (cell64 (cfg.tc + 8#64) dyn.head ⋆ cell64 (cfg.tc + 16#64) dyn.numIdx ⋆ R1) m ∧
      LkLiveObjAtH H dyn.head ∧
      (∀ {fvSt' dyn' H' R' Δ' k' m'},
        SfFVarStore.Le fvSt fvSt' →
        (∀ id d, fvSt' id = some d → Δ.lookupFVar id ≠ none → fvSt id = some d) →
        MsStep cfg.R_env (rcAdd1 (fun _ => 0) dyn.head) H H' →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt' dyn'
          H' (rcAdd1 R' dyn.head) A F Δ' k' m' →
        ∃ R2, (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) dyn.head ⋆ cell64 (cfg.tc + 16#64) dyn.numIdx ⋆ R2) m'' →
            m''.inter ro.mem = ∅ →
            v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
              { dyn' with head := dyn.head, numIdx := dyn.numIdx }
              H' (rcAdd1 R' dyn'.head) A F Δ k' m'') := by
  rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, nodes, hH, _,
    _, _, _, _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _, _, _, _, _, _, hlen, hch,
    _, _, _, hmem, _, _, hsem3, hsem4, hsem5, hsem6, _, _, hsem9⟩
  have hhdLiveR : LkLiveObjAtH H_real dyn.head :=
    hLive dyn.head (by
      unfold rcSupp UnivTcTotalTermEnv.msLocRc UnivTcCicUnifiedWpBase.rcUnit; simp; omega)
  have hhdLive : LkLiveObjAtH H dyn.head := by
    rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
    rcases hhdLiveR with h0 | hsc | ⟨o, ho⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 dyn.head o
        (TwoZoneReach.root (by
          unfold rcSupp UnivTcTotalTermEnv.msLocRc UnivTcCicUnifiedWpBase.rcUnit; simp; omega)) ho⟩)
  have hMem1 : ∃ R1, (cell64 (cfg.tc + 8#64) dyn.head ⋆ cell64 (cfg.tc + 16#64) dyn.numIdx ⋆
    R1) m := by
    unfold UnivMpzBoundLeBase.msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem
    rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl] at hmem
    exact ⟨_, by fperm hmem⟩
  obtain ⟨R1, hR1⟩ := hMem1
  refine ⟨R1, hR1, hhdLive, ?_⟩
  intro fvSt' dyn' H' R' Δ' k' m' hFvLe hBack hst hm'
  rcases hm' with ⟨H_sub', mF', mExt', mEnv', H_real', cs', R_pin', R_ext', A_ext',
    ngPfx', ngIdx', pfxNm', _, hH', _, hmF', hAF', hFr', hmExt', hmEnv', hRaw', hSub',
    hdisjRE', hdisjRC', hdisjEC', hdisjBA', hwf', hnd', hmd', hmpz', hmpzB', hcsSz', hrc',
    hLive', hcsWf', hfl', herr0', hd1', hd2', hd3', _, _, hlp', hng', hngIdx', hmem',
    hsem1', hsem2', _, _, _, _, hsem7', hsem8', _⟩
  let R2 : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
      (UnivTcWhnfDeepWpInstBase.allocMapUnion
        (UnivTcWhnfDeepWpInstBase.allocMapUnion rawBase
          (UnivTcWhnfDeepWpInstBase.allocMapUnion A_ext' cs'.bufLive)) A) ⋆
    cell64 cfg.tc cfg.st ⋆ cell64 (cfg.tc + 8#64 + 16#64) cfg.pool ⋆
    cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn'.er ⋆
    cell64 (cfg.tc + 40#64) dyn'.lpP ⋆ cell64 (cfg.tc + 48#64) dyn'.recD ⋆
    cell64 (cfg.tc + 56#64) dyn'.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn'.fl ⋆
    lkKernelDiagMem (cfg.tc + 72#64) dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn ⋆
    cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
    cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆
    lkNameGenMem (cfg.st + 24#64) ngPfx' ngIdx' ⋆
    cell64 (cfg.st + 208#64) (TypeChecker.EngineWpState.lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
    cs'.mem cfg.st ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ Eq mF'
  have hR2 : (cell64 (cfg.tc + 8#64) dyn'.head ⋆ cell64 (cfg.tc + 16#64) dyn'.numIdx ⋆ R2) m' := by
    unfold UnivMpzBoundLeBase.msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem'
    rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl] at hmem'
    dsimp only [R2]; fperm hmem'
  refine ⟨R2, hR2, fun m'' hm'' hDisj'' => ?_⟩
  have hSsh : HeapReach H (rcSupp (rcFull cfg.R_env (rcAdd1 (fun _ => 0) dyn.head))) dyn.head :=
    TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp)
  have hCh' : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v (lkHeapMaskTwoZone H_sub') dyn.head Δ.entries :=
    hH' ▸ UnivTcCicUnifiedWpBase.liveVLCtxChainWfCastB_mono_on hst (heapClosed_reach H _) hSsh
      (hH ▸ hsem5)
  have hSt' : v2LiveVLCtxMatchesStore fvSt' (lkHeapMaskTwoZone H_sub') dyn.head Δ.entries.length :=
    hH' ▸ v2LiveVLCtxMatchesStore_mono_store hFvLe
      (v2LiveVLCtxMatchesStore_mono_on (heapClosed_reach H _) hst hSsh (hH ▸ hsem9))
  have hCp' : UnivTcCicUnifiedWpBase.SfCtxCompatCastB (fun k => k ≤ 8) bud env
      (fun _ _ _ _ _ _ => False) cfg.lkenv lps v fvSt' Δ := fun id d e' hst' hlu =>
    hsem6 id d e' (hBack id d hst' (by rw [hlu]; simp)) hlu
  have hchMaskIff : ∀ (H0 : LkHeapMap) (ns : List (BitVec 64)) (hd : BitVec 64),
      UnivTcTotalTermBase.LiveLctxChainMemSafe (lkHeapMaskTwoZone H0) ns hd ↔
        UnivTcTotalTermBase.LiveLctxChainMemSafe H0 ns hd := by
    intro H0 ns; induction ns with
    | nil => intro hd; constructor <;> (intro h; cases h; exact .nil)
    | cons x rest ih =>
      intro hd
      have hEntIff : ∀ {d fid},
          UnivTcTotalTermBase.LiveLctxEntryMemSafe (lkHeapMaskTwoZone H0) d fid ↔
            UnivTcTotalTermBase.LiveLctxEntryMemSafe H0 d fid := fun {d fid} => by
        constructor <;> (rintro (⟨a, b, c, d0, e, f, g, bi, hc, h1, h2, h3, h4⟩ |
            ⟨a, b, c, d0, e, f, g, h0, i, hc, h1, h2, h3, h4, h5⟩))
        · exact Or.inl ⟨a, b, c, d0, e, f, g, bi, lkTwoZoneCtor_mask_iff.mp hc,
            UnivMpzBoundLeReach.liveNatIn_mask_iff.mp h1, liveNameIn_mask_iff.mp h2,
            liveNameIn_mask_iff.mp h3, liveExprIn_mask_iff.mp h4⟩
        · exact Or.inr ⟨a, b, c, d0, e, f, g, h0, i, lkTwoZoneCtor_mask_iff.mp hc,
            UnivMpzBoundLeReach.liveNatIn_mask_iff.mp h1, liveNameIn_mask_iff.mp h2,
            liveNameIn_mask_iff.mp h3, liveExprIn_mask_iff.mp h4, liveExprIn_mask_iff.mp h5⟩
        · exact Or.inl ⟨a, b, c, d0, e, f, g, bi, lkTwoZoneCtor_mask_iff.mpr hc,
            UnivMpzBoundLeReach.liveNatIn_mask_iff.mpr h1, liveNameIn_mask_iff.mpr h2,
            liveNameIn_mask_iff.mpr h3, liveExprIn_mask_iff.mpr h4⟩
        · exact Or.inr ⟨a, b, c, d0, e, f, g, h0, i, lkTwoZoneCtor_mask_iff.mpr hc,
            UnivMpzBoundLeReach.liveNatIn_mask_iff.mpr h1, liveNameIn_mask_iff.mpr h2,
            liveNameIn_mask_iff.mpr h3, liveExprIn_mask_iff.mpr h4, liveExprIn_mask_iff.mpr h5⟩
      constructor
      · intro h; cases h with
        | cons hnm hc hent htl =>
          exact .cons hnm (lkTwoZoneCtor_mask_iff.mp hc) (hEntIff.mp hent) ((ih _).mp htl)
      · intro h; cases h with
        | cons hnm hc hent htl =>
          exact .cons hnm (lkTwoZoneCtor_mask_iff.mpr hc) (hEntIff.mpr hent) ((ih _).mpr htl)
  have hchReal' : UnivTcTotalTermBase.LiveLctxChainMemSafe H_real' nodes dyn.head := by
    have hchSub : UnivTcTotalTermBase.LiveLctxChainMemSafe (lkHeapMaskTwoZone H_sub) nodes dyn.head
      := by
      have hLeToSub : LkHeapLeOn (HeapReach H_real (Eq dyn.head)) H_real H_sub := fun p o hr hp =>
        ⟨o, hSub.2.2.2 p o (heapReach_mono_root (fun x hx => by
          cases hx; unfold rcSupp UnivTcTotalTermEnv.msLocRc UnivTcCicUnifiedWpBase.rcUnit
          simp; omega) p hr) hp, rfl, rfl, rfl, rfl⟩
      have hchS := UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hLeToSub (heapClosed_reach _ _)
        (TwoZoneReach.root rfl) hch
      exact (hchMaskIff H_sub nodes dyn.head).mpr hchS
    have hchM' := UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on hst (heapClosed_reach H _) hSsh
      (hH ▸ hchSub)
    have hchSub' := (hchMaskIff H_sub' nodes dyn.head).mp (hH' ▸ hchM')
    exact UnivTcTotalTermBase.liveLctxChainMemSafe_mono_on
      (lkHeapStrictSub_le hSub').to_on (fun _ _ _ _ => trivial) trivial hchSub'
  let dyn'' : SfTcDyn := { dyn' with head := dyn.head, numIdx := dyn.numIdx }
  have hRcEq : (fun p => (UnivTcTotalTermEnv.msLocRc dyn'' cs' R_pin' ngPfx' p + R_ext' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn'.head) p) =
      fun p => (UnivTcTotalTermEnv.msLocRc dyn' cs' R_pin' ngPfx' p + R_ext' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn.head) p := by
    funext p; dsimp only [dyn'']
    unfold UnivTcTotalTermEnv.msLocRc UnivTcTotalTermBase.diagRc UnivTcCicUnifiedWpBase.rcUnit
      rcFull rcAdd1
    by_cases h1 : p = dyn.head <;> by_cases h2 : p = dyn'.head <;> simp [h1, h2] <;> omega
  exact ⟨H_sub', mF', mExt', mEnv', H_real', cs', R_pin', R_ext', A_ext',
    ngPfx', ngIdx', pfxNm', nodes, hH', hDisj'', hmF', hAF', hFr', hmExt', hmEnv', hRaw',
    hRcEq ▸ hSub', hdisjRE', hdisjRC', hdisjEC', hdisjBA', hwf', hnd', hmd', hmpz', hmpzB',
    hcsSz', hRcEq ▸ hrc', hRcEq ▸ hLive', hcsWf', hfl', herr0', hd1', hd2', hd3', hlen,
    hchReal', hlp', hng', hngIdx', by
      unfold UnivMpzBoundLeBase.msTcFixedMem lkTypeCheckerMem lkLocalCtxMem; dsimp only [dyn'']
      rw [show cfg.tc + 8#64 + 8#64 = cfg.tc + 16#64 by rw [BitVec.add_assoc]; rfl]
      dsimp only [R2] at hm''; fperm hm'',
    hsem1', hsem2', hsem3, hsem4, hCh', hCp', hsem7', hsem8', hSt'⟩

/-- `tcNoLitProjMData` is preserved under `LkExpr.abstractPure`. -/
theorem v2Tc4_noLitProjMData_abstractPure (subst : List LkExpr) :
    ∀ (e : LkExpr) (off : Nat), tcNoLitProjMData e = true →
      tcNoLitProjMData (e.abstractPure off subst) = true
  | .bvar _, _, _ => by unfold LkExpr.abstractPure; dsimp only; split <;> rfl
  | .fvar _, _, _ => by
    unfold LkExpr.abstractPure; dsimp only; split
    · rfl
    · split <;> rfl
  | .mvar _, _, h => by simp [tcNoLitProjMData] at h
  | .sort _, _, _ => by unfold LkExpr.abstractPure; dsimp only; split <;> rfl
  | .const _ _, _, _ => by unfold LkExpr.abstractPure; dsimp only; split <;> rfl
  | .lit _, _, h => by simp [tcNoLitProjMData] at h
  | .mdata _ _, _, h => by simp [tcNoLitProjMData] at h
  | .proj _ _ _, _, h => by simp [tcNoLitProjMData] at h
  | .app f a, off, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.abstractPure; split
    · simp [tcNoLitProjMData, h.1, h.2]
    · simp [tcNoLitProjMData, v2Tc4_noLitProjMData_abstractPure subst f off h.1,
        v2Tc4_noLitProjMData_abstractPure subst a off h.2]
  | .lam _ d b _, off, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.abstractPure; split
    · simp [tcNoLitProjMData, h.1, h.2]
    · simp [tcNoLitProjMData, v2Tc4_noLitProjMData_abstractPure subst d off h.1,
        v2Tc4_noLitProjMData_abstractPure subst b (off + 1) h.2]
  | .forallE _ d b _, off, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.abstractPure; split
    · simp [tcNoLitProjMData, h.1, h.2]
    · simp [tcNoLitProjMData, v2Tc4_noLitProjMData_abstractPure subst d off h.1,
        v2Tc4_noLitProjMData_abstractPure subst b (off + 1) h.2]
  | .letE _ t val b _, off, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.abstractPure; split
    · simp [tcNoLitProjMData, h.1.1, h.1.2, h.2]
    · simp [tcNoLitProjMData, v2Tc4_noLitProjMData_abstractPure subst t off h.1.1,
        v2Tc4_noLitProjMData_abstractPure subst val off h.1.2,
        v2Tc4_noLitProjMData_abstractPure subst b (off + 1) h.2]

/-- `tcNoLitProjMData` is preserved under `LkExpr.lowerLooseBVarsPure`. -/
theorem v2Tc4_noLitProjMData_lowerLooseBVarsPure (d : Nat) :
    ∀ (e : LkExpr) (s : Nat), tcNoLitProjMData e = true →
      tcNoLitProjMData (e.lowerLooseBVarsPure s d) = true
  | .bvar _, _, _ => by
    unfold LkExpr.lowerLooseBVarsPure; dsimp only; split
    · rfl
    · split <;> rfl
  | .fvar _, _, _ => by unfold LkExpr.lowerLooseBVarsPure; dsimp only; split <;> rfl
  | .mvar _, _, h => by simp [tcNoLitProjMData] at h
  | .sort _, _, _ => by unfold LkExpr.lowerLooseBVarsPure; dsimp only; split <;> rfl
  | .const _ _, _, _ => by unfold LkExpr.lowerLooseBVarsPure; dsimp only; split <;> rfl
  | .lit _, _, h => by simp [tcNoLitProjMData] at h
  | .mdata _ _, _, h => by simp [tcNoLitProjMData] at h
  | .proj _ _ _, _, h => by simp [tcNoLitProjMData] at h
  | .app f a, s, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.lowerLooseBVarsPure; split
    · simp [tcNoLitProjMData, h.1, h.2]
    · simp [tcNoLitProjMData, v2Tc4_noLitProjMData_lowerLooseBVarsPure d f s h.1,
        v2Tc4_noLitProjMData_lowerLooseBVarsPure d a s h.2]
  | .lam _ t b _, s, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.lowerLooseBVarsPure; split
    · simp [tcNoLitProjMData, h.1, h.2]
    · simp [tcNoLitProjMData, v2Tc4_noLitProjMData_lowerLooseBVarsPure d t s h.1,
        v2Tc4_noLitProjMData_lowerLooseBVarsPure d b (s + 1) h.2]
  | .forallE _ t b _, s, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.lowerLooseBVarsPure; split
    · simp [tcNoLitProjMData, h.1, h.2]
    · simp [tcNoLitProjMData, v2Tc4_noLitProjMData_lowerLooseBVarsPure d t s h.1,
        v2Tc4_noLitProjMData_lowerLooseBVarsPure d b (s + 1) h.2]
  | .letE _ t val b _, s, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    unfold LkExpr.lowerLooseBVarsPure; split
    · simp [tcNoLitProjMData, h.1.1, h.1.2, h.2]
    · simp [tcNoLitProjMData, v2Tc4_noLitProjMData_lowerLooseBVarsPure d t s h.1.1,
        v2Tc4_noLitProjMData_lowerLooseBVarsPure d val s h.1.2,
        v2Tc4_noLitProjMData_lowerLooseBVarsPure d b (s + 1) h.2]

end

#assert_std3 v2Tc4_sfCanonΓL1_has_lctx_mk_pi_lambda
#assert_std3 v2Sem_lctxMkPi_semAt_ok
#assert_std3 v2Sem_lctxMkLambda_semAt_ok
#assert_std3 v2Sem_inv_lctx_save
#assert_std3 v2Tc4_noLitProjMData_abstractPure
#assert_std3 v2Tc4_noLitProjMData_lowerLooseBVarsPure

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Bind
