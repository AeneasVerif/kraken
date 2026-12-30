/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lower1
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyExpr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Examples.LeanKernel.Core.Cert
import LeanQbe.T.Examples.LeanKernel.Core.FullCert
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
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
# V2 TC4 Entry Discharge Part 2 — Shard 4b: Exact-RC Polymorphic `instantiate_lparams` in `semAt`
(`SingleFile/UnivV2Tc4Part2PolyInst`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2Tc4_sfCanonΓL1_has_expr_inst_lparams_pin`**: lifts the exact-RC `LkHeapPin` polymorphic
   `lkExprInstantiateLParamsPinRcSpec` directly into real compiled `sfCanonΓL1 lkSfRtLiveMod ro`!
2. **`v2Sem_instLParams_semAt_ok`**: executes real compiled `lk_expr_instantiate_lparams` in
   `semAt Γ1b k` on `v2TcSemInvB`, returning **exact**
   `LiveExprIn H' r (eE.instantiateLParamsPure psL vsL)`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyInst

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Name Core.Expr Core.Level Core.Replace Core.Instantiate
open Core.Cert Core.FullCert Core.ProofsTwoZone
open Core.ProofsCoreAlgName (lkNameEqSpec)
open Core.ProofsCoreAlgLevel
open Core.ProofsCoreAlgLevel2 (lkLevelEqSpec lkLevelSubsumesSpec)
open UnivV2Tc4Part2PolyRel
open Kernel FullWpCanon FullWpEmbed FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWp
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs sfLowerCompiledEnv)
open UnivTcCicUnifiedWp (sfUnifiedCompiledEnv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp rcAdd1_self_pos)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono)
open UnivTcTotalTermBase (MsStep)
open UnivAlgExprWpBase (lkLevelMkBinExtSpec)
open UnivAlgExprWpCtors
open UnivAlgExprWpCache
open UnivAlgExprWpBeta (sfAlgExprCompiledEnv sfAlgExprExtraSpecs)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivV2Tc4Part2PolyBase
open UnivV2Tc4Part2PolyLevel
open UnivV2Tc4Part2PolyExprBase (lkExprInstantiateLParamsPinLeSpec)
open UnivV2Tc4Part2PolyExpr (lk_expr_instantiate_lparams_pin_le_wp)
open UnivMpzBoundLeLvlMk (lkLevelMkMaxLeSpec lkLevelMkIMaxLeSpec)
open UnivMpzBoundLeNats (LkNameNatsBound liveNameIn_to_natsBound liveLevelsIn_to_natsBound
  liveExprIn_to_natsBound liveExprIn_natsBound_mpzOnReach lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivMpzBoundLeBase (lkHeapStrictSub_le LkHeapMpzBoundWfOnReach lkHeapStrictSub_to_mpzOnReach
  lkHeapMpzBoundWfOnReach_of_leOn)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_full sfMpzBoundLe_lift_extra sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (liveExprIn_of_strictSub)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns sfTcReachL1Mod sfTcReachL1Fns_sublist_rtCore
  sfL1L2_checks_all)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2PolyInst leaked arch imports: {arch.toList}"

local macro "mem_spec_pi" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem piMem_appL (e : Fn) (l r : List Fn) (h : e ∈ l) : e ∈ l ++ r :=
  List.mem_append_left r h
private theorem piMem_appR (e : Fn) (l r : List Fn) (h : e ∈ r) : e ∈ l ++ r :=
  List.mem_append_right l h
private theorem piMem_consH (hd : Fn) (tl : List Fn) : hd ∈ hd :: tl := List.mem_cons_self
private theorem piMem_consT (e hd : Fn) (tl : List Fn) (h : e ∈ tl) : e ∈ hd :: tl :=
  List.mem_cons_of_mem hd h

private meta def buildMemReachL1 (fnExpr : Lean.Expr) (fnName : String) :
    Nat → Lean.Expr → Lean.Meta.MetaM (Option Lean.Expr)
  | 0, _ => return none
  | fuel + 1, e => do
    if e.isAppOfArity ``List.append 3 || e.isAppOfArity ``HAppend.hAppend 6 then
      let l := e.appFn!.appArg!
      let r := e.appArg!
      if let some p ← buildMemReachL1 fnExpr fnName fuel l then
        return some (Lean.mkApp4 (Lean.mkConst ``piMem_appL) fnExpr l r p)
      if let some p ← buildMemReachL1 fnExpr fnName fuel r then
        return some (Lean.mkApp4 (Lean.mkConst ``piMem_appR) fnExpr l r p)
      return none
    else if e.isAppOfArity ``List.cons 3 then
      let hd := e.appFn!.appArg!
      let tl := e.appArg!
      if hd.isConst && hd.constName!.getString! == fnName then
        return some (Lean.mkApp2 (Lean.mkConst ``piMem_consH) hd tl)
      if let some p ← buildMemReachL1 fnExpr fnName fuel tl then
        return some (Lean.mkApp4 (Lean.mkConst ``piMem_consT) fnExpr hd tl p)
      return none
    else return none

local elab "mem_reach_l1" : tactic => do
  let tgt ← Lean.Elab.Tactic.getMainTarget
  if !tgt.isAppOfArity ``Membership.mem 5 then throwError "expected mem, got {tgt}"
  let lhs := tgt.appArg!
  let some c := lhs.constName? | throwError "expected Fn const, got {lhs}"
  let some ci := (← Lean.getEnv).find? ``sfTcReachL1Fns | throwError "missing sfTcReachL1Fns"
  let some val := ci.value? | throwError "sfTcReachL1Fns has no value"
  let some pf ← buildMemReachL1 lhs c.getString! 2000 val
    | throwError "not found in sfTcReachL1Fns: {c.getString!}"
  Lean.Elab.Tactic.closeMainGoal `mem_reach_l1 pf

private theorem pi_sat_split {Γ : Env} {s1 s2 : List SpecEntry} (h : Γ.Sat (s1 ++ s2)) :
    Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem pi_has_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem pi_allFns_of_forall {P : Fn → Prop} {fs : List Fn}
    (h : ∀ f ∈ fs, P f) : AllFns P fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

private theorem pi_rtCoreSpecs_nodup : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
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

private theorem pi_lowerExtra_nodup :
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

private theorem pi_algExprExtra_nodup : (sfAlgExprExtraSpecs.map SpecEntry.name).Nodup := by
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

attribute [local irreducible] sfCanonΓL1

private theorem pi_sfCanonΓL1_has_of_reachL1 (ro : RoState) {f : Fn} (hf : f ∈ sfTcReachL1Fns)
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hwfAll : AllFns Fn.Wf sfTcReachL1Mod.fns :=
    pi_allFns_of_forall fun g hg => lkSfRtCoreEnv_fns_wf g (sfTcReachL1Fns_sublist_rtCore.subset hg)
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

private theorem pi_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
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

/-- Direct compiled soundness of exact-RC `LkHeapPin` polymorphic `lk_expr_instantiate_lparams`
inside real `sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `LkBaseWorld`!)! -/
theorem v2Tc4_sfCanonΓL1_has_expr_inst_lparams_pin (ro : RoState) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_instantiate_lparams"
      lkExprInstantiateLParamsPinLeSpec := by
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
  have hLExExpr : ∀ {f : Fn} {S : Spec f.as f.rs}, f ∈ sfTcReachL1Fns →
      (Env.ofTable sfAlgExprExtraSpecs).Has f.name S → Γ.Has f.name S :=
    fun hf h => hLExpr hf (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self pi_rtCoreSpecs_nodup
  obtain ⟨hsatFull, _⟩ := pi_sat_split hSatCoreAll
  obtain ⟨hF0, _⟩ := pi_sat_split hsatFull
  obtain ⟨hF1, _⟩ := pi_sat_split hF0
  obtain ⟨hF2, _⟩ := pi_sat_split hF1
  obtain ⟨hsatCore, _⟩ := pi_sat_split hF2
  obtain ⟨hC0, hsatStrUp⟩ := pi_sat_split hsatCore
  obtain ⟨hC1, hsatExpr⟩ := pi_sat_split hC0
  obtain ⟨hC2, hsatNl⟩ := pi_sat_split hC1
  obtain ⟨hsatMh, _⟩ := pi_sat_split hC2
  have hSatExLow := Env.Sat.ofTable_self pi_lowerExtra_nodup
  have hSatExExpr := Env.Sat.ofTable_self pi_algExprExtra_nodup
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hLCore (f := c0_mheap_malloc) (by mem_reach_l1) (pi_has_mem hsatMh (by
      dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_pi mheapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec :=
    hLCore (f := c0_mheap_realloc) (by mem_reach_l1) (pi_has_mem hsatMh (by
      dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_pi mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    hLCore (f := c0_mheap_free) (by mem_reach_l1) (pi_has_mem hsatMh (by
      dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_pi mheapSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    hLCore (f := lk_obj_tag) (by mem_reach_l1) lkUnivRtCoreEnv_specs.tag_has
  have hInc : Γ.Has "lk_inc" lkIncSpec :=
    hLCore (f := lk_inc) (by mem_reach_l1) lkUnivRtCoreEnv_specs.inc_has
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    hLCore (f := lk_ctor_get) (by mem_reach_l1) lkUnivRtCoreEnv_specs.ctorGet_has
  have hNEq : Γ.Has "lk_name_eq" lkNameEqSpec :=
    hLCore (f := lk_name_eq) (by mem_reach_l1) lkUnivRtCoreEnv_specs.nameEq_has
  have hLEq : Γ.Has "lk_level_eq" lkLevelEqSpec :=
    hLCore (f := lk_level_eq) (by mem_reach_l1) lkUnivRtCoreEnv_specs.levelEq_has
  have hLSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec :=
    hLCore (f := lk_level_subsumes) (by mem_reach_l1)
      (pi_has_mem hsatStrUp (by mem_spec_pi lkCoreStrUpdatersSpecs))
  have hIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec :=
    hLCore (f := lk_level_is_one) (by mem_reach_l1)
      (pi_has_mem hsatStrUp (by mem_spec_pi lkCoreStrUpdatersSpecs))
  have hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    hLCore (f := lk_level_is_never_zero) (by mem_reach_l1)
      (pi_has_mem hsatStrUp (by mem_spec_pi lkCoreStrUpdatersSpecs))
  have hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec :=
    hLCore (f := lk_level_get_offset) (by mem_reach_l1)
      (pi_has_mem hsatStrUp (by mem_spec_pi lkCoreStrUpdatersSpecs))
  have hLHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec :=
    hLCore (f := lk_level_has_param) (by mem_reach_l1)
      (pi_has_mem hsatNl (by mem_spec_pi lkCoreNameLevelSpecs))
  have hHLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec :=
    hLCore (f := lk_expr_has_level_param) (by mem_reach_l1)
      (pi_has_mem hsatExpr (by mem_spec_pi lkCoreExprReplaceSpecs))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    hLCore (f := lk_is_likely_unshared) (by mem_reach_l1)
      (pi_has_mem hsatExpr (by mem_spec_pi lkCoreExprReplaceSpecs))
  have hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    hLCore (f := lk_rep_cache_init) (by mem_reach_l1)
      (pi_has_mem hsatExpr (by mem_spec_pi lkCoreExprReplaceSpecs))
  have hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    hLCore (f := lk_rep_cache_lookup) (by mem_reach_l1)
      (pi_has_mem hsatExpr (by mem_spec_pi lkCoreExprReplaceSpecs))
  have hDec : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (f := lk_dec) (by mem_reach_l1)
      (pi_has_mem hSatExLow (by mem_spec_pi sfLowerExtraSpecs))
  have hCons : Γ.Has "lk_list_cons" lkListConsExtSpec :=
    hLExLow (f := lk_list_cons) (by mem_reach_l1)
      (pi_has_mem hSatExLow (by mem_spec_pi sfLowerExtraSpecs))
  have hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec :=
    hLExLow (f := lk_level_mk_succ) (by mem_reach_l1)
      (pi_has_mem hSatExLow (by mem_spec_pi sfLowerExtraSpecs))
  have hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec :=
    hLExLow (f := lk_expr_mk_sort) (by mem_reach_l1)
      (pi_has_mem hSatExLow (by mem_spec_pi sfLowerExtraSpecs))
  have hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec :=
    hLExLow (f := lk_expr_mk_const) (by mem_reach_l1)
      (pi_has_mem hSatExLow (by mem_spec_pi sfLowerExtraSpecs))
  have hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec :=
    hLExExpr (f := lk_level_get_level_offset) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hMkMaxR : Γ.Has "lk_level_mk_max_raw" (lkLevelMkBinExtSpec 2 2251#64) :=
    hLExExpr (f := lk_level_mk_max_raw) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hMkIMaxR : Γ.Has "lk_level_mk_imax_raw" (lkLevelMkBinExtSpec 3 2267#64) :=
    hLExExpr (f := lk_level_mk_imax_raw) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec :=
    hLExExpr (f := lk_expr_update_app) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32) :=
    hLExExpr (f := lk_expr_update_lam) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32) :=
    hLExExpr (f := lk_expr_update_forall) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec :=
    hLExExpr (f := lk_expr_update_let) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec :=
    hLExExpr (f := lk_expr_update_mdata) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec :=
    hLExExpr (f := lk_expr_update_proj) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec :=
    hLExExpr (f := lk_rep_cache_destroy) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec :=
    hLExExpr (f := lk_rep_cache_insert) (by mem_reach_l1)
      (pi_has_mem hSatExExpr (by mem_spec_pi sfAlgExprExtraSpecs))
  have hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamPinLeSpec :=
    pi_sfCanonΓL1_has_of_reachL1 ro (f := lk_level_lookup_param) (by mem_reach_l1)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_level_lookup_param_pin_le_wp Γ hGet hNEq xs m Q _ hs)
  have hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxLeSpec :=
    hLExtra (f := lk_level_mk_max) (by mem_reach_l1) (by mem_spec_pi sfMpzBoundLeExtraSpecs)
  have hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxLeSpec :=
    hLExtra (f := lk_level_mk_imax) (by mem_reach_l1) (by mem_spec_pi sfMpzBoundLeExtraSpecs)
  have hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiatePinLeSpec :=
    pi_sfCanonΓL1_has_of_reachL1 ro (f := lk_level_instantiate) (by mem_reach_l1)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_level_instantiate_pin_le_wp Γ hMalloc hRealloc hFree hTag hGet hInc hDec
        hLHP hLkP hMkSucc hMkMax hMkIMax xs m Q _ hs)
  have hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiatePinLeSpec :=
    pi_sfCanonΓL1_has_of_reachL1 ro (f := lk_level_list_instantiate) (by mem_reach_l1)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_level_list_instantiate_pin_le_wp Γ hMalloc hFree hGet hInc hDec hCons
        hLvlInst xs m Q _ hs)
  exact pi_sfCanonΓL1_has_of_reachL1 ro (f := lk_expr_instantiate_lparams) (by mem_reach_l1)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_instantiate_lparams_pin_le_wp Γ hMalloc hRealloc hFree hTag hInc hDec
      hGet hHLP hMkSort hMkConst hLvlInst hLvlListInst hUnsh hRepInit hRepLk hRepIns hRepDes
      hUpdApp hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj xs m Q _ hs)

/-- Exact-RC + exact-result `lk_expr_instantiate_lparams` directly in `semAt Γ1b k` on
`v2TcSemInvB`: returns **exact** `LiveExprIn H' r (eE.instantiateLParamsPure psL vsL)`! -/
theorem v2Sem_instLParams_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ1b : CodeSpecEnv} {k : Nat}
    (hPresSemAt : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m Q E)
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf e eE ps psL vs vsL m}
    {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (he : LiveExprIn H e eE)
    (hps : LiveLpsIn H ps psL)
    (hvs : LiveLevelsIn H vs vsL) (hvDb : ∀ u ∈ vsL, u.DepthBounded)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H'
        (if r = 0#64 then R else rcAdd1 R r) A F Δ kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel psL vsL eE rE) → Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.pool, e, ps, vs, ()) m Q (fun _ _ _ _ => False) := by
  have hExtMem : ("lk_expr_instantiate_lparams", [i64, i64, i64, i64, i64], [i64]) ∈
      lkSfTcEngineSccMod.externs.map Extern.sig :=
    List.mem_of_elem_eq_true (by t_kernel_rfl)
  have hNotScc : "lk_expr_instantiate_lparams" ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
    have hchk : (lkSfTcEngineSccMod.fns.map Fn.name).elem "lk_expr_instantiate_lparams" = false :=
      by t_kernel_rfl
    intro hm0; rw [List.elem_eq_true_of_mem hm0] at hchk; cases hchk
  have hHas : (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k).Has
      "lk_expr_instantiate_lparams" lkExprInstantiateLParamsPinLeSpec :=
    api.has_ext hExtMem hNotScc fun xs m0 Q0 X0 hs =>
      pi_sfCanonΓL1_le_Γ1b ro Ψ1b _ _ _ xs m0 Q0 X0
        (v2Tc4_sfCanonΓL1_has_expr_inst_lparams_pin ro xs m0 Q0 X0 hs)
  have hDisj0 := v2Sem_to_roDisj hm
  refine hMonoSemAt _ _ _ _ _ _ _ _
    (hPresSemAt _ _ _ _ _ (fun r m' => m'.inter ro.mem = ∅ → Q r m') _ hDisj0 (hHas _ _ _ _ ?_))
    (fun r m' ⟨hD', hq⟩ => hq hD')
  refine v2Sem_algLe_add1 hm (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real ext R_loc F_rest hH hSub hFr hSt hmTZ hRep => ?_
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  have heSub := liveExprIn_mask_iff.mp (hH ▸ he)
  have hpsSub := liveLpsIn_mask_iff.mp (hH ▸ hps)
  have hvsSub := liveLvlsIn_mask_iff.mp (hH ▸ hvs)
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) heSub
  have hpsR := liveLpsIn_mono (lkHeapStrictSub_le hSub) hpsSub
  have hvsR := liveLevelsIn_mono (lkHeapStrictSub_le hSub) hvsSub
  have heNb := liveExprIn_to_natsBound hSub.2.1 heSub
  have hvsNb := liveLevelsIn_to_natsBound hSub.2.1 hvsSub
  have hpsNb : ∀ nm ∈ psL, LkNameNatsBound nm := by
    suffices ∀ (xs : List LkName) (p : BitVec 64), LiveLpsIn H_sub p xs →
        ∀ nm ∈ xs, LkNameNatsBound nm from this psL ps hpsSub
    intro xs; induction xs with
    | nil => intro _ _ _ h; cases h
    | cons nm rest ih =>
      intro p hlpP x hx
      rcases hlpP with ⟨np, tp, _, hnm, htr⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact liveNameIn_to_natsBound hSub.2.1 hnm
      · exact ih tp htr x htl
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
    lkHeapStrictSub_to_mpzOnReach hSub hSt.2.2.2.2.1
  refine ⟨cfg.M, H_real, R_tot0, ext, F_rest, eE, psL, vsL, hFr, hSt, heR, hpsR, hvsR, hvDb,
    heNb, hpsNb, hvsNb, hmTZ, fun r H' m' hPin hSt' hm' hr hD' => ?_⟩
  have hBBase : LkHeapMpzBoundWfOnReach H' (rcSupp R_tot0) :=
    lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hSt.2.1 hSt.2.2.2.2.2.2.2 hB0 (fun _ h => h)
      hPin.1.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (if r =
    0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBBase
    · rw [ite_eq_right hr0]
      obtain ⟨rE, hrL, hrRel⟩ := hr hr0
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBBase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 hrL (hSt'.2.2.1 r _ hrL).2
          (v2ExprInstRel_natsBound hvsNb heNb hrRel))
  obtain ⟨H_sub', hst, hSub', hRep'⟩ := hRep r H' m' hPin.1.to_on hSt' hB' hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst (hRep' hD') fun hr0 =>
    let ⟨rE, hrL, hrRel⟩ := hr hr0
    ⟨rE, liveExprIn_mask_iff.mpr (liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by rw [ite_eq_right hr0]; exact rcAdd1_self_pos _ r)) hrL), hrRel⟩

/-- `lk_cinfo_value_or_null ∈ sfTcReachL1Fns`. -/
theorem v2Tc4_cinfoValueOrNull_mem_reachL1 :
    Env.Decl.lk_cinfo_value_or_null ∈ sfTcReachL1Fns := by mem_reach_l1

end

#assert_std3 v2Tc4_sfCanonΓL1_has_expr_inst_lparams_pin
#assert_std3 v2Sem_instLParams_semAt_ok
#assert_std3 v2Tc4_cinfoValueOrNull_mem_reachL1

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyInst
