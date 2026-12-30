/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2DeltaMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 11: Semantic Delta Unfolding & App-Spine Unfolding
(`SingleFile/UnivV2Tc4Part2Unfold`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2Sem_unfoldCore_ok`** (`lk_tc_unfold_definition_core` in `sfMpzBoundLeCompiledEnv Ψ`,
   using `sfMsUnfoldCoreLe2Spec` at index `37`): exact-RC + full `.letE`-supporting delta
   unfolding on `v2TcSemInvB` (both `us = []` and cached/uncached `us ≠ []` via `c4` `mUnfold`!).
2. **`v2Sem_unfoldAppSpine_semAt_ok`** (`lk_sf_tc_unfold_app_spine` in `semAt Γ1b k`,
   `minFloor + 4 * stepCost ≤ k ≤ maxB`): exact-RC + full `.letE`-supporting spine unfolding!
3. **`v2Sem_unfoldDef_semAt_ok`** (`lk_tc_unfold_definition` in `semAt Γ1b k`,
   `minFloor + 5 * stepCost ≤ k ≤ maxB`): exact-RC + full `.letE`-supporting unfolding wired to
   live Kissat Mode-V `lk_tc_accel_dispatch` (`hAcc`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Unfold

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open UnivV2Tc4Part2PolyRel
open Env.Decl (lk_cinfo_value_or_null)
open Env.Spec Env.ProofsEnv
open Env.CertSegs (lkEnvDeclFullSpecs)
open TypeChecker.Spec TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpCore (EnvSub cCall wp_cCall)
open TypeChecker.EngineWpState TypeChecker.EngineWpState2
open TypeChecker.EngineWpFullRec (lkTcFullRecExterns)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open Kernel FullWpCanon FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase
open UnivTcCicEnvWpBase (liveCtor_sep trExprS_of_eqv lkSfEnvFindRtLocalSpec)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm)
open UnivTcCicEnvWpInv (SfCacheSlot)
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp bufA bufF BufTok u64VecMem)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_whnfRecCompiledSpecs sfAssemblyCore_compiledCalleeEnv
  sfAssemblyCore_extraCompiledSpecs)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH LiveLevelsIn liveExprIn_liveObjAtH
  liveExprIn_lkObjTagSpec liveExprIn_lkExprGetAppFnSpec liveExprIn_const_ctorGet0
  liveExprIn_const_ctorGet1 liveCInfoIn_lkCinfoNumLParamsSpec liveList_lkListChainAt lkExprTag
  lkExprAppDecomp lkExprAppDecomp_eq)
open UnivTcTotalTermBase (liveExprIn_ne_zero RcReachMs MsStep msStep_refl msStep_trans
  msStep_of_heapExt msStep_weaken_add1 liveExprIn_msStep rcReachMs_step rcReachMs_child_ctor
  rcReachMs_add1 lkExprGetAppFn)
open UnivAlgExprWpInstCore (LkExprListLiveBvr)
open UnivTcBudgetStepMemSafeBase (lk_sf_tc_unfold_app_spine_cCall_wp
  lk_sf_tc_unfold_definition_cCall_wp)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivMpzBoundLePart4 (msReach_envFindLocal_spec liveCInfoIn_mask_iff)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower2
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2PolyInst
open UnivV2Tc4Part2Cache
open UnivV2Tc4Part2CacheIns
open UnivV2Tc4Part2Vec
open UnivV2Tc4Part2DeltaMeta
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Unfold leaked arch imports: {arch.toList}"

local macro "mem_extra_idx_u" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

private theorem u_getAppFn_foldl_app (hd : LkExpr) :
    ∀ args : List LkExpr, lkExprGetAppFn (args.foldl .app hd) = lkExprGetAppFn hd
  | [] => rfl
  | a :: rest => by simpa [List.foldl, lkExprGetAppFn] using u_getAppFn_foldl_app (.app hd a) rest

private theorem u_appNumArgs_foldl_app (hd : LkExpr) :
    ∀ args : List LkExpr, lkExprAppNumArgs (args.foldl .app hd) = lkExprAppNumArgs hd + args.length
  | [] => by simp
  | a :: rest => by
    simp only [List.foldl, List.length_cons]
    rw [u_appNumArgs_foldl_app (.app hd a) rest]; simp [lkExprAppNumArgs]; omega

private theorem u_defn_val_lps {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k ci dv m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (hci : LiveCInfoIn H ci (.defnInfo dv)) (hRci : RcReachMs cfg.R_env R H ci) :
    ∃ (valp lpsp : BitVec 64),
      LiveExprIn H valp dv.value ∧ RcReachMs cfg.R_env R H valp ∧
      LiveLpsIn H lpsp dv.toConstantVal.levelParams ∧ RcReachMs cfg.R_env R H lpsp ∧
      (∀ {Q : Post [i64]}, Q (valp, ()) m →
        lkCinfoValueOrNullSpec (ci, 0#32, ()) m Q (fun _ _ _ _ => False)) ∧
      (∀ {Q : Post [i64]}, Q (lpsp, ()) m →
        lkCinfoCValFieldSpec 1 (ci, ()) m Q (fun _ _ _ _ => False)) := by
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have hinv := msReach_to_liveHeapInv hm0
  have hci0 : LiveCInfoIn H0 ci (.defnInfo dv) := liveCInfoIn_mask_iff.mp (hH0 ▸ hci)
  have hRci0 : RcReachMs cfg.R_env R H0 ci := rcReachMs_mask_iff.mp (hH0 ▸ hRci)
  rcases hci0 with ⟨vp, hcCi, hdv⟩
  rcases hdv with ⟨cvp, valp, hp, ap, hcDv, hcv, hval, _, _⟩
  rcases hcv with ⟨np, lpsp, tp, hcCv, _, hlps, _⟩
  have hRvp : RcReachMs cfg.R_env R H0 vp := rcReachMs_child_ctor hRci0 hcCi (by simp)
  have hRcvp : RcReachMs cfg.R_env R H0 cvp := rcReachMs_child_ctor hRvp hcDv (by simp)
  have hRval : RcReachMs cfg.R_env R H0 valp := rcReachMs_child_ctor hRvp hcDv (by simp)
  have hRlps : RcReachMs cfg.R_env R H0 lpsp := rcReachMs_child_ctor hRcvp hcCv (by simp)
  obtain ⟨hdr, _, htag, _, _, hmCi⟩ := liveCtor_sep hinv hcCi
  have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
  obtain ⟨_, _, _, _, _, hmDv⟩ := liveCtor_sep hinv hcDv
  obtain ⟨_, _, _, _, _, hmCv⟩ := liveCtor_sep hinv hcCv
  rw [array64_cons, array64_nil] at hmCi
  rw [array64_cons, array64_cons,
    show vp + 8#64 + 8 = vp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmDv
  rw [array64_cons, array64_cons,
    show cvp + 8#64 + 8 = cvp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmCv
  refine ⟨valp, lpsp, hH0 ▸ liveExprIn_mask_iff.mpr hval, hH0 ▸ rcReachMs_mask_iff.mpr hRval,
    hH0 ▸ liveLpsIn_mask_iff.mpr hlps, hH0 ▸ rcReachMs_mask_iff.mpr hRlps,
    fun {Q} hQ => ?_, fun {Q} hQ => ?_⟩
  · dsimp only [lkCinfoValueOrNullSpec]
    refine ⟨hcCi.2.1, hdr, _, by fperm hmCi, ?_⟩
    rw [ite_eq_left (Or.inl htag1)]
    exact ⟨vp, valp, _, _, by fperm hmCi, by fperm hmDv, hQ⟩
  · dsimp only [lkCinfoCValFieldSpec]
    exact ⟨vp, cvp, lpsp, _, _, _, by fperm hmCi, by fperm hmDv, by fperm hmCv, hQ⟩

private theorem u_isDelta_sem_spec {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ (dv : LkDefinitionVal) (nm : LkName) (us : List LkLevel),
      cfg.lkenv.find? nm = some (.defnInfo dv) ∧ LiveCInfoIn H ci (.defnInfo dv) ∧
      RcReachMs cfg.R_env R H ci ∧ lkExprGetAppFn eE = .const nm us) → Q (ci, ()) m) :
    lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec (cfg.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm.to_memSafe with ⟨H0, hm0, hH0⟩
  have he0 : LiveExprIn H0 e eE := liveExprIn_mask_iff.mp (hH0 ▸ he)
  have hinv := msReach_to_liveHeapInv hm0
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ cell64 (cfg.st + 16#64) cfg.envP ⋆ R0) m := by
    rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs⟩ := hptrs
  dsimp only [lkTcIsDeltaSpec]
  refine liveExprIn_lkExprGetAppFnSpec hinv he0 fun hdP hhd => ?_
  refine liveExprIn_lkObjTagSpec hinv hhd ?_; dsimp only
  cases hdec : (lkExprAppDecomp eE).1 with
  | const nm ls =>
    rw [hdec] at hhd
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm ls)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine ⟨cfg.st, cfg.envP, _, by fperm hptrs, ?_⟩
    rw [ite_eq_right cfg.envPNe]
    refine ⟨cfg.rt, cfg.pool, _, hptrs, ?_⟩
    refine liveExprIn_const_ctorGet0 hinv hhd fun nmP hnm => ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    refine msReach_envFindLocal_spec hm0 ⟨_, by fperm hptrs⟩ hnm fun ci hci => ?_; dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]; exact hQ 0#64 fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨ciV, hciLive, hRci, _, hfind⟩ := hci hci0
      dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
      cases ciV with
      | defnInfo dv =>
        rcases hciLive with ⟨vp, hcCi, hdv⟩
        obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := liveCtor_sep hinv hcCi
        rw [ite_eq_right (by simp [hcCi.2.1])]
        refine ⟨hdr, _, by fperm hmHdr, ?_⟩
        have ht1 : hdr.tag.setWidth 32 = 1#32 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)]; exact htag
        rw [ite_eq_left ht1, ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        refine liveExprIn_const_ctorGet1 hinv hhd fun usP hus => ?_
        refine ⟨ls.length, liveList_lkListChainAt hinv hus, ?_⟩
        refine liveCInfoIn_lkCinfoNumLParamsSpec hinv (ci := .defnInfo dv) ⟨vp, hcCi, hdv⟩ ?_
        by_cases hlen : BitVec.ofNat 64 ls.length ≠
            BitVec.ofNat 64 (LkConstInfo.defnInfo dv).toConstantVal.levelParams.length
        · rw [ite_eq_left hlen]; exact hQ 0#64 fun h => absurd rfl h
        · rw [ite_eq_right hlen]
          have hfnEq : lkExprGetAppFn eE = .const nm ls := by
            have heEq : eE = (lkExprAppDecomp eE).2.foldl .app (.const nm ls) := by
              rw [← hdec, lkExprAppDecomp_eq]
            rw [heEq, u_getAppFn_foldl_app]; rfl
          exact hQ ci fun _ => ⟨dv, nm, ls, hfind,
            hH0 ▸ liveCInfoIn_mask_iff.mpr ⟨vp, hcCi, hdv⟩, hH0 ▸ rcReachMs_mask_iff.mpr hRci,
            hfnEq⟩
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        rcases hciLive with ⟨vp, hcCi, _⟩
        obtain ⟨hdr, _, htag, _, _, hmHdr⟩ := liveCtor_sep hinv hcCi
        rw [ite_eq_right (by simp [hcCi.2.1])]
        refine ⟨hdr, _, by fperm hmHdr, ?_⟩
        have htNe : hdr.tag.setWidth 32 ≠ 1#32 := by
          intro h; have htn := congrArg BitVec.toNat h
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega), htag] at htn
          cases htn
        simp only [htNe, ↓reduceIte, ne_eq, not_true_eq_false]
        split <;> exact hQ 0#64 fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#64 fun h => absurd rfl h
    · rename_i hEq; dsimp only [lkExprTag] at hEq; exact absurd hEq (by decide)

private theorem u_liveExpr_noFVar_instLParams (ps : List LkName) (us : List LkLevel) :
    ∀ {e : LkExpr}, lkExprNoFVar e = true →
      lkExprNoFVar (e.instantiateLParamsPure ps us) = true
  | e, h => by
    unfold LkExpr.instantiateLParamsPure
    by_cases hemp : ps.isEmpty ∨ us.isEmpty
    · rw [ite_eq_left hemp]; exact h
    · rw [ite_eq_right hemp]
      cases e with
      | bvar _ | sort _ | const _ _ | mvar _ | lit _ => rfl
      | fvar _ => simp [lkExprNoFVar] at h
      | app f a =>
        simp only [lkExprNoFVar, Bool.and_eq_true] at h ⊢
        exact ⟨u_liveExpr_noFVar_instLParams ps us h.1, u_liveExpr_noFVar_instLParams ps us h.2⟩
      | lam _ d b _ | forallE _ d b _ =>
        simp only [lkExprNoFVar, Bool.and_eq_true] at h ⊢
        exact ⟨u_liveExpr_noFVar_instLParams ps us h.1, u_liveExpr_noFVar_instLParams ps us h.2⟩
      | letE _ t val b _ =>
        simp only [lkExprNoFVar, Bool.and_eq_true] at h ⊢
        exact ⟨⟨u_liveExpr_noFVar_instLParams ps us h.1.1,
                u_liveExpr_noFVar_instLParams ps us h.1.2⟩,
               u_liveExpr_noFVar_instLParams ps us h.2⟩
      | mdata _ ch | proj _ _ ch => exact u_liveExpr_noFVar_instLParams ps us h

private theorem u_bound8Expr_noFVar : ∀ {e : LkExpr}, tcBound8Expr e = true →
    lkExprNoFVar e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, u_bound8Expr_noFVar h.1, u_bound8Expr_noFVar h.2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, u_bound8Expr_noFVar h.1, u_bound8Expr_noFVar h.2]
  | .letE _ t val b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, u_bound8Expr_noFVar h.1.1, u_bound8Expr_noFVar h.1.2,
      u_bound8Expr_noFVar h.2]
  | .mdata _ _, h | .fvar _, h | .mvar _, h | .lit _, h | .proj _ _ _, h => by
    simp [tcBound8Expr] at h

private theorem u_lkExprListLiveBvr_len {H : LkHeapMap} :
    ∀ {argEs : List LkExpr} {ptrs : List (BitVec 64)},
      LkExprListLiveBvr H argEs ptrs → argEs.length = ptrs.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, h => by
    unfold LkExprListLiveBvr at h; exact congrArg Nat.succ (u_lkExprListLiveBvr_len h.2)

private theorem u_lkExprListLiveBvr_getElem {H : LkHeapMap} :
    ∀ {argEs : List LkExpr} {ptrs : List (BitVec 64)} (h : LkExprListLiveBvr H argEs ptrs)
      (i : Nat) (hi : i < ptrs.length),
      LiveExprIn H (ptrs[i]'hi) (argEs[i]'(by rw [u_lkExprListLiveBvr_len h]; exact hi))
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _ => by unfold LkExprListLiveBvr at h; exact h.1
  | _ :: _, _ :: _, h, i + 1, hi => by
    unfold LkExprListLiveBvr at h
    exact u_lkExprListLiveBvr_getElem h.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem u_lkMkAppSpine_props :
    ∀ (args : List LkExpr) (fn : LkExpr),
      lkExprLC (lkMkAppSpine fn args) → tcNoLitProjMData (lkMkAppSpine fn args) = true →
      lkExprLC fn ∧ tcNoLitProjMData fn = true ∧
      ∀ a ∈ args, lkExprLC a ∧ tcNoLitProjMData a = true
  | [], fn, hlc, hnl => ⟨hlc, hnl, fun _ h => nomatch h⟩
  | a :: rest, fn, hlc, hnl => by
    have ⟨hfaLC, hfaNL, hrest⟩ := u_lkMkAppSpine_props rest (.app fn a) hlc hnl
    obtain ⟨hfLC, haLC⟩ := (lkExprLC_app_iff fn a).mp hfaLC
    simp only [tcNoLitProjMData, Bool.and_eq_true] at hfaNL
    exact ⟨hfLC, hfaNL.1, fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨haLC, hfaNL.2⟩) (hrest x)⟩

private theorem u_array64_eq : ∀ {xs ys : List (BitVec 64)} {a : BitVec 64}
    {Rx Ry : Mem 64 → Prop} {m : Mem 64},
    xs.length = ys.length → (array64 a xs ⋆ Rx) m → (array64 a ys ⋆ Ry) m → xs = ys
  | [], [], _, _, _, _, _, _, _ => rfl
  | x :: xs, y :: ys, a, _, _, _, hlen, hx, hy => by
    simp only [array64] at hx hy
    have hxy : x = y := Option.some.inj
      ((loadVal_cell64 (by fperm hx)).symm.trans (loadVal_cell64 (by fperm hy)))
    subst hxy
    exact congrArg (x :: ·) (u_array64_eq (Nat.succ.inj hlen) (by fperm hx) (by fperm hy))

private theorem u_appRevArgs_reach {rt : BitVec 64} {R_env R : BitVec 64 → Nat}
    {H : LkHeapMap} {m mSp : Mem 64} {P : Mem 64 → Prop}
    (hmSub : (P ⋆ Eq mSp) m) (hinv : LkLiveHeapInv rt H m) :
    ∀ {revArgs : List (BitVec 64)} {e hd : BitVec 64} {eE : LkExpr},
      revArgs.length = lkExprAppNumArgs eE → LiveExprIn H e eE → RcReachMs R_env R H e →
      lkAppRevArgsMem mSp e hd revArgs →
      ∀ p ∈ revArgs, RcReachMs R_env R H p
  | [], _, _, _, _, _, _, _, _, h => False.elim (List.not_mem_nil h)
  | arg :: rest, e, hd, eE, hlen, he, hRe, hsp, p, hp => by
      cases eE with
      | app fE aE =>
        rcases he with ⟨fp, ap, hc, hfp, hap⟩
        rcases hsp with ⟨fn, R0, R1, hmFn, hmArg, hRest⟩
        obtain ⟨hdr, Fc, _, _, _, hmC⟩ := liveCtor_sep hinv hc
        have hmFnAll : (cell64 (e + 8#64) fn ⋆ (P ⋆ R0)) m := by
          have h0 := sep_mono_r (fun _ heq => heq ▸ hmFn) hmSub; fperm h0
        have hmArgAll : (cell64 (e + 16#64) arg ⋆ (P ⋆ R1)) m := by
          have h0 := sep_mono_r (fun _ heq => heq ▸ hmArg) hmSub; fperm h0
        simp only [array64] at hmC
        have h16 : e + 8#64 + 8 = e + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [h16] at hmC
        have hfnEq : fn = fp := Option.some.inj
          ((loadVal_cell64 hmFnAll).symm.trans (loadVal_cell64 (by fperm hmC)))
        have hargEq : arg = ap := Option.some.inj
          ((loadVal_cell64 hmArgAll).symm.trans (loadVal_cell64 (by fperm hmC)))
        subst hfnEq; subst hargEq
        rcases List.mem_cons.mp hp with rfl | htl
        · exact rcReachMs_child_ctor hRe hc (by simp)
        · have hlen' : rest.length = lkExprAppNumArgs fE := by
            simp [lkExprAppNumArgs] at hlen; omega
          exact u_appRevArgs_reach hmSub hinv hlen' hfp
            (rcReachMs_child_ctor hRe hc (by simp)) hRest p htl
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _
      | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        simp [lkExprAppNumArgs] at hlen

private theorem u_fillRev_src_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R R_src A F Δ k e eE data capB old n m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H R (bufA A data capB) (bufF data capB old F) Δ k m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hReSrc : RcReachMs cfg.R_env R_src H e)
    (hd0 : data ≠ 0#64) (hold : old.length = n.toNat)
    (hnApp : n.toNat = lkExprAppNumArgs eE) (hnLe : n.toNat ≤ 0x01000000)
    (hQ : ∀ hd hdE ptrs argEs m', ptrs.length = n.toNat → argEs.length = ptrs.length →
      eE = lkMkAppSpine hdE argEs.reverse →
      LiveExprIn H hd hdE → LkExprListLiveBvr H argEs ptrs →
      (∀ p ∈ ptrs, RcReachMs cfg.R_env R_src H p) →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
          H R (bufA A data capB) (bufF data capB ptrs F) Δ k m') →
      Q (hd, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64]
      (e, data, n, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFillRev
  have h0 := v2Sem_u64VecFill_common true (ro := { ro with mem := ∅ }) (v2Sem_drop_ro hm)
    he hRe hd0 hold hnApp hnLe
    (Q := fun (hd, ()) m' =>
      ∀ revArgs' mSp', revArgs'.length = n.toNat → (array64 data revArgs' ⋆ Eq mSp') m' →
        (∀ p ∈ revArgs', RcReachMs cfg.R_env R_src H p) → Q (hd, ()) m')
    (fun hd hdE ptrs argEs m' hptrsLen hEsLen hspE hhd _ hLiveBvr _ hm' revArgs' mSp' hrevLen
        hmSp' hRevSrc => by
      have hmNR := hm' (by ext k; simp)
      have hArrP : ∃ Rp, (array64 data ptrs ⋆ Rp) m' := by
        rcases hmNR with ⟨_, mF, _, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem', _⟩
        rw [bufF, ite_eq_right hd0] at hmF; unfold u64VecMem at hmF
        have h1 := sep_mono (P := Eq mF) (fun _ hx => hx ▸ hmF) (by fperm hmem')
        exact ⟨_, by fperm h1⟩
      obtain ⟨Rp, hArrP⟩ := hArrP
      have hEqPtrs : ptrs = revArgs' := u_array64_eq (hptrsLen.trans hrevLen.symm) hArrP hmSp'
      subst hEqPtrs
      exact hQ hd hdE ptrs argEs m' hptrsLen hEsLen hspE hhd hLiveBvr hRevSrc
        fun hD' => v2Sem_add_ro hmNR hD')
  simp only [↓reduceIte, lkTcU64VecFillRevSpec] at h0 ⊢
  rcases h0 with ⟨hd, revArgs, old', mSp, Rsp, hrevLen, hold', hlt, hsp, hRsp, hmSp, hF⟩
  rcases hm.to_memSafe with ⟨Hraw, hmraw, hHraw⟩
  have hRevR : ∀ p ∈ revArgs, RcReachMs cfg.R_env R_src H p := fun p hp =>
    hHraw ▸ rcReachMs_mask_iff.mpr (u_appRevArgs_reach hmSp (msReach_to_liveHeapInv hmraw)
      (hrevLen.trans hnApp) (liveExprIn_mask_iff.mp (hHraw ▸ he))
      (rcReachMs_mask_iff.mp (hHraw ▸ hReSrc)) hsp p hp)
  exact ⟨hd, revArgs, old', mSp, Rsp, hrevLen, hold', hlt, hsp, hRsp, hmSp,
    fun m' hm' => hF m' hm' revArgs mSp hrevLen hm' hRevR⟩

private theorem u_liveExpr_tag_ne_app (eE : LkExpr) :
    BitVec.ofNat 32 (lkExprTag (lkExprGetAppFn eE)) ≠ 5#32 := by
  induction eE with
  | app f _ ih => exact ih
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _
  | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    simp [lkExprGetAppFn, lkExprTag]

private theorem u_lkExprLC_instLParams (ps : List LkName) (us : List LkLevel) :
    ∀ {e : LkExpr}, lkExprLC e → lkExprLC (e.instantiateLParamsPure ps us) := by
  intro e h
  have haux : ∀ (k : Nat) {x : LkExpr}, x.structLooseBVarRange ≤ k →
      (x.instantiateLParamsPure ps us).structLooseBVarRange ≤ k := by
    intro k x; induction x generalizing k with
    | bvar i => intro hlt; unfold LkExpr.instantiateLParamsPure; split <;> exact hlt
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro _; unfold LkExpr.instantiateLParamsPure; split <;> exact Nat.zero_le _
    | app f a ihf iha =>
      intro hlt; unfold LkExpr.instantiateLParamsPure; split
      · exact hlt
      · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hlt ⊢
        exact ⟨ihf k hlt.1, iha k hlt.2⟩
    | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
      intro hlt; unfold LkExpr.instantiateLParamsPure; split
      · exact hlt
      · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hlt ⊢
        exact ⟨ihd k hlt.1, Nat.sub_le_of_le_add (ihb (k + 1) (Nat.le_add_of_sub_le hlt.2))⟩
    | letE _ t val b _ iht ihv ihb =>
      intro hlt; unfold LkExpr.instantiateLParamsPure; split
      · exact hlt
      · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hlt ⊢
        exact ⟨⟨iht k hlt.1.1, ihv k hlt.1.2⟩,
          Nat.sub_le_of_le_add (ihb (k + 1) (Nat.le_add_of_sub_le hlt.2))⟩
    | mdata _ ch ih | proj _ _ ch ih =>
      intro hlt; unfold LkExpr.instantiateLParamsPure; split
      · exact hlt
      · exact ih k hlt
  exact Nat.le_zero.mp (haux 0 (Nat.le_of_eq h))

private theorem u_live_R {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq => by
  rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _, _, _, _,
    _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hqR := hLive q (by unfold rcSupp at hq ⊢; dsimp only; omega)
  rw [hH]; apply lkLiveObjAtH_mask_iff.mpr
  rcases hqR with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root (by
      unfold rcSupp at hq ⊢; dsimp only; omega)) ho⟩)

private theorem u_tcStRtHooks {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ R0) m := by
  rcases hm.to_memSafe with ⟨_, hm0, _⟩
  rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩

private theorem u_unfold_core_cCall_wp (Γ : Env) {tc e : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hspec :
      cCall Γ "lk_obj_tag" [i64] [i32] (e, ()) (fun (t, ()) m1 =>
        if t ≠ 4#32 then Q (0#64, ()) m1
        else cCall Γ "lk_tc_is_delta" [i64, i64] [i64] (tc, e, ()) (fun (ci, ()) m2 =>
          if ci = 0#64 then Q (0#64, ()) m2
          else ∃ (st rt pool : BitVec 64) (R : Mem 64 → Prop),
            (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m2 ∧
            cCall Γ "lk_ctor_get" [i64, i32] [i64] (e, 1#32, ()) (fun (us, ()) m3 =>
              if (us &&& 1#64) = 0#64 then
                cCall Γ "lk_tc_sync_env" [i64] [] (tc, ()) (fun () =>
                cCall Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64] (rt, pool, st + 136#64, e, ())
                  (fun (hit, ()) m4 =>
                    if hit = 2#64 then
                      cCall Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                        (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () m5 => Q (0#64, ()) m5) m4
                    else if hit ≠ 0#64 then
                      cCall Γ "lk_inc" [i64] [] (hit, ()) (fun () m5 => Q (hit, ()) m5) m4
                    else
                      cCall Γ "lk_cinfo_value_or_null" [i64, i32] [i64] (ci, 0#32, ())
                        (fun (val, ()) =>
                      cCall Γ "lk_cinfo_lparams" [i64] [i64] (ci, ()) (fun (lps, ()) =>
                      cCall Γ "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] [i64]
                        (rt, pool, val, lps, us, ()) (fun (res, ()) m7 =>
                          if res = 0#64 then
                            cCall Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                              (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () m8 => Q (0#64, ()) m8) m7
                          else
                            cCall Γ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
                              (rt, pool, st + 136#64, e, res, ()) (fun (ins, ()) m8 =>
                                if ins = 2#32 then
                                  cCall Γ "lk_dec" [i64, i64] [i32] (rt, res, ()) (fun _ =>
                                  cCall Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                                    (tc, 15#32, 0#64, 0#64, 0#64, ())
                                    (fun () m10 => Q (0#64, ()) m10)) m8
                                else Q (res, ()) m8) m7))) m4)) m3
              else
                cCall Γ "lk_cinfo_value_or_null" [i64, i32] [i64] (ci, 0#32, ()) (fun (val, ()) =>
                cCall Γ "lk_inc" [i64] [] (val, ()) (fun () m5 => Q (val, ()) m5)) m3) m2) m1) m) :
    Func.wp Γ TypeChecker.State.lk_tc_unfold_definition_core.body (tc, e, ()) m Q X := by
  have hSub : EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h
  dsimp [TypeChecker.State.lk_tc_unfold_definition_core]
  unfold Func.wp TypeChecker.State.lk_tc_unfold_definition_core_body
  refine wp_cCall hSub hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h1; sym => fsteps
  · rw [ite_eq_right ht] at h1; have ht4 : t = 4#32 := Decidable.of_not_not ht; subst ht4
    sym => fsteps_nogrp; ftactic =>
      refine wp_cCall hSub h1 fun (ci, ()) _ h2 => ?_; dsimp only at h2
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h2; subst hci; sym => fsteps
      · rw [ite_eq_right hci] at h2; rcases h2 with ⟨st, rt, pool, R, hm, h3⟩
        sym => fsteps_nogrp; ftactic =>
          refine wp_cCall hSub h3 fun (us, ()) _ h4 => ?_; dsimp only at h4
          by_cases hsc : (us &&& 1#64) = 0#64
          · rw [ite_eq_left hsc] at h4; clear hm R; sym => fsteps; ftactic =>
              refine wp_cCall hSub h4 fun () _ h4' => ?_
              sym => fsteps; ftactic =>
                refine wp_cCall hSub h4' fun (hit, ()) _ h5 => ?_; dsimp only at h5
                by_cases h2h : hit = 2#64
                · rw [ite_eq_left h2h] at h5; subst h2h; sym => fsteps_nogrp; ftactic =>
                    exact wp_cCall hSub h5 fun () _ h => by sym => fsteps
                · rw [ite_eq_right h2h] at h5
                  by_cases hne0 : hit ≠ 0#64
                  · rw [ite_eq_left hne0] at h5; sym => fsteps_nogrp; ftactic =>
                      exact wp_cCall hSub h5 fun () _ h => by sym => fsteps
                  · rw [ite_eq_right hne0] at h5
                    have hh0 : hit = 0#64 := Decidable.of_not_not hne0; subst hh0
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_cCall hSub h5 fun (val, ()) _ h6 => ?_
                      refine wp_cCall hSub h6 fun (lps, ()) _ h7 => ?_
                      refine wp_cCall hSub h7 fun (res, ()) _ h8 => ?_; dsimp only at h8
                      by_cases hr0 : res = 0#64
                      · rw [ite_eq_left hr0] at h8; subst hr0; sym => fsteps_nogrp; ftactic =>
                          exact wp_cCall hSub h8 fun () _ h => by sym => fsteps
                      · rw [ite_eq_right hr0] at h8; sym => fsteps_nogrp; ftactic =>
                          refine wp_cCall hSub h8 fun (ins, ()) _ h9 => ?_; dsimp only at h9
                          by_cases hi2 : ins = 2#32
                          · rw [ite_eq_left hi2] at h9; subst hi2; sym => fsteps_nogrp; ftactic =>
                              refine wp_cCall hSub h9 fun _ _ h10 => ?_
                              exact wp_cCall hSub h10 fun () _ h => by sym => fsteps
                          · rw [ite_eq_right hi2] at h9; sym => fsteps
          · rw [ite_eq_right hsc] at h4; sym => fsteps; ftactic =>
              refine wp_cCall hSub h4 fun (val, ()) _ h5 => ?_
              exact wp_cCall hSub h5 fun () _ h => by sym => fsteps

private theorem u_lift_clean_cCall {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, Env.QuotProofs.SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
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
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs}
    (hMem : Extern.mk nm as bs ∈ lkTcFullRecExterns)
    (hneU : nm ≠ "lk_tc_unfold_definition") (hneQ : nm ≠ "lk_env_is_quot_init")
    (hDisj : m.inter ro.mem = ∅)
    (h : sfMpzBoundLeCompiledEnv Ψ nm as bs xs m (fun r m' => m'.inter ro.mem = ∅ → Q r m')
      (fun _ _ _ _ => False)) :
    cCall (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k)
      nm as bs xs Q m :=
  ⟨_, v2Sem_lift_clean_roDisj api ro hΨM hΨLe hk3 hkb hPresSemAt hMonoSemAt hMem hneU hneQ hDisj h,
    fun _ _ hp => hp⟩

private theorem u_tcState_nodup :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem u_sat_decl : lkTcStateFullCertEnv.Sat lkEnvDeclFullSpecs := by
  have hSatTc : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self u_tcState_nodup
  have hsp : ∀ {s1 s2}, lkTcStateFullCertEnv.Sat (s1 ++ s2) →
      lkTcStateFullCertEnv.Sat s1 ∧ lkTcStateFullCertEnv.Sat s2 := fun {s1 s2} h =>
    ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩
  obtain ⟨ht0, _⟩ := hsp hSatTc
  obtain ⟨ht1, _⟩ := hsp ht0
  obtain ⟨ht2, _⟩ := hsp ht1
  obtain ⟨hsatEnv, _⟩ := hsp ht2
  obtain ⟨he0, _⟩ := hsp hsatEnv
  obtain ⟨he1, _⟩ := hsp he0
  obtain ⟨he2, _⟩ := hsp he1
  exact (hsp he2).2

private theorem u_defeq_weaken_nil {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed) (Γ : List VExpr) {e1 e2 T : VExpr}
    (hdef : IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v [] e1 e2 T)
    (hclT : T.ClosedN 0) :
    IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T := by
  have hL : CtxLift 0 Γ.length [] Γ := by
    simpa only [List.append_nil] using CtxLift.zero (Γ := []) (Δ := Γ) rfl
  have ⟨hc1, hc2⟩ := IsDefEqCastB.closedN hcl hdef
  simp only [List.length_nil] at hc1 hc2
  have h1 := IsDefEqCastB.liftN hcl (fun h => False.elim h) hL hdef
  rwa [VExpr.liftN_closed hc1, VExpr.liftN_closed hc2, VExpr.liftN_closed hclT] at h1

private theorem u_cinfoVal_cCall {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, Env.QuotProofs.SpecMono (Ψ p as bs))
    (k : Nat) {ci : BitVec 64} {ao : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (h : lkCinfoValueOrNullSpec (ci, ao, ()) m Q (fun _ _ _ _ => False)) :
    cCall (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k)
      "lk_cinfo_value_or_null" [i64, i32] [i64] (ci, ao, ()) Q m := by
  have hInDecl : ⟨"lk_cinfo_value_or_null", [i64, i32], [i64], lkCinfoValueOrNullSpec, false⟩ ∈
      lkEnvDeclFullSpecs := by
    dsimp only [lkEnvDeclFullSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hComp : sfMpzBoundLeCompiledEnv Ψ "lk_cinfo_value_or_null" [i64, i32] [i64]
      (ci, ao, ()) m Q (fun _ _ _ _ => False) :=
    sfMpzBoundLe_lift_asm (fun _ _ _ _ hs => Or.inl (Or.inl (Or.inl (Or.inr hs)))) _ _ _ _
      (Env.Sat.has_of_noExit_false u_sat_decl hInDecl rfl _ _ _ _ h)
  have hL1 : sfCanonΓL1 lkSfRtLiveMod ro "lk_cinfo_value_or_null" [i64, i32] [i64]
      (ci, ao, ()) m Q (fun _ _ _ _ => False) :=
    sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (f := lk_cinfo_value_or_null) ro hΨM
      v2Tc4_cinfoValueOrNull_mem_reachL1 (xs := (ci, ao, ())) (m := m) (Q := Q) hComp
  have hNotHook : "lk_cinfo_value_or_null" ∉ lkSfAccHookMod.fns.map Fn.name := by
    have hchk : (lkSfAccHookMod.fns.map Fn.name).elem "lk_cinfo_value_or_null" = false := by
      t_kernel_rfl
    intro hm; rw [List.elem_eq_true_of_mem hm] at hchk; cases hchk
  have hΓ1b : foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      "lk_cinfo_value_or_null" [i64, i32] [i64] (ci, ao, ()) m Q (fun _ _ _ _ => False) := by
    have hfold : ∀ (fs : List Fn) (Γ0 : Env),
        "lk_cinfo_value_or_null" ∉ fs.map Fn.name →
        Γ0 "lk_cinfo_value_or_null" [i64, i32] [i64] (ci, ao, ()) m Q (fun _ _ _ _ => False) →
        foldFnEnv ro Ψ1b Γ0 fs "lk_cinfo_value_or_null" [i64, i32] [i64]
          (ci, ao, ()) m Q (fun _ _ _ _ => False) := by
      intro fs; induction fs with
      | nil => intro _ _ h0; exact h0
      | cons f rest ih =>
        intro Γ0 hnin h0
        simp only [List.map_cons, List.mem_cons, not_or] at hnin
        exact ih _ hnin.2 (by dsimp only [extendFnEnv]; rw [ite_eq_right hnin.1]; exact h0)
    exact hfold lkSfAccHookMod.fns _ hNotHook hL1
  have hExtMem : ("lk_cinfo_value_or_null", [i64, i32], [i64]) ∈
      lkSfTcEngineSccMod.externs.map Extern.sig :=
    List.mem_of_elem_eq_true (by t_kernel_rfl)
  have hNotScc : "lk_cinfo_value_or_null" ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
    have hchk : (lkSfTcEngineSccMod.fns.map Fn.name).elem "lk_cinfo_value_or_null" = false := by
      t_kernel_rfl
    intro hm; rw [List.elem_eq_true_of_mem hm] at hchk; cases hchk
  exact ⟨_, api.hext _ k _ _ _ hExtMem hNotScc _ _ _ _ hΓ1b, fun _ _ hp => hp⟩

private theorem u_cinfoLps_cCall {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, Env.QuotProofs.SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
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
    {ci : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (hDisj : m.inter ro.mem = ∅)
    (h : lkCinfoCValFieldSpec 1 (ci, ()) m (fun r m' => m'.inter ro.mem = ∅ → Q r m')
      (fun _ _ _ _ => False)) :
    cCall (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k)
      "lk_cinfo_lparams" [i64] [i64] (ci, ()) Q m := by
  have hInDecl : ⟨"lk_cinfo_lparams", [i64], [i64], lkCinfoCValFieldSpec 1, false⟩ ∈
      lkEnvDeclFullSpecs := by
    dsimp only [lkEnvDeclFullSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hComp : sfMpzBoundLeCompiledEnv Ψ "lk_cinfo_lparams" [i64] [i64]
      (ci, ()) m (fun r m' => m'.inter ro.mem = ∅ → Q r m') (fun _ _ _ _ => False) :=
    sfMpzBoundLe_lift_asm (fun _ _ _ _ hs => Or.inl (Or.inl (Or.inl (Or.inr hs)))) _ _ _ _
      (Env.Sat.has_of_noExit_false u_sat_decl hInDecl rfl _ _ _ _ h)
  exact u_lift_clean_cCall api ro hΨM hΨLe hk3 hkb hPresSemAt hMonoSemAt
    (List.mem_of_getElem? (i := 19) rfl) (by decide) (by decide) hDisj hComp

private theorem u_mkMax_bound {lps : List LkName} {v : Nat → Nat} {x y : LkLevel} {na nb : Nat}
    (hx : ∀ x', lkLevelToVLevel lps x = some x' → x'.eval v ≤ na)
    (hy : ∀ y', lkLevelToVLevel lps y = some y' → y'.eval v ≤ nb) :
    ∀ u', lkLevelToVLevel lps (LkLevel.mkMax x y) = some u' → u'.eval v ≤ max na nb := by
  intro u' h; unfold LkLevel.mkMax at h
  split at h; · exact Nat.le_trans (hx u' h) (Nat.le_max_left _ _)
  split at h; · exact Nat.le_trans (hy u' h) (Nat.le_max_right _ _)
  split at h; · exact Nat.le_trans (hx u' h) (Nat.le_max_left _ _)
  split at h; · exact Nat.le_trans (hx u' h) (Nat.le_max_left _ _)
  split at h; · exact Nat.le_trans (hy u' h) (Nat.le_max_right _ _)
  split at h
  · split at h
    · exact Nat.le_trans (hx u' h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hy u' h) (Nat.le_max_right _ _)
  · simp only [lkLevelToVLevel] at h
    cases h1 : lkLevelToVLevel lps x with
    | none => rw [h1] at h; cases h
    | some x' =>
      cases h2 : lkLevelToVLevel lps y with
      | none => rw [h1, h2] at h; cases h
      | some y' =>
        rw [h1, h2] at h; simp only [Option.some.injEq] at h; subst h
        have h1' := hx x' h1; have h2' := hy y' h2
        simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> omega

private theorem u_eval_le_tc3 {lps : List LkName} {v : Nat → Nat} (hv3 : ∀ i, v i ≤ 3) :
    ∀ (u : LkLevel) (u' : VLevel), lkLevelToVLevel lps u = some u' → u'.eval v ≤ tcEvalLevel3 u
  | .zero, _, h => by simp [lkLevelToVLevel] at h; subst h; exact Nat.zero_le _
  | .succ a, _, h => by
    simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      rw [ha] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      have := u_eval_le_tc3 hv3 a a' ha; simp only [VLevel.eval, tcEvalLevel3]; omega
  | .max a b, _, h => by
    simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h; subst h
        have h1 := u_eval_le_tc3 hv3 a a' ha; have h2 := u_eval_le_tc3 hv3 b b' hb
        simp only [VLevel.eval, tcEvalLevel3, Nat.max_def]; split <;> (try split) <;> omega
  | .imax a b, _, h => by
    simp only [lkLevelToVLevel] at h
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at h; cases h
    | some a' =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at h; cases h
      | some b' =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h; subst h
        have h1 := u_eval_le_tc3 hv3 a a' ha; have h2 := u_eval_le_tc3 hv3 b b' hb
        simp only [VLevel.eval, tcEvalLevel3, Nat.max_def];
        split <;> (try split) <;> (try split) <;> omega
  | .param nm, _, h => by
    simp only [lkLevelToVLevel] at h
    cases hi : lkLookupParamIdx lps nm with
    | none => rw [hi] at h; cases h
    | some idx =>
      rw [hi] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact hv3 idx
  | .mvar _, _, h => by simp [lkLevelToVLevel] at h

private theorem u_lookupParam_bound {lps : List LkName} {v : Nat → Nat} (hv3 : ∀ i, v i ≤ 3)
    (nm : LkName) :
    ∀ (ps : List LkName) (vs : List LkLevel),
      (∀ l ∈ vs, ∀ l', lkLevelToVLevel lps l = some l' → l'.eval v ≤ 3) →
      ∀ u', lkLevelToVLevel lps ((lkLookupParam ps vs nm).getD (.param nm)) = some u' →
        u'.eval v ≤ 3 := by
  intro ps; induction ps with
  | nil =>
    intro vs _ u' h; simp only [lkLookupParam, Option.getD_none] at h
    exact u_eval_le_tc3 hv3 (.param nm) u' h
  | cons p pr ih =>
    intro vs hvs u' h; cases vs with
    | nil =>
      simp only [lkLookupParam, Option.getD_none] at h
      exact u_eval_le_tc3 hv3 (.param nm) u' h
    | cons y yr =>
      simp only [lkLookupParam] at h
      split at h
      · exact hvs y List.mem_cons_self u' h
      · exact ih yr (fun l hl => hvs l (List.mem_cons_of_mem _ hl)) u' h

private theorem u_sort6_instRel {lps : List LkName} {v : Nat → Nat} (hv3 : ∀ i, v i ≤ 3)
    {ps : List LkName} {vs : List LkLevel}
    (hvs : ∀ l ∈ vs, ∀ l', lkLevelToVLevel lps l = some l' → l'.eval v ≤ 3) :
    ∀ {e r : LkExpr}, tcBound8Expr e = true → v2ExprInstRel ps vs e r →
      v2Sort6Bound lps v r := by
  have hSub : ∀ {u ru : LkLevel} {u' : VLevel}, v2LevelInstRel ps vs u ru →
      lkLevelToVLevel lps ru = some u' → u'.eval v ≤ tcEvalLevel3 u := by
    intro u; induction u with
    | zero => intro ru u' hrel h; subst hrel; exact u_eval_le_tc3 hv3 .zero u' h
    | succ a ih =>
      intro ru u' hrel h; unfold v2LevelInstRel at hrel; split at hrel
      · subst hrel; exact u_eval_le_tc3 hv3 (.succ a) u' h
      · rcases hrel with ⟨ra, hra, rfl⟩
        simp only [lkLevelToVLevel] at h
        cases ha : lkLevelToVLevel lps ra with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have := ih hra ha; simp only [VLevel.eval, tcEvalLevel3]; omega
    | max a b iha ihb =>
      intro ru u' hrel h; unfold v2LevelInstRel at hrel; split at hrel
      · subst hrel; exact u_eval_le_tc3 hv3 (.max a b) u' h
      · rcases hrel with ⟨ra, rb, hra, hrb, rfl | ⟨rfl, rfl, rfl⟩⟩
        · exact u_mkMax_bound (fun a' ha => iha hra ha) (fun b' hb => ihb hrb hb) u' h
        · exact u_eval_le_tc3 hv3 (.max ra rb) u' h
    | imax a b iha ihb =>
      intro ru u' hrel h; unfold v2LevelInstRel at hrel; split at hrel
      · subst hrel; exact u_eval_le_tc3 hv3 (.imax a b) u' h
      · rcases hrel with ⟨ra, rb, hra, hrb, rfl | ⟨rfl, rfl, rfl⟩⟩
        · have hTc : tcEvalLevel3 (.imax a b) = max (tcEvalLevel3 a) (tcEvalLevel3 b) := rfl
          rw [hTc]
          have hIm : ∀ (x y : LkLevel),
              (∀ x', lkLevelToVLevel lps x = some x' → x'.eval v ≤ tcEvalLevel3 a) →
              (∀ y', lkLevelToVLevel lps y = some y' → y'.eval v ≤ tcEvalLevel3 b) →
              lkLevelToVLevel lps (LkLevel.mkIMax x y) = some u' →
              u'.eval v ≤ max (tcEvalLevel3 a) (tcEvalLevel3 b) := by
            intro x y hx hy h0; unfold LkLevel.mkIMax at h0
            split at h0; · exact u_mkMax_bound hx hy u' h0
            split at h0; · simp [lkLevelToVLevel] at h0; subst h0; exact Nat.zero_le _
            split at h0; · exact Nat.le_trans (hy u' h0) (Nat.le_max_right _ _)
            split at h0; · exact Nat.le_trans (hx u' h0) (Nat.le_max_left _ _)
            simp only [lkLevelToVLevel] at h0
            cases h1 : lkLevelToVLevel lps x with
            | none => rw [h1] at h0; cases h0
            | some x' =>
              cases h2 : lkLevelToVLevel lps y with
              | none => rw [h1, h2] at h0; cases h0
              | some y' =>
                rw [h1, h2] at h0; simp only [Option.some.injEq] at h0; subst h0
                have h1' := hx x' h1; have h2' := hy y' h2
                simp only [VLevel.eval, Nat.max_def]; split <;> (try split) <;> (try split) <;>
                  omega
          exact hIm ra rb (fun a' ha => iha hra ha) (fun b' hb => ihb hrb hb) h
        · exact u_eval_le_tc3 hv3 (.imax ra rb) u' h
    | param nm =>
      intro ru u' hrel h; unfold v2LevelInstRel at hrel; split at hrel
      · subst hrel; exact u_eval_le_tc3 hv3 (.param nm) u' h
      · subst hrel; exact u_lookupParam_bound hv3 nm ps vs hvs u' h
    | mvar nm =>
      intro ru u' hrel h; subst hrel; exact u_eval_le_tc3 hv3 (.mvar nm) u' h
  intro e; induction e with
  | bvar _ => intro r _ hr; subst hr; trivial
  | sort u =>
    intro r hb hr; rcases hr with ⟨ru, hru, rfl⟩
    simp only [tcBound8Expr, decide_eq_true_eq] at hb
    intro u' hu'; have := hSub hru hu'; omega
  | const nm us =>
    intro r hb hr; rcases hr with ⟨rus, hrus, rfl⟩
    simp only [tcBound8Expr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
    have haux : ∀ {xs ys}, v2LevelListInstRel ps vs xs ys →
        (∀ x ∈ xs, tcEvalLevel3 x ≤ 3) →
        ∀ y ∈ ys, ∀ y', lkLevelToVLevel lps y = some y' → y'.eval v ≤ 3 := by
      intro xs; induction xs with
      | nil =>
        intro ys hall; cases ys with
        | nil => intro _ _ hm; cases hm
        | cons _ _ => exact False.elim hall
      | cons x rest ih =>
        intro ys hall; cases ys with
        | nil => exact False.elim hall
        | cons y rrest =>
          intro hxs z hz z' hz'
          rcases List.mem_cons.mp hz with rfl | htl
          · have := hSub hall.1 hz'; have := hxs _ List.mem_cons_self; omega
          · exact ih hall.2 (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) z htl z' hz'
    exact haux hrus hb.2
  | app f a ihf iha =>
    intro r hb hr; rcases hr with ⟨_, _, hf, ha, rfl⟩
    simp only [tcBound8Expr, Bool.and_eq_true] at hb; exact ⟨ihf hb.1 hf, iha hb.2 ha⟩
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    intro r hb hr; rcases hr with ⟨_, _, hd, hb', rfl⟩
    simp only [tcBound8Expr, Bool.and_eq_true] at hb; exact ⟨ihd hb.1 hd, ihb hb.2 hb'⟩
  | letE _ t val b _ iht ihv ihb =>
    intro r hb hr; rcases hr with ⟨_, _, _, ht, hv, hb', rfl⟩
    simp only [tcBound8Expr, Bool.and_eq_true] at hb
    exact ⟨iht hb.1.1 ht, ihv hb.1.2 hv, ihb hb.2 hb'⟩
  | fvar _ | mvar _ | lit _ | mdata _ _ | proj _ _ _ => intro _ hb _; simp [tcBound8Expr] at hb

public section

/-! ## 1. Exact-RC + Full `.letE`-Supporting `lk_tc_unfold_definition_core` in `semAt` -/

/-- Exact-RC + full `.letE`-supporting semantic `lk_tc_unfold_definition_core` in `semAt Γ1b k`
(`minFloor + 4 * stepCost ≤ k ≤ maxB`)! -/
theorem v2Sem_unfoldCore_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, Env.QuotProofs.SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {k : Nat} (hk4 : minFloor + 4 * stepCost ≤ k) (hkb : k ≤ maxB)
    (hPresSemAt : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) (k - stepCost)
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) (k - stepCost)
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) (k - stepCost)
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) (k - stepCost)
        g a b xs m Q E)
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : DefEqsConstInvB bud env)
    (hBudDe : SfBudAll3DefEqOk bud env)
    (_hUses : EnvUsesOnlyDeclared env)
    (_hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hv3 : ∀ i, v i ≤ 3)
    (hDefnCast : ∀ nm dv, cfg.lkenv.find? nm = some (.defnInfo dv) →
      ∃ (vc : VConstant) (val' : VExpr),
        env.constants (lkNameToVName nm) = some vc ∧
        vc.uvars = dv.toConstantVal.levelParams.length ∧
        env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩ ∧
        ∀ ws, ws.length = vc.uvars →
          bud.okDefEq ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars),
            val', vc.type⟩ ws →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv
            dv.toConstantVal.levelParams (fun i => ws.getD i 0) .empty dv.value val')
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hQ : ∀ r H' m' dyn', MsStep cfg.R_env R H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ lkExprNoMData rE = true ∧
        (∀ id, v2LkExprHasFVar id rE → False) ∧ (∀ u, eE = .sort u → False) ∧
        (v2Sort7Type lps v eE → v2Sort7Type lps v rE) ∧
        (v2Sort6Bound lps v eE → v2Sort6Bound lps v rE) ∧
        ∀ (Δ0 : VLCtx) (e' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
          TrExprS env cfg.lkenv lps Δ0 eE e' →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0 eE e' →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ0.toVCtx e' T →
          ∃ r', lkExprNoFVar rE = true ∧ lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
            TrExprS env cfg.lkenv lps Δ0 rE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) cfg.lkenv lps v Δ0 rE r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx e' r' T) →
      Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_unfold_definition_core" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ' := semAt Γ1b (k - stepCost)
  have hfCore : TypeChecker.State.lk_tc_unfold_definition_core ∈ lkSfTcEngineSccMod.fns := by
    have hInOwn : TypeChecker.State.lk_tc_unfold_definition_core ∈ lkTcEngineOwn_fns := by
      simp only [lkTcEngineOwn_fns, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      dsimp only [TypeChecker.State.lkTcState_fns, TypeChecker.State.lkTcStateSrc_fns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨TypeChecker.State.lk_tc_unfold_definition_core, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
  have hCall : ∀ {nm as bs xs m0} {k0 : Post bs},
      Extern.mk nm as bs ∈ lkTcFullRecExterns →
      nm ≠ "lk_tc_unfold_definition" → nm ≠ "lk_env_is_quot_init" →
      m0.inter ro.mem = ∅ →
      sfMpzBoundLeCompiledEnv Ψ nm as bs xs m0 (fun r m' => m'.inter ro.mem = ∅ → k0 r m')
        (fun _ _ _ _ => False) →
      cCall Γ' nm as bs xs k0 m0 :=
    fun hMem hneU hneQ hD h =>
      u_lift_clean_cCall api ro hΨM hΨLe (by omega) (by omega) hPresSemAt hMonoSemAt
        hMem hneU hneQ hD h
  have hDisj0 := v2Sem_to_roDisj hm
  have hinv := msReach_to_liveHeapInv hm.to_memSafe.choose_spec.1
  have hH0 := hm.to_memSafe.choose_spec.2
  have hnd0 := v2Sem_to_noDangling hm
  have hLiveR0 := u_live_R hm
  refine api.hstep Γ1b k TypeChecker.State.lk_tc_unfold_definition_core hfCore
    (by omega) (by omega) hkb (cfg.tc, e, ()) m Q _ (u_unfold_core_cCall_wp Γ' ?_)
  refine hCall (List.mem_of_getElem? (i := 0) rfl) (by decide) (by decide) hDisj0
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec hinv (liveExprIn_mask_iff.mp (hH0 ▸ he)) ?_))
  dsimp only
  cases eE with
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4]; intro _
    rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine hCall (List.mem_of_getElem? (i := 106) rfl) (by decide) (by decide) hDisj0
      (sfMpzBoundLe_lift_asm (sfAssemblyCore_extraCompiledSpecs Ψ).has_isDelta _ _ _ _
        (u_isDelta_sem_spec hm he fun ci hci _ => ?_))
    dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact hQ 0#64 H m dyn (msStep_refl _ _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [ite_eq_left rfl]; exact hm) fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨dv, nm1, us1, hfind1, hciLive, hRci, hfnEq⟩ := hci hci0
      simp only [lkExprGetAppFn, LkExpr.const.injEq] at hfnEq
      obtain ⟨rfl, rfl⟩ := hfnEq
      obtain ⟨vc, val', hvc, huv, hdefeq, htrVal⟩ := hDefnCast nm dv hfind1
      have hdvB8 := hLkNi nm (.defnInfo dv) hfind1
      have hptrs : ∃ Rp, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
          cell64 (cfg.st + 8#64) cfg.pool ⋆ Rp) m := by
        rcases hm.to_memSafe with ⟨_, hm0, _⟩
        rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
        unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rp, hptrs⟩ := hptrs
      refine ⟨cfg.st, cfg.rt, cfg.pool, Rp, hptrs, ?_⟩
      have heSub : LiveExprIn hm.to_memSafe.choose e (.const nm us) :=
        liveExprIn_mask_iff.mp (hH0 ▸ he)
      rcases heSub with ⟨nmp, usp, hcE, hnmE, husE, husDb⟩
      have hRus : RcReachMs cfg.R_env R H usp :=
        hH0 ▸ rcReachMs_mask_iff.mpr (rcReachMs_child_ctor (rcReachMs_mask_iff.mp (hH0 ▸ hRe))
          hcE (by simp))
      refine hCall (List.mem_of_getElem? (i := 4) rfl) (by decide) (by decide) hDisj0
        (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.ctorGet_has _ _ _ _
          (UnivTcDefEqDeltaWpBase.liveCtor_ctorGetSpec hinv hcE (i := 1) (by simp) (by decide) ?_))
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]; intro _
      obtain ⟨valp, lpsp, hval, hRval, hlps, hRlps, hValSpec, hLpsSpec⟩ :=
        u_defn_val_lps hm hciLive hRci
      have hDeltaSem : ∀ (rE : LkExpr), v2ExprInstRel dv.toConstantVal.levelParams us dv.value rE →
          ∀ (Δ0 : VLCtx) (e' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
          TrExprS env cfg.lkenv lps Δ0 (.const nm us) e' →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
            (.const nm us) e' →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ0.toVCtx e' T →
          ∃ r', lkExprNoFVar rE = true ∧ lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
            TrExprS env cfg.lkenv lps Δ0 rE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0
              rE r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx e' r' T := by
        intro rE hRel Δ0 e' T hwf0 htr0 _ hT0
        cases htr0 with
        | const hus' =>
          obtain ⟨r', hlcR, hnlR, _, htrR, hcbR, hdef⟩ :=
            v2Tc4_delta_const_isDefEqCastB hmE hSt hConst
            hBudDe hLkNi hvPos hwf0 hfind1 hvc huv hdefeq htrVal hus' hT0 hRel
          exact ⟨r', v2ExprInstRel_noFVar (u_bound8Expr_noFVar hdvB8.2.2.2.1) hRel,
            hlcR, hnlR, htrR, hcbR, hdef⟩
      by_cases husSc : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left husSc]
        refine hCall (List.mem_of_getElem? (i := 9) rfl) (by decide) (by decide) hDisj0
          (v2Sem_syncEnv_ok hm fun _ => ?_)
        have hslot : SfCacheSlot.unfold.addr cfg.st = cfg.st + 136#64 := rfl
        rw [← hslot]
        refine hCall (List.mem_of_getElem? (i := 10) rfl) (by decide) (by decide) hDisj0
          (v2Sem_mapFind_ok (slot := .unfold) hm he fun hit m4 hm4 hhit hD4 => ?_); dsimp only
        have hm4' := hm4 hD4
        by_cases hh2 : hit = 2#64
        · rw [ite_eq_left hh2]
          refine hCall (List.mem_of_getElem? (i := 2) rfl) (by decide) (by decide) hD4
            (v2Sem_setErr_ok (extInv := extInv) (fun hle h => extMono hle h) hm4' (by decide)
              (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H5 m5 hext5 hm5 hD5 =>
              let ⟨dyn5, h1, h2, h3, h4, h5, h6, h7, h8, hm5'⟩ := hm5 hD5
              hQ 0#64 H5 m5 dyn5 (msStep_of_heapExt hext5) ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
                (by rw [ite_eq_left rfl]; exact hm5') fun h => absurd rfl h)
        · rw [ite_eq_right hh2]
          by_cases hh0 : hit ≠ 0#64
          · rw [ite_eq_left hh0]
            obtain ⟨kE, rE, pfx, ngIdx, hrLive, heqv, _, _, hEnt⟩ := hhit hh0 hh2
            refine hCall (List.mem_of_getElem? (i := 1) rfl) (by decide) (by decide) hD4
              (v2Sem_inc_ok hm4' (fun hle h => extMono hle h)
                (liveExprIn_liveObjAtH hrLive) fun H5 m5 hext5 hm5 hD5 =>
                hQ hit H5 m5 dyn (msStep_of_heapExt hext5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  (by rw [ite_eq_right hh0]; exact hm5 hD5) fun _ => by
                    obtain ⟨_, _, hnmK, hnmR, _, hcl, _⟩ := hEnt
                    have ⟨hnfEq, _⟩ := lkExpr_eqv_fvar_props (pfx := pfx) (idx := ngIdx)
                      hnmK rfl heqv
                    have hnfK : lkExprNoFVar kE = true := hnfEq.trans rfl
                    obtain ⟨hnlV, hnfV, hlcV, h7V, h6V, hAll⟩ := hcl hnfK
                    refine ⟨rE, liveExprIn_mono hext5.1 hrLive, hnmR,
                      (fun _ hid => v2LkExprHasFVar_noFVar_false hnfV hid),
                      (fun _ h => by cases h),
                      (fun h7 => h7V ((v2Sort7Type_eqv_iff hnmK rfl heqv).mpr h7)),
                      (fun h6 => h6V ((v2Sort6Bound_eqv_iff hnmK rfl heqv).mpr h6)),
                      fun Δ0 e' T hwf0 htr0 hcb0 hT0 => ?_⟩
                    obtain ⟨v', htrV, hcbV, hdefT⟩ := hAll Δ0 e' T hwf0
                      (trExprS_of_eqv (lkExpr_eqv_symm _ _ heqv) htr0)
                      (v2TrCastB_of_eqv (lkExpr_eqv_symm _ _ heqv) hcb0) hT0
                    exact ⟨v', hnfV, hlcV, hnlV, htrV, hcbV, hdefT⟩)
          · rw [ite_eq_right hh0]
            obtain ⟨valp4, lpsp4, hval4, hRval4, hlps4, hRlps4, hValSpec4, hLpsSpec4⟩ :=
              u_defn_val_lps hm4' hciLive hRci
            refine u_cinfoVal_cCall api ro hΨM (k - stepCost) (hValSpec4 ?_)
            refine u_cinfoLps_cCall api ro hΨM hΨLe (by omega) (by omega) hPresSemAt hMonoSemAt hD4
              (hLpsSpec4 fun _ => ?_)
            have husM : LiveLevelsIn H usp us := hH0 ▸ liveLvlsIn_mask_iff.mpr husE
            refine ⟨_, v2Sem_instLParams_semAt_ok api ro hPresSemAt hMonoSemAt hm4'
              (fun hle h => extMono hle h) (fun h => extFramed h)
              hval4 hlps4 husM husDb fun res H7 m7 hst7 hm7' hres7 => ?_,
              fun _ _ hp => hp⟩
            dsimp only; have hD7 := v2Sem_to_roDisj hm7'
            by_cases hres0 : res = 0#64
            · rw [ite_eq_left hres0]; rw [ite_eq_left hres0] at hm7'
              refine hCall (List.mem_of_getElem? (i := 2) rfl) (by decide) (by decide) hD7
                (v2Sem_setErr_ok (extInv := extInv) (fun hle h => extMono hle h) hm7' (by decide)
                  (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H8 m8 hext8 hm8 hD8 =>
                  let ⟨dyn8, h1, h2, h3, h4, h5, h6, h7, h8, hm8'⟩ := hm8 hD8
                  hQ 0#64 H8 m8 dyn8 (msStep_trans hnd0 hLiveR0 hst7 (msStep_of_heapExt hext8))
                    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
                    (by rw [ite_eq_left rfl]; exact hm8') fun h => absurd rfl h)
            · rw [ite_eq_right hres0]; rw [ite_eq_right hres0] at hm7'
              obtain ⟨rE, hresLive, hRel⟩ := hres7 hres0
              have hrNf : lkExprNoFVar rE = true :=
                v2ExprInstRel_noFVar (u_bound8Expr_noFVar hdvB8.2.2.2.1) hRel
              have hrNl : tcNoLitProjMData rE = true :=
                v2ExprInstRel_noLitProjMData (tc_bound8Expr_noLitProjMData hdvB8.2.2.2.1) hRel
              have hrNm : lkExprNoMData rE = true := tc_noLitProjMData_noMData hrNl
              have hrLC : lkExprLC rE := (v2ExprInstRel_lkExprLC hRel).trans hdvB8.2.2.2.2
              have he7 : LiveExprIn H7 e (.const nm us) := liveExprIn_msStep hst7 hRe he
              refine hCall (List.mem_of_getElem? (i := 12) rfl) (by decide) (by decide) hD7
                (v2Sem_mapInsert_ok (slot := .unfold) hm7' (fun hle h => extMono hle h)
                  (fun h => extFramed h) he7 hresLive
                  (fun {pfx ngIdx} _ _ =>
                    ⟨lkExprFVarsGenFresh_of_noFVar _ _ rfl,
                     lkExprFVarsGenFresh_of_noFVar _ _ hrNf, rfl, hrNm,
                     (fun _ h => by cases h),
                     fun _ => ⟨hrNl, hrNf, hrLC,
                       fun h7 => v2Sort6Bound_to_sort7Type
                         (u_sort6_instRel hv3 h7 hdvB8.2.2.2.1 hRel),
                       fun h6 => u_sort6_instRel hv3 h6 hdvB8.2.2.2.1 hRel,
                       fun Δ0 k' T hwf0 htr0 hcb0 hT0 =>
                         let ⟨r', _, _, _, htrR, hcbR, hdef⟩ :=
                           hDeltaSem rE hRel Δ0 k' T hwf0 htr0 hcb0 hT0
                         ⟨r', htrR, hcbR, hdef⟩⟩,
                     (fun h => by cases h)⟩)
                  fun ins H8 m8 hst8 hm8 hD8 => ?_)
              dsimp only; have hm8' := hm8 hD8
              have hst08 : MsStep cfg.R_env R H H8 :=
                msStep_trans hnd0 hLiveR0 hst7 (msStep_weaken_add1 hst8)
              by_cases hins2 : ins = 2#32
              · rw [ite_eq_left hins2]
                refine hCall (List.mem_of_getElem? (i := 3) rfl) (by decide) (by decide) hD8
                  (v2Sem_dec_ok hm8' (fun hle h => extMono hle h) (fun h => extFramed h)
                    fun _ H9 m9 hst9 hm9 hD9 => ?_)
                refine hCall (List.mem_of_getElem? (i := 2) rfl) (by decide) (by decide) hD9
                  (v2Sem_setErr_ok (extInv := extInv) (fun hle h => extMono hle h) (hm9 hD9)
                    (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                    fun H10 m10 hext10 hm10 hD10 =>
                    let ⟨dyn10, h1, h2, h3, h4, h5, h6, h7, h8, hm10'⟩ := hm10 hD10
                    hQ 0#64 H10 m10 dyn10
                      (msStep_trans hnd0 hLiveR0 hst08
                        (msStep_trans (v2Sem_to_noDangling hm8')
                          (fun q hq => u_live_R hm8' q (by
                            unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega))
                          hst9 (msStep_of_heapExt hext10)))
                      ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
                      (by rw [ite_eq_left rfl]; exact hm10') fun h => absurd rfl h)
              · rw [ite_eq_right hins2]
                have hRres7 : RcReachMs cfg.R_env (rcAdd1 R res) H7 res :=
                  TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)
                exact hQ res H8 m8 dyn hst08 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  (by rw [ite_eq_right hres0]; exact hm8')
                  fun _ => ⟨rE, liveExprIn_msStep hst8 hRres7 hresLive, hrNm,
                    (fun _ hid => v2LkExprHasFVar_noFVar_false hrNf hid),
                    (fun _ h => by cases h),
                    (fun h7 => v2Sort6Bound_to_sort7Type
                      (u_sort6_instRel hv3 h7 hdvB8.2.2.2.1 hRel)),
                    (fun h6 => u_sort6_instRel hv3 h6 hdvB8.2.2.2.1 hRel),
                    hDeltaSem rE hRel⟩
      · rw [ite_eq_right husSc]
        have husNil : us = [] := by
          cases us with
          | nil => rfl
          | cons _ _ =>
            rcases husE with ⟨_, _, hcU, _⟩
            have hns := hcU.2.1; unfold isTaggedScalar at hns
            exact absurd (by simpa using hns) husSc
        subst husNil
        have hRelNil : v2ExprInstRel dv.toConstantVal.levelParams [] dv.value dv.value :=
          v2ExprInstRel_self dv.value (Or.inr (Or.inr rfl))
        refine u_cinfoVal_cCall api ro hΨM (k - stepCost) (hValSpec ?_)
        refine hCall (List.mem_of_getElem? (i := 1) rfl) (by decide) (by decide) hDisj0
          (v2Sem_inc_ok hm (fun hle h => extMono hle h)
            (liveExprIn_liveObjAtH hval) fun H5 m5 hext5 hm5 hD5 =>
            hQ valp H5 m5 dyn (msStep_of_heapExt hext5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [ite_eq_right (liveExprIn_ne_zero hval)]; exact hm5 hD5)
              fun _ => ⟨dv.value, liveExprIn_mono hext5.1 hval,
                tc_noLitProjMData_noMData (tc_bound8Expr_noLitProjMData hdvB8.2.2.2.1),
                (fun _ hid => v2LkExprHasFVar_noFVar_false (u_bound8Expr_noFVar hdvB8.2.2.2.1) hid),
                (fun _ h => by cases h),
                (fun _ => v2Sort6Bound_to_sort7Type (v2Sort6Bound_of_tcBound8 hv3 hdvB8.2.2.2.1)),
                (fun _ => v2Sort6Bound_of_tcBound8 hv3 hdvB8.2.2.2.1),
                hDeltaSem dv.value hRelNil⟩)
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro _; split
    · exact hQ 0#64 H m dyn (msStep_refl _ _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [ite_eq_left rfl]; exact hm) fun h => absurd rfl h
    · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)

/-! ## 2. Exact-RC + Semantic `lk_sf_tc_unfold_app_spine` & `lk_tc_unfold_definition` in `semAt` -/

/-- Exact-RC + full `.letE`-supporting semantic `lk_sf_tc_unfold_app_spine` in `semAt Γ1b k`
(`minFloor + 5 * stepCost ≤ k ≤ maxB`)! -/
theorem v2Sem_unfoldAppSpine_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, Env.QuotProofs.SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {k : Nat} (hk5 : minFloor + 5 * stepCost ≤ k) (hkb : k ≤ maxB)
    (hPresSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m Q E)
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : DefEqsConstInvB bud env)
    (hBudDe : SfBudAll3DefEqOk bud env)
    (_hUses : EnvUsesOnlyDeclared env)
    (_hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hv3 : ∀ i, v i ≤ 3)
    (hDefnCast : ∀ nm dv, cfg.lkenv.find? nm = some (.defnInfo dv) →
      ∃ (vc : VConstant) (val' : VExpr),
        env.constants (lkNameToVName nm) = some vc ∧
        vc.uvars = dv.toConstantVal.levelParams.length ∧
        env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩ ∧
        ∀ ws, ws.length = vc.uvars →
          bud.okDefEq ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars),
            val', vc.type⟩ ws →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv
            dv.toConstantVal.levelParams (fun i => ws.getD i 0) .empty dv.value val')
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hLC : lkExprLC eE) (hNoLit : tcNoLitProjMData eE = true)
    (hQ : ∀ r H' m' dyn', MsStep cfg.R_env R H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ lkExprNoMData rE = true ∧
        (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id eE) ∧
        (∀ u, eE = .sort u → False) ∧
        (v2Sort7Type lps v eE → v2Sort7Type lps v rE) ∧
        (v2Sort6Bound lps v eE → v2Sort6Bound lps v rE) ∧
        ∀ (Δ0 : VLCtx) (e' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
          TrExprS env cfg.lkenv lps Δ0 eE e' →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0 eE e' →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ0.toVCtx e' T →
          ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
            TrExprS env cfg.lkenv lps Δ0 rE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) cfg.lkenv lps v Δ0 rE r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx e' r' T) →
      Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_sf_tc_unfold_app_spine" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ' := semAt Γ1b (k - stepCost)
  have hCall : ∀ {nm as bs xs m0} {k0 : Post bs},
      Extern.mk nm as bs ∈ lkTcFullRecExterns →
      nm ≠ "lk_tc_unfold_definition" → nm ≠ "lk_env_is_quot_init" →
      m0.inter ro.mem = ∅ →
      sfMpzBoundLeCompiledEnv Ψ nm as bs xs m0 (fun r m' => m'.inter ro.mem = ∅ → k0 r m')
        (fun _ _ _ _ => False) →
      cCall Γ' nm as bs xs k0 m0 :=
    fun hMem hneU hneQ hD h =>
      u_lift_clean_cCall api ro hΨM hΨLe (by omega) (by omega)
        (hPresSemAt (by omega)) (hMonoSemAt (by omega)) hMem hneU hneQ hD h
  obtain ⟨R0, hR0⟩ := u_tcStRtHooks hm
  have hDisj0 := v2Sem_to_roDisj hm
  have hnd0 := v2Sem_to_noDangling hm
  have hLiveR0 := u_live_R hm
  have hMem : lk_sf_tc_unfold_app_spine ∈ lkSfTcEngineSccMod.fns := List.mem_cons_self
  refine api.hstep Γ1b k lk_sf_tc_unfold_app_spine hMem (by omega) (by omega) hkb
    (cfg.tc, e, ()) m Q _
    (lk_sf_tc_unfold_app_spine_cCall_wp Γ' (by fperm hR0) ?_)
  refine hCall (List.mem_of_getElem? (i := 34) rfl) (by decide) (by decide) hDisj0
    (v2Sem_getAppFn_ok hm he hRe fun f0 hRf0 hf0 _ => ?_)
  refine ⟨_, v2Sem_unfoldCore_semAt_ok api ro hΨM hΨLe (k := k - stepCost) (by omega) (by omega)
    (hPresSemAt (by omega)) (hMonoSemAt (by omega)) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    hmE hSt hConst hBudDe _hUses _hNoSh hLkNi hvPos hv3 hDefnCast hf0 hRf0
    fun f H2 m2 dyn2 hst2 hd2 hm2' hf2 => ?_, fun _ _ hp => hp⟩
  dsimp only
  have hD2 := v2Sem_to_roDisj hm2'
  by_cases hf0Eq : f = 0#64
  · rw [ite_eq_left hf0Eq]; rw [ite_eq_left hf0Eq] at hm2'
    exact hQ 0#64 H2 m2 dyn2 hst2 hd2 (by rw [ite_eq_left rfl]; exact hm2') fun h => absurd rfl h
  · rw [ite_eq_right hf0Eq]; rw [ite_eq_right hf0Eq] at hm2'
    obtain ⟨fE, hfE, hnmF, hfNoFv, hfNotSort, hfS7, hfS6, hfSem⟩ := hf2 hf0Eq
    have he2 := liveExprIn_msStep hst2 hRe he
    have hRe2 := rcReachMs_step hnd0 hLiveR0 hst2 hRe
    have hRe2' := rcReachMs_add1 (x := f) hRe2
    have hnd2 := v2Sem_to_noDangling hm2'
    have hLiveR2 : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H2 q := fun q hq =>
      u_live_R hm2' q (by
        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)
    refine hCall (List.mem_of_getElem? (i := 36) rfl) (by decide) (by decide) hD2
      (v2Sem_getAppNumArgs_ok hm2' he2 fun n hnEq _ _ _ hD3 => ?_)
    let cont (data sz ret : BitVec 64) (m4 : Mem 64) : Prop :=
      if ret = 0#64 then
        cCall Γ' "lk_tc_set_err" [i64, i32, i64, i64, i64] []
          (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
          cCall Γ' "lk_tc_u64_vec_free" [i64, i64] [] (cfg.rt, data, ()) (fun () =>
            cCall Γ' "lk_dec" [i64, i64] [i32] (cfg.rt, f, ()) (fun _ m7 => Q (0#64, ()) m7))) m4
      else
        cCall Γ' "lk_apply_rev_args" [i64, i64, i64, i64] [i64] (cfg.rt, f, data, sz, ())
          (fun (out, ()) m5 =>
            if out = 0#64 then
              cCall Γ' "lk_tc_set_err" [i64, i32, i64, i64, i64] []
                (cfg.tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                cCall Γ' "lk_tc_u64_vec_free" [i64, i64] [] (cfg.rt, data, ()) (fun () =>
                  cCall Γ' "lk_dec" [i64, i64] [i32] (cfg.rt, 1#64, ())
                    (fun _ m8 => Q (0#64, ()) m8))) m5
            else
              cCall Γ' "lk_tc_u64_vec_free" [i64, i64] [] (cfg.rt, data, ()) (fun () =>
                cCall Γ' "lk_dec" [i64, i64] [i32] (cfg.rt, 1#64, ())
                  (fun _ m7 => Q (out, ()) m7)) m5) m4
    have hCont : ∀ data sz capB ptrs (argEs : List LkExpr) ret m4,
        (data = 0#64 → ptrs = []) → ptrs.length ≤ 0x01000000 →
        BufTok A data capB ptrs →
        (ret ≠ 0#64 → ∃ (hszEq : sz.toNat = ptrs.length) (hEsLen : argEs.length = ptrs.length),
          eE = lkMkAppSpine (lkExprGetAppFn eE) argEs.reverse ∧
          ∀ (i : Nat) (hi : i < ptrs.length),
            LiveExprIn H2 (ptrs[i]'hi) (argEs[i]'(hEsLen.symm ▸ hi)) ∧
            RcReachMs cfg.R_env R H2 (ptrs[i]'hi)) →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn2 H2 (rcAdd1 R f)
          (bufA A data capB) (bufF data capB ptrs F) Δ kf m4 →
        cont data sz ret m4 := by
      intro data sz capB ptrs argEs ret m4 hd0 hlenB htok hret hm4
      have hD4 := v2Sem_to_roDisj hm4
      dsimp only [cont]
      by_cases hr0 : ret = 0#64
      · rw [ite_eq_left hr0]
        refine hCall (List.mem_of_getElem? (i := 2) rfl) (by decide) (by decide) hD4
          (v2Sem_setErr_ok (extInv := extInv) (fun hle h => extMono hle h) hm4 (by decide)
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m5 hext3 hm5 hD5 => ?_)
        obtain ⟨dyn3, h1, h2, h3, h4, h5, h6, h7, h8, hm5'⟩ := hm5 hD5
        refine hCall (List.mem_of_getElem? (i := 39) rfl) (by decide) (by decide) hD5
          (v2Sem_u64VecFree_ok htok hm5' (fun h => extFramed h) fun m6 hm6 hD6 => ?_)
        refine hCall (List.mem_of_getElem? (i := 3) rfl) (by decide) (by decide) hD6
          (v2Sem_dec_ok (hm6 hD6) (fun hle h => extMono hle h) (fun h => extFramed h)
            fun _ H4 m7 hst4 hm7 hD7 =>
              hQ 0#64 H4 m7 dyn3
                (msStep_trans hnd0 hLiveR0 hst2
                  (msStep_trans hnd2 hLiveR2 (msStep_of_heapExt hext3) hst4))
                ⟨h1.trans hd2.1, h2.trans hd2.2.1, h3.trans hd2.2.2.1, h4.trans hd2.2.2.2.1,
                 h5.trans hd2.2.2.2.2.1, h6.trans hd2.2.2.2.2.2.1, h7.trans hd2.2.2.2.2.2.2.1,
                 h8.trans hd2.2.2.2.2.2.2.2⟩
                (by rw [ite_eq_left rfl]; exact hm7 hD7) fun h => absurd rfl h)
      · rw [ite_eq_right hr0]
        obtain ⟨hszEq, hEsLen, hspE, hptrs⟩ := hret hr0
        refine hCall (List.mem_of_getElem? (i := 77) rfl) (by decide) (by decide) hD4
          (v2Sem_applyRevArgs_ok hm4 (fun hle h => extMono hle h) (fun h => extFramed h)
            hd0 hlenB hfE hEsLen (fun i hi => hptrs i hi) (by omega)
            fun out H3 m5 hst3 hm5 hout hD5 => ?_)
        dsimp only; have hm5' := hm5 hD5
        by_cases ho0 : out = 0#64
        · rw [ite_eq_left ho0]; rw [ite_eq_left ho0] at hm5'
          refine hCall (List.mem_of_getElem? (i := 2) rfl) (by decide) (by decide) hD5
            (v2Sem_setErr_ok (extInv := extInv) (fun hle h => extMono hle h) hm5' (by decide)
              (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H4 m6 hext4 hm6 hD6 => ?_)
          obtain ⟨dyn4, h1, h2, h3, h4, h5, h6, h7, h8, hm6'⟩ := hm6 hD6
          refine hCall (List.mem_of_getElem? (i := 39) rfl) (by decide) (by decide) hD6
            (v2Sem_u64VecFree_ok htok hm6' (fun h => extFramed h) fun m7 hm7 hD7 => ?_)
          refine hCall (List.mem_of_getElem? (i := 3) rfl) (by decide) (by decide) hD7
            (v2Sem_dec_scalar_ok (hm7 hD7) fun _ hD8 =>
              hQ 0#64 H4 m7 dyn4
                (msStep_trans hnd0 hLiveR0 hst2
                  (msStep_trans hnd2 hLiveR2 hst3 (msStep_of_heapExt hext4)))
                ⟨h1.trans hd2.1, h2.trans hd2.2.1, h3.trans hd2.2.2.1, h4.trans hd2.2.2.2.1,
                 h5.trans hd2.2.2.2.2.1, h6.trans hd2.2.2.2.2.2.1, h7.trans hd2.2.2.2.2.2.2.1,
                 h8.trans hd2.2.2.2.2.2.2.2⟩
                (by rw [ite_eq_left rfl]; exact hm7 hD8) fun h => absurd rfl h)
        · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hm5'
          refine hCall (List.mem_of_getElem? (i := 39) rfl) (by decide) (by decide) hD5
            (v2Sem_u64VecFree_ok htok hm5' (fun h => extFramed h) fun m6 hm6 hD6 => ?_)
          refine hCall (List.mem_of_getElem? (i := 3) rfl) (by decide) (by decide) hD6
            (v2Sem_dec_scalar_ok (hm6 hD6) fun _ hD7 =>
              hQ out H3 m6 dyn2 (msStep_trans hnd0 hLiveR0 hst2 hst3) hd2
                (by rw [ite_eq_right ho0]; exact hm6 hD7) fun _ => by
                  have htkAll : argEs.take sz.toNat = argEs := List.take_of_length_le (by omega)
                  have houtLive : LiveExprIn H3 out (lkMkAppSpine fE argEs.reverse) := by
                    have h := hout ho0; rwa [htkAll] at h
                  have hspProps := u_lkMkAppSpine_props argEs.reverse (lkExprGetAppFn eE)
                    (hspE ▸ hLC) (hspE ▸ hNoLit)
                  have hnmOut : lkExprNoMData (lkMkAppSpine fE argEs.reverse) = true := by
                    have haux : ∀ (xs : List LkExpr) (g : LkExpr),
                        lkExprNoMData g = true → (∀ a ∈ xs, lkExprNoMData a = true) →
                        lkExprNoMData (lkMkAppSpine g xs) = true := by
                      intro xs; induction xs with
                      | nil => intro g hg _; exact hg
                      | cons a rs ih =>
                        intro g hg ha
                        exact ih (.app g a) (by simp [lkExprNoMData, hg, ha a List.mem_cons_self])
                          fun x hx => ha x (List.mem_cons_of_mem _ hx)
                    exact haux argEs.reverse fE hnmF fun a ha =>
                      tc_noLitProjMData_noMData (hspProps.2.2 a ha).2
                  have hSpFv : ∀ (xs : List LkExpr) (g1 g2 : LkExpr) (id : LkName),
                      (v2LkExprHasFVar id g1 → False) →
                      v2LkExprHasFVar id (lkMkAppSpine g1 xs) →
                      v2LkExprHasFVar id (lkMkAppSpine g2 xs) := by
                    intro xs; induction xs with
                    | nil => intro g1 _ id hno h; exact False.elim (hno h)
                    | cons a rs ih =>
                      intro g1 g2 id hno h
                      have haux : ∀ (ys : List LkExpr) (h1 h2 : LkExpr),
                          (v2LkExprHasFVar id h1 → v2LkExprHasFVar id h2) →
                          v2LkExprHasFVar id (lkMkAppSpine h1 ys) →
                          v2LkExprHasFVar id (lkMkAppSpine h2 ys) := by
                        intro ys; induction ys with
                        | nil => intro _ _ himp h0; exact himp h0
                        | cons b ws ihw =>
                          intro h1 h2 himp h0
                          exact ihw (.app h1 b) (.app h2 b) (fun hx =>
                            hx.elim (Or.inl ∘ himp) Or.inr) h0
                      exact haux rs (.app g1 a) (.app g2 a)
                        (fun hx => hx.elim (fun h1 => False.elim (hno h1)) Or.inr) h
                  have hSpS7 : ∀ (xs : List LkExpr) (g1 g2 : LkExpr),
                      (v2Sort7Type lps v g1 → v2Sort7Type lps v g2) →
                      v2Sort7Type lps v (lkMkAppSpine g1 xs) →
                      v2Sort7Type lps v (lkMkAppSpine g2 xs) := by
                    intro xs; induction xs with
                    | nil => intro _ _ himp h; exact himp h
                    | cons a rs ih =>
                      intro g1 g2 himp h
                      exact ih (.app g1 a) (.app g2 a) (fun ⟨h1, h2⟩ => ⟨himp h1, h2⟩) h
                  have hSpS6 : ∀ (xs : List LkExpr) (g1 g2 : LkExpr),
                      (v2Sort6Bound lps v g1 → v2Sort6Bound lps v g2) →
                      v2Sort6Bound lps v (lkMkAppSpine g1 xs) →
                      v2Sort6Bound lps v (lkMkAppSpine g2 xs) := by
                    intro xs; induction xs with
                    | nil => intro _ _ himp h; exact himp h
                    | cons a rs ih =>
                      intro g1 g2 himp h
                      exact ih (.app g1 a) (.app g2 a) (fun ⟨h1, h2⟩ => ⟨himp h1, h2⟩) h
                  refine ⟨lkMkAppSpine fE argEs.reverse, houtLive, hnmOut,
                    (fun id hid => hspE ▸ hSpFv argEs.reverse fE (lkExprGetAppFn eE) id (hfNoFv id)
                      hid),
                    (fun u hu => hfNotSort u (by rw [hu]; rfl)),
                    (fun h7 => hSpS7 argEs.reverse (lkExprGetAppFn eE) fE hfS7 (hspE ▸ h7)),
                    (fun h6 => hSpS6 argEs.reverse (lkExprGetAppFn eE) fE hfS6 (hspE ▸ h6)),
                    fun Δ0 e' T hwf0 htr0 hcb0 hT0 => ?_⟩
                  obtain ⟨r', hlcR, hnlR, _, htrR, hcbR, hdefR⟩ :=
                    v2Tc4_unfoldAppSpine_isDefEqCastB hmE
                      (fun fn0' B htrF hcbF hTF =>
                        let ⟨fn1', _, hlc1, hnl1, htr1, hcb1, hdef1⟩ :=
                          hfSem Δ0 fn0' B hwf0 htrF hcbF hTF
                        ⟨fn1', hlc1, hnl1, htr1, hcb1, hdef1⟩)
                      argEs (fun a ha => hspProps.2.2 a (List.mem_reverse.mpr ha))
                      (hspE ▸ htr0) (hspE ▸ hcb0) hT0
                  exact ⟨r', hlcR, hnlR, htrR, hcbR, hdefR⟩)
    dsimp only
    by_cases hn0 : n = 0#64
    · rw [ite_eq_left hn0]
      have hApp0 : lkExprAppNumArgs eE = 0 := by rw [← hnEq, hn0]; rfl
      have hNotApp : eE = lkExprGetAppFn eE := by
        cases eE with
        | app _ _ => simp [lkExprAppNumArgs] at hApp0
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl
      exact hCont 0#64 0#64 0 [] [] e m2 (fun _ => rfl) (by decide) (fun h => absurd rfl h)
        (fun _ => ⟨rfl, rfl, by simpa [lkMkAppSpine] using hNotApp,
          fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
        (by simpa [bufA, bufF] using hm2')
    · rw [ite_eq_right hn0]
      refine hCall (List.mem_of_getElem? (i := 37) rfl) (by decide) (by decide) hD3
        (v2Sem_u64VecAlloc_fresh_ok hm2' hn0 fun raw m4 hres hD4 => ?_); dsimp only
      rcases hres with ⟨rfl, hm4⟩ | ⟨capB, old, hraw0, holdLen, hnLe, htok, hm4⟩
      · rw [ite_eq_left rfl]
        exact hCont 0#64 0#64 0 [] [] 0#64 m4 (fun _ => rfl) (by decide) (fun h => absurd rfl h)
          (fun h => absurd rfl h) (by simpa [bufA, bufF] using hm4 hD4)
      · rw [ite_eq_right hraw0]
        refine hCall (List.mem_of_getElem? (i := 75) rfl) (by decide) (by decide) hD4
          (u_fillRev_src_ok (hm4 hD4) he2 hRe2' hRe2 hraw0 holdLen hnEq hnLe
            fun hd hdE ptrs argEs m5 hptrsLen hEsLen hspE hhd hLiveBvr hRevSrc hm5 hD5 => ?_)
        have htok' : BufTok A raw capB ptrs := fun hr => by
          have ⟨h1, h2, h3, h4⟩ := htok hr; exact ⟨h1, h2, by rwa [hptrsLen, ← holdLen], h4⟩
        have hhdEq : hdE = lkExprGetAppFn eE := by
          have hnum : lkExprAppNumArgs eE = lkExprAppNumArgs hdE + argEs.length := by
            rw [hspE]; unfold lkMkAppSpine
            simpa [List.length_reverse] using u_appNumArgs_foldl_app hdE argEs.reverse
          have hhd0 : lkExprAppNumArgs hdE = 0 := by omega
          have hhdSelf : lkExprGetAppFn hdE = hdE := by
            cases hdE with
            | app _ _ => simp [lkExprAppNumArgs] at hhd0
            | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
            | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => rfl
          rw [hspE]; unfold lkMkAppSpine
          rw [u_getAppFn_foldl_app, hhdSelf]
        have hptrsR : ∀ (i : Nat) (hi : i < ptrs.length),
            LiveExprIn H2 (ptrs[i]'hi) (argEs[i]'(hEsLen.symm ▸ hi)) ∧
            RcReachMs cfg.R_env R H2 (ptrs[i]'hi) := fun i hi =>
          ⟨u_lkExprListLiveBvr_getElem hLiveBvr i hi, hRevSrc (ptrs[i]'hi) (List.getElem_mem hi)⟩
        exact hCont raw n capB ptrs argEs hd m5 (fun h => absurd h hraw0) (by omega) htok'
          (fun _ => ⟨hptrsLen.symm, hEsLen, hhdEq ▸ hspE, hptrsR⟩) (hm5 hD5)

/-- Exact-RC + full `.letE`-supporting semantic `lk_tc_unfold_definition` in `semAt Γ1b k`
(`minFloor + 6 * stepCost ≤ k ≤ maxB`), wired to live Kissat Mode-V `lk_tc_accel_dispatch`
(`hAcc`)! -/
theorem v2Sem_unfoldDef_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p as bs, Env.QuotProofs.SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    {k : Nat} (hk6 : minFloor + 6 * stepCost ≤ k) (hkb : k ≤ maxB)
    (hPresSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k'
        g a b xs m Q E)
    {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf e eE m} {Q : Post [i64]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ kf m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv)
    (hSt : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hConst : DefEqsConstInvB bud env)
    (hBudDe : SfBudAll3DefEqOk bud env)
    (_hUses : EnvUsesOnlyDeclared env)
    (_hNoSh : v2TcEnvNoKernelHookShadow cfg.lkenv env)
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hvPos : ∀ i < lps.length, 1 ≤ v i) (hv3 : ∀ i, v i ≤ 3)
    (hDefnCast : ∀ nm dv, cfg.lkenv.find? nm = some (.defnInfo dv) →
      ∃ (vc : VConstant) (val' : VExpr),
        env.constants (lkNameToVName nm) = some vc ∧
        vc.uvars = dv.toConstantVal.levelParams.length ∧
        env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩ ∧
        ∀ ws, ws.length = vc.uvars →
          bud.okDefEq ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars),
            val', vc.type⟩ ws →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv
            dv.toConstantVal.levelParams (fun i => ws.getD i 0) .empty dv.value val')
    (hAcc : cfg.hooks ≠ 0#64 → ∀ {Q0 : Post [i64]},
      (∀ m' dyn',
        dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.er = dyn.er →
        dyn'.lpP = dyn.lpP → dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD →
        dyn'.fl = dyn.fl → dyn'.pad = dyn.pad →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn' H R A F Δ kf m' →
        Q0 (0#64, ()) m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) (k - stepCost)
        "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.tc, e, ()) m Q0 (fun _ _ _ _ => False))
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfg.R_env R H e)
    (hLC : lkExprLC eE) (hNoLit : tcNoLitProjMData eE = true)
    (hQ : ∀ r H' m' dyn', MsStep cfg.R_env R H H' →
      dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
      dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
      dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn'
        H' (if r = 0#64 then R else rcAdd1 R r) A F Δ kf m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ lkExprNoMData rE = true ∧
        (∀ id, v2LkExprHasFVar id rE → v2LkExprHasFVar id eE) ∧
        (∀ u, eE = .sort u → False) ∧
        (v2Sort7Type lps v eE → v2Sort7Type lps v rE) ∧
        (v2Sort6Bound lps v eE → v2Sort6Bound lps v rE) ∧
        ∀ (Δ0 : VLCtx) (e' T : VExpr),
          CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ0.toVCtx →
          TrExprS env cfg.lkenv lps Δ0 eE e' →
          TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) cfg.lkenv lps v Δ0 eE e' →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
            Δ0.toVCtx e' T →
          ∃ r', lkExprLC rE ∧ tcNoLitProjMData rE = true ∧
            TrExprS env cfg.lkenv lps Δ0 rE r' ∧
            TrExprCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ =>
              False) cfg.lkenv lps v Δ0 rE r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
              Δ0.toVCtx e' r' T) →
      Q (r, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_unfold_definition" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ' := semAt Γ1b (k - stepCost)
  have hFnMem : { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" } ∈
      lkSfTcEngineSccMod.fns := by
    have hInOwn : TypeChecker.State.lk_tc_unfold_definition ∈ lkTcEngineOwn_fns := by
      simp only [lkTcEngineOwn_fns, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      dsimp only [TypeChecker.State.lkTcState_fns, TypeChecker.State.lkTcStateSrc_fns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨TypeChecker.State.lk_tc_unfold_definition, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
  have hAfter : ∀ {dyn1 m1},
      dyn1.head = dyn.head ∧ dyn1.numIdx = dyn.numIdx ∧ dyn1.er = dyn.er ∧
      dyn1.lpP = dyn.lpP ∧ dyn1.recD = dyn.recD ∧ dyn1.maxRecD = dyn.maxRecD ∧
      dyn1.fl = dyn.fl ∧ dyn1.pad = dyn.pad →
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn1 H R A F Δ kf m1 →
      cCall Γ' "lk_obj_tag" [i64] [i32] (e, ()) (fun (t, ()) m2 =>
        if t = 5#32 then
          cCall Γ' "lk_sf_tc_unfold_app_spine" [i64, i64] [i64] (cfg.tc, e, ()) Q m2
        else
          cCall Γ' "lk_tc_unfold_definition_core" [i64, i64] [i64] (cfg.tc, e, ()) Q m2) m1 := by
    intro dyn1 m1 hd1 hm1
    have hD1 := v2Sem_to_roDisj hm1
    refine u_lift_clean_cCall api ro hΨM hΨLe (k := k - stepCost) (by omega) (by omega)
      (hPresSemAt (by omega)) (hMonoSemAt (by omega)) (List.mem_of_getElem? (i := 0) rfl)
      (by decide) (by decide) hD1
      (v2Sem_tag_expr_ok (extInv := extInv) (fun hle h => extMono hle h) (fun h => extFramed h)
        hm1 he fun t _ _ _ _ _ _ _ _ _ _ _ _ _ hD2 => ?_)
    dsimp only
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]
      exact ⟨_, v2Sem_unfoldAppSpine_semAt_ok api ro hΨM hΨLe (k := k - stepCost)
        (by omega) (by omega) hPresSemAt hMonoSemAt hm1
        (fun hle h => extMono hle h) (fun h => extFramed h)
        hmE hSt hConst hBudDe _hUses _hNoSh hLkNi hvPos hv3 hDefnCast he hRe hLC hNoLit
        fun r H2 m2 dyn2 hst2 hd2 hm2 hr2 =>
          hQ r H2 m2 dyn2 hst2
            ⟨hd2.1.trans hd1.1, hd2.2.1.trans hd1.2.1, hd2.2.2.1.trans hd1.2.2.1,
             hd2.2.2.2.1.trans hd1.2.2.2.1, hd2.2.2.2.2.1.trans hd1.2.2.2.2.1,
             hd2.2.2.2.2.2.1.trans hd1.2.2.2.2.2.1, hd2.2.2.2.2.2.2.1.trans hd1.2.2.2.2.2.2.1,
             hd2.2.2.2.2.2.2.2.trans hd1.2.2.2.2.2.2.2⟩ hm2 hr2,
        fun _ _ hp => hp⟩
    · rw [ite_eq_right ht5]
      exact ⟨_, v2Sem_unfoldCore_semAt_ok api ro hΨM hΨLe (k := k - stepCost) (by omega) (by omega)
        (hPresSemAt (by omega)) (hMonoSemAt (by omega)) hm1
        (fun hle h => extMono hle h) (fun h => extFramed h)
        hmE hSt hConst hBudDe _hUses _hNoSh hLkNi hvPos hv3 hDefnCast he hRe
        fun r H2 m2 dyn2 hst2 hd2 hm2 hr2 =>
          hQ r H2 m2 dyn2 hst2
            ⟨hd2.1.trans hd1.1, hd2.2.1.trans hd1.2.1, hd2.2.2.1.trans hd1.2.2.1,
             hd2.2.2.2.1.trans hd1.2.2.2.1, hd2.2.2.2.2.1.trans hd1.2.2.2.2.1,
             hd2.2.2.2.2.2.1.trans hd1.2.2.2.2.2.1, hd2.2.2.2.2.2.2.1.trans hd1.2.2.2.2.2.2.1,
             hd2.2.2.2.2.2.2.2.trans hd1.2.2.2.2.2.2.2⟩ hm2
            fun hr0 =>
              let ⟨rE, hrL, hnmR, hNoFv, hNotS, hS7, hS6, hsemR⟩ := hr2 hr0
              ⟨rE, hrL, hnmR, fun id hid => False.elim (hNoFv id hid), hNotS, hS7, hS6,
                fun Δ0 e' T hwf0 htr0 hcb0 hT0 =>
                  let ⟨r', _, hlcR, hnlR, htrR, hcbR, hdefR⟩ := hsemR Δ0 e' T hwf0 htr0 hcb0 hT0
                  ⟨r', hlcR, hnlR, htrR, hcbR, hdefR⟩⟩,
        fun _ _ hp => hp⟩
  obtain ⟨R0, hR0⟩ := u_tcStRtHooks hm
  refine api.hstep Γ1b k
    { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" }
    hFnMem (by omega) (by omega) hkb (cfg.tc, e, ()) m Q _
    (lk_sf_tc_unfold_definition_cCall_wp Γ' hR0 ?_)
  by_cases hhk : cfg.hooks = 0#64
  · rw [ite_eq_left hhk]
    exact hAfter ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
  · rw [ite_eq_right hhk]
    refine ⟨_, hAcc hhk fun m1 dyn1 h1 h2 h3 h4 h5 h6 h7 h8 hm1 => ?_, fun _ _ hp => hp⟩
    obtain ⟨Re, hme⟩ := v2Sem_inv_err hm1
    refine ⟨dyn1.err, Re, hme, ?_⟩
    by_cases herr : dyn1.err ≠ 0#32
    · rw [ite_eq_left herr, ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
      exact hQ 0#64 H m1 dyn1 (msStep_refl _ _ _) ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        (by rw [ite_eq_left rfl]; exact hm1) fun h => absurd rfl h
    · rw [ite_eq_right herr, ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
      exact hAfter ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hm1

end

#assert_std3 v2Sem_unfoldCore_semAt_ok
#assert_std3 v2Sem_unfoldAppSpine_semAt_ok
#assert_std3 v2Sem_unfoldDef_semAt_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Unfold
