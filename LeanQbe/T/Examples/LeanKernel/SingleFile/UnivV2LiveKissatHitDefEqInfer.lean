/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live Kissat HIT DefEq Infer & Proof-Irrel Stepping (`SingleFile/UnivV2LiveKissatHitDefEqInfer`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Steps every compiled `lkTcFullRecEnv` sub-call reached along `leanTcDefEqCoreAfterBool`:
1. `khd_proofIrrelUndef_ok`: `lean__tc_is_def_eq_proof_irrel` (`lk_tc_infer` on `t` →
   `lk_tc_is_prop`
   on `tTy` → `(true, 2#32, 0#32)` or clean error),
2. `khd_whnfCoreEasy_ok`, `khd_whnfCoreAppDefn_ok`, `khd_whnfCoreAppFail1_ok`:
   `lk_tc_whnf_core` on easy tags (`4`, `9`), on `defnInfo`-headed app `t`, and on `.app` with
   `fl ≤ 1` (`LK_ERR_FUEL`),
3. `khd_offsetUndef_ok`, `khd_reduceNatNone_ok`, `khd_tryUnfoldProjNone_ok`,
   `khd_unfoldAppSpine_isApp_ok`: `lean__tc_is_def_eq_offset`, `lk_tc_reduce_nat`,
   `lean__tc_try_unfold_proj_app`, and `lk_sf_tc_unfold_app_spine` (for the MISS branch).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.Recursor TypeChecker.DefEq
  TypeChecker.State
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem)
open TypeChecker.EngineWpCore
  (lkTcWhnfCoreSpec leanTcWhnfCoreSpec lkTcInferSpec leanTcInferSpec leanTcInferTypeCoreSpec
   leanTcInferConstantSpec leanTcInferConstAfterCi leanTcInferCoreCache lkTcIsPropSpec
   leanTcIsPropSpec leanTcEnsureSortSpec leanTcEnsureSortCoreSpec lkTcReduceRecursorSpec
   leanTcReduceRecursorSpec leanTcQuotReduceRecSpec leanTcIsDefEqOffsetSpec leanTcOffsetBody
   cWrapExpE cWrapExpOE cWrapExpB mTcErrCode mAdoptTcRes mAdoptExpr mAdoptTcOptRes mRd32
   scopedRecDepthEnter collectAppArgsSpec)
open TypeChecker.EngineWpCore2
  (lkTcCoreRecFns leanTcIsDefEqProofIrrelSpec leanTcTryUnfoldProjAppSpec)
open TypeChecker.EngineWpWhnf
  (leanTcWhnfCoreCachedSpec leanTcWhnfCoreAfterEasy leanTcWhnfCoreDisp leanTcWhnfCoreApp
   leanTcWhnfAppAfterVec leanTcWhnfSameCont whnfCollectAppRevArgs lkTcReduceNatSpec
   leanTcReduceNatSpec lkTcWhnfRemFns)
open TypeChecker.EngineWpInfer (leanTcInferAppSpec leanTcInferAppLoop lkTcInferRemFns)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_inferRem_intro
   lkTcFullRecMod_mem_core lkTcFullRecMod_mem_inferRem)
open TypeChecker.EngineWpState (SpecMono)
open Kernel FullWpCanon FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivTcCicEnvWpInv (SfTcDyn SfMapState)
open UnivTcCicEnvWpCacheBase (sfGetMap)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec liveCtor_ctorGetSpec lkExprTag)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep msStep_refl msStep_of_heapExt msStep_weaken_add1 RcReachMs
   lkExprGetAppFn liveExprIn_msStep liveExprIn_ne_zero)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart3a (msReach_getAppNumArgs_ok)
open UnivMpzBoundLePart4 (sfMpzBoundLe_envOps_compiled_rawExt)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2Tc4Part2PolyRel (v2ExprInstRel v2LevelInstRel)
open UnivV2LiveKissatHitDefEqBase
open UnivV2LiveKissatHitDefEqOps
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatHitDefEqInfer leaked arch imports: {arch.toList}"

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_ds" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Helpers -/

private theorem khds_v2LevelInstRel_nil {u ru : LkLevel} (h : v2LevelInstRel [] [] u ru) :
    ru = u := by
  cases u <;> simpa [v2LevelInstRel] using h

private theorem khds_v2LevelListInstRel_nil :
    ∀ {us rus : List LkLevel}, UnivV2Tc4Part2PolyRel.v2LevelListInstRel [] [] us rus → rus = us
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => False.elim h
  | _ :: _, _ :: _, ⟨ha, hb⟩ => by
    rw [khds_v2LevelInstRel_nil ha, khds_v2LevelListInstRel_nil hb]

private theorem khds_v2ExprInstRel_nil_pi {n : Nat} {tyNm : LkName} :
    ∀ {e rE : LkExpr}, khdHasPiSpineToConst n tyNm e → v2ExprInstRel [] [] e rE →
      khdHasPiSpineToConst n tyNm rE := by
  induction n with
  | zero =>
    intro e rE hpi hrel; dsimp only [khdHasPiSpineToConst] at hpi ⊢; subst hpi
    rcases hrel with ⟨rus, hrus, rfl⟩; rw [khds_v2LevelListInstRel_nil hrus]
  | succ n ih =>
    intro e rE hpi hrel; cases e with
    | forallE _ _ _ _ => rcases hrel with ⟨_, _, _, hb, rfl⟩; exact ih hpi hb
    | _ => cases hpi

private theorem khds_v2ExprInstRel_nil_sort {u : LkLevel} {rE : LkExpr}
    (hrel : v2ExprInstRel [] [] (.sort u) rE) : rE = .sort u := by
  rcases hrel with ⟨ru, hru, rfl⟩; rw [khds_v2LevelInstRel_nil hru]

public section

theorem khds_scopedEnter {Γext Ψ cfgMs rawBase extInv P_inf H0 R0 A F d kf m0 onFail onOk}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : khdInvInf cfgMs rawBase extInv P_inf H0 R0 A F d kf m0)
    (hFail : ∀ m1, SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d kf m1 → onFail m1)
    (hOk : ∀ kf' m1, kf' + 1 ≤ kf →
      khdInvInf cfgMs rawBase extInv P_inf H0 R0 A F d kf' m1 → onOk m1) :
    scopedRecDepthEnter Γext cfgMs.tc onFail onOk m0 := by
  have hI0' := hI0
  rcases hI0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hP, hmF, hAF, hFr, hPlug, hmEnv, hRaw, hSub, hDisjRE, hDisjRC, hDisjEC,
    hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hm⟩
  refine ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
  dsimp only
  by_cases he0 : dyn.err ≠ 0#32
  · rw [ite_eq_left he0]; exact hFail m0 (khdInvInf_to_inv hI0')
  · rw [ite_eq_right he0]
    refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, ?_⟩
    by_cases hrd : dyn.recD.ult dyn.maxRecD = false
    · rw [ite_eq_left hrd]
      exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
        (by mext) (by decide) (by decide)
        (khd_setErr_ok hI0' (by decide) fun m1 h1 => hFail m1 (khdInvInf_to_inv h1)),
        fun _ _ hp => hp⟩
    · rw [ite_eq_right hrd]
      by_cases hfl0 : dyn.fl = 0#64
      · rw [ite_eq_left hfl0]
        exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) (by decide) (by decide)
          (khd_setErr_ok hI0' (by decide) fun m1 h1 => hFail m1 (khdInvInf_to_inv h1)),
          fun _ _ hp => hp⟩
      · rw [ite_eq_right hfl0]; intro m1 hm1
        have hflPos : 0 < dyn.fl.toNat := Nat.pos_of_ne_zero fun h => hfl0 (BitVec.eq_of_toNat_eq h)
        have hflSub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ dyn.fl.toNat; omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl]
        let dyn1 : SfTcDyn := { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }
        refine hOk (kf - 1) m1 (by omega)
          ⟨mF, mExt, mEnv, H_real, dyn1, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
           hC, hP, hmF, hAF, hFr, hPlug, hmEnv, hRaw, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA,
           hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, by dsimp [dyn1]; omega, herr0,
           hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
           by dsimp only [dyn1]; unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩

theorem khds_tcErrCode_inv {Γext Ψ cfgMs rawBase extInv H0 R0 A F d kf code m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d kf m0) (hcode : code ≠ 0#32)
    (hK : ∀ ec m1, SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d kf m1 → Q0 ec m1) :
    mTcErrCode Γext cfgMs.tc code Q0 m0 := by
  refine khd_rdErr hI0 fun err0 => ?_
  by_cases he0 : err0 ≠ 0#32
  · rw [ite_eq_left he0]; exact hK err0 m0 hI0
  · rw [ite_eq_right he0]
    exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr _ _ _ _
        (msReach_setErr0_sameH hI0 hcode fun m1 hI1 => khd_rdErr hI1 fun _ => hK _ m1 hI1)),
      fun _ _ hp => hp⟩

theorem khds_ensureErr_inv {Γext Ψ cfgMs rawBase extInv H0 R0 A F d kf err m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d kf m0)
    (hK : ∀ m1, SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d kf m1 → Q0 m1) :
    TypeChecker.EngineWpCore.mTcEnsureErr Γext cfgMs.tc err Q0 m0 := by
  refine khd_rdErr hI0 fun cur => ?_
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc]
    exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr _ _ _ _
        (msReach_setErr0_sameH hI0 hc.2 hK)), fun _ _ hp => hp⟩
  · rw [ite_eq_right hc]; exact hK m0 hI0

theorem khds_recExit_inv {cfgMs rawBase extInv H R A F d kf m Q0}
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m)
    (hK : ∀ m1, SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m1 → Q0 m1) :
    TypeChecker.EngineWpCore.scopedRecDepthExit cfgMs.tc Q0 m := by
  rcases hI0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hmF, hAF, hFrF, hPlug, hmEnv, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hm⟩
  refine ⟨dyn.recD, _, by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, fun m1 hm1 => ?_⟩
  exact hK m1 ⟨mF, mExt, mEnv, H_real, { dyn with recD := dyn.recD - 1#64 }, cs, R_pin, R_ext,
    A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, hmF, hAF, hFrF, hPlug, hmEnv, hRawFr, hSub,
    hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    by unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩

theorem khds_setErr_inv {Γext Ψ cfgMs rawBase extInv H0 R0 A F d kf code e1 e2 nm m0 Q0}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d kf m0)
    (hcode : code ≠ 0#32)
    (he1 : LkLiveObjAtH H0 e1) (he2 : LkLiveObjAtH H0 e2) (hnm : LkLiveObjAtH H0 nm)
    (hK : ∀ ec H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d kf m1 → Q0 ec m1) :
    TypeChecker.EngineWpCore.mTcFail Γext cfgMs.tc code e1 e2 nm Q0 m0 :=
  ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr _ _ _ _
      (msReach_setErr_spec (extInv := extInv) hI0 (fun hle h => extMono hle h) hcode he1 he2 hnm
        fun H1 m1 hext hI1 => khd_rdErr hI1 fun _ =>
          hK _ H1 m1 (msStep_mask (msStep_of_heapExt hext)) hI1)),
    fun _ _ hp => hp⟩

theorem khds_decObj_inv {Γext Ψ cfgMs rawBase extInv H0 R0 A F d kf x m0 Q0}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 (rcAdd1 R0 x) A F d kf m0)
    (hK : ∀ H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d kf m1 → Q0 m1) :
    TypeChecker.EngineWpCore.cDec Γext cfgMs.rt x Q0 m0 :=
  ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt _ _ _ _
      (msReach_lk_dec_spec (extInv := extInv) hI0 (fun hle h => extMono hle h)
        (fun h => extFramed h) fun _ H1 m1 hMs1 hI1 => hK H1 m1 (msStep_mask hMs1) hI1)),
    fun _ _ hp => hp⟩

theorem khds_dec1_inv {Γext Ψ} {cfgMs : SfTcMemSafeCfg} {m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hK : Q0 m0) :
    TypeChecker.EngineWpCore.cDec Γext cfgMs.rt 1#64 Q0 m0 :=
  ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt _ _ _ _
      (Or.inl (Or.inr (by
        change if (1#64 : BitVec 64) = 0#64 ∨ isTaggedScalar 1#64 = true then Q0 m0 else _
        rw [ite_eq_left (Or.inr (by decide))]; exact hK)))),
    fun _ _ hp => hp⟩

theorem khds_tcStRt {cfgMs rawBase extInv H R A F d kf m}
    (hI : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m) :
    ∃ R1 R2, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧ (cell64 cfgMs.st cfgMs.rt ⋆ R2) m := by
  rcases hI with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  unfold msTcFixedMem lkTypeCheckerMem at hm; exact ⟨_, _, by fperm hm, by fperm hm⟩

theorem khds_tcStPool {cfgMs rawBase extInv H R A F d kf m}
    (hI : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m) :
    ∃ R1 R2, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧ (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R2) m := by
  rcases hI with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  unfold msTcFixedMem lkTypeCheckerMem at hm; exact ⟨_, _, by fperm hm, by fperm hm⟩

theorem khds_tcStEnv {cfgMs rawBase extInv H R A F d kf m}
    (hI : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m) :
    ∃ R1 R2 R3 R4, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧
      (cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R2) m ∧
      (cell64 cfgMs.st cfgMs.rt ⋆ R3) m ∧ (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R4) m := by
  rcases hI with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  unfold msTcFixedMem lkTypeCheckerMem at hm
  exact ⟨_, _, _, _, by fperm hm, by fperm hm, by fperm hm, by fperm hm⟩


end

/-! ## 1. `lean__tc_infer_type_core` on `.const`, `lean__tc_infer_app`, `lk_tc_is_prop`,
`proof_irrel` -/

public section

/-- Steps `lean__tc_infer_type_core(rt, tc, e, true)` on `e = .const nm []` when `mInferOnly`
satisfies `P1` (missing `e`) and transitions to `P2` on insert, returning exact
`v2ExprInstRel [] [] cinfo.toConstantVal.type rE`! -/
theorem khd_inferConst_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfgMs rawBase extInv P1 P2 H R A F d kf e nm m} {Q : Post [.bool, i64, i32]}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 3 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hP1m : khdPinfMono P1)
    (hm : khdInvInf cfgMs rawBase extInv P1 H R A F d kf m)
    (he : LiveExprIn H e (.const nm [])) (hRe : RcReachMs cfgMs.R_env R H e)
    (hMissInf : ∀ H_r cs, LkHeapWf H_r → khdCsEmptyWhnfDefEq cs → P1 H_r (sfGetMap cs .inferOnly) →
      ∀ ent ∈ (sfGetMap cs .inferOnly).es, ent.state ≠ 0#32 →
        ∀ kE, LiveExprIn H_r ent.key kE → kE.eqv (.const nm []) = false)
    (hCapLen : ∀ H_r ms, P1 H_r ms →
      (ms.cap = 0#64 ∧ ms.es = []) ∨
      (ms.cap = 16#64 ∧ ms.len.toNat ≤ 2 ∧
        ∀ ent ∈ ms.es, ent.state ≠ 0#32 →
          ∃ ke, LiveExprIn H_r ent.key ke ∧ ke.eqv (.const nm []) = false))
    (hStepP : ∀ H_r H_r' ms ms' vVal, LkHeapWf H_r →
      (∀ ent ∈ ms.es, ent.state ≠ 0#32 →
        ∃ ke, LiveExprIn H_r ent.key ke ∧ LiveExprIn H_r' ent.key ke) →
      LiveExprIn H_r' e (.const nm []) → P1 H_r ms → ms'.cap = 16#64 →
      ms'.len.toNat = (if ms.cap = 0#64 then 1 else ms.len.toNat + 1) →
      (∀ ent ∈ ms'.es, ent.state ≠ 0#32 →
        (ent.key = e ∧ ent.val = vVal) ∨ (ms.cap ≠ 0#64 ∧ ent ∈ ms.es ∧ ent.state ≠ 0#32)) →
      P2 H_r' ms')
    (hLp0 : ∀ cinfo, cfgMs.lkenv.find? nm = some cinfo → cinfo.toConstantVal.levelParams = [])
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → ∃ kf', kf' + 1 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv P2 H' (rcAdd1 R r) A F d kf' m' ∧
        ∃ cinfo rE, cfgMs.lkenv.find? nm = some cinfo ∧ LiveExprIn H' r rE ∧
          v2ExprInstRel [] [] cinfo.toConstantVal.type rE) →
      Q (ok, r, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 2 "lean__tc_infer_type_core" [i64, i64, i64, .bool]
      [.bool, i64, i32] (cfgMs.rt, cfgMs.tc, e, true, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := kB) hkB hkb ex hex h1 h2
        xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnConst : lean__tc_infer_constant ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hmInv0 := khdInvInf_to_inv hm
  refine lkTcFullRecEnv_core_intro hFnCore ?_
  change leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext 1)
    (cfgMs.rt, cfgMs.tc, e, true, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcInferTypeCoreSpec]
  have hHlb := hLiftExt (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.hasLooseBvars_has (e, ()) m (fun _ m' => m' = m) _
      (let ⟨hdr, R0, hda⟩ :=
        UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv hmInv0) he
       ⟨hdr, (LkExpr.const nm []).data, R0, hda, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext) hHlb, ?_⟩
  rintro ⟨hlb, ⟨⟩⟩ m1 hm1; subst m1
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact khds_setErr_inv (extInv := extInv) extMono
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      hmInv0 (by decide) (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
      fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
  · rw [ite_eq_right hlb0]
    refine khds_scopedEnter (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => khds_tcErrCode_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hI1 (by decide) fun ec m2 hI2 =>
          hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => hI2) (fun h => by cases h))
      fun kf' m1 hkf' hI1 => ?_
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (khdInvInf_to_inv hI1) rfl))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1b hm1b; subst m1b
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (khdInvInf_to_inv hI1)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    dsimp only; rw [ite_eq_left rfl]; dsimp only [leanTcInferCoreCache]
    have hFind := hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_extra (by mem_extra_idx_ds 32) _ _ _ _
        (khd_mapFind_miss_spec (slot := .inferOnly)
          (Q := fun (hit, ()) m2 => (hit = 0#64 ∨ hit = 2#64) ∧
            khdInvInf cfgMs rawBase extInv P1 H R A F d kf' m2)
          he hI1 hMissInf fun _ _ h02 hI2 => ⟨h02, hI2⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) hFind, ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m2 ⟨h02, hI2⟩
    by_cases h2 : hit = 2#64
    · rw [ite_eq_left h2]
      exact khd_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
        fun ec m3 hI3 => khds_recExit_inv (khdInvInf_to_inv hI3) fun m4 hI4 =>
          hQ false 0#64 ec H m4 (msStep_refl _ _ _) (fun _ => msReach_fuel_le (by omega) hI4)
            (fun h => by cases h)
    · have hh0 : hit = 0#64 := h02.resolve_right h2; subst hh0
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
        (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
          (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m2)
            (msReach_to_liveHeapInv (khdInvInf_to_inv hI2)) he ⟨rfl, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m2b ⟨rfl, hm2b⟩; subst m2b
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]
      let Qconst : Post [.bool, i64, i32] := fun (ok, r, ec, ()) m3 =>
        ∃ H3, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
          (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf' m3) ∧
          (ok = true → khdInvInf cfgMs rawBase extInv P1 H3 (rcAdd1 R r) A F d kf' m3 ∧
            ∃ cinfo rE, cfgMs.lkenv.find? nm = some cinfo ∧ LiveExprIn H3 r rE ∧
              v2ExprInstRel [] [] cinfo.toConstantVal.type rE)
      refine ⟨Qconst, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnConst),
        (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
          lkTcFullRecEnv_core_intro hFnConst ?_⟩⟩, ?_⟩
      · change leanTcInferConstantSpec (lkTcFullStepPrev Γext 0)
          (cfgMs.rt, cfgMs.tc, e, true, ()) m2 Qconst (fun _ _ _ _ => False)
        dsimp only [leanTcInferConstantSpec]
        obtain ⟨Rp1', Rp2', hmp1', hmp2'⟩ := khds_tcStPool (khdInvInf_to_inv hI2)
        refine ⟨cfgMs.st, Rp1', hmp1', cfgMs.pool, Rp2', hmp2', ?_⟩
        rcases he with ⟨nmp, lsp, hcE, hnm, hls, _⟩
        have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
            (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmp ∧ m' = m2)
              (msReach_to_liveHeapInv (khdInvInf_to_inv hI2)) hcE (i := 0) (by simp) (by decide)
              ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
        rintro ⟨nm0, ⟨⟩⟩ m2c ⟨rfl, hm2c⟩; subst m2c
        have hGet1 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
            (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = lsp ∧ m' = m2)
              (msReach_to_liveHeapInv (khdInvInf_to_inv hI2)) hcE (i := 1) (by simp) (by decide)
              ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet1, ?_⟩
        rintro ⟨ls0, ⟨⟩⟩ m2d ⟨rfl, hm2d⟩; subst m2d
        obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4⟩ := khds_tcStEnv (khdInvInf_to_inv hI2)
        refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩
        dsimp only; rw [ite_eq_left cfgMs.envPNe]
        refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
        have hFindC := hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64])
          (by mext) (by decide) (by decide)
          (khd_envFind_ok (Q := fun (ci, ()) m' => m' = m2 ∧
            (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H ci cinfo ∧ RcReachMs cfgMs.R_env R H ci ∧
              cinfo.name = nm ∧ cfgMs.lkenv.find? nm = some cinfo))
            (khdInvInf_to_inv hI2) ⟨Re2, hme2⟩ hnm fun _ hci => ⟨rfl, hci⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64])
          (by mext) hFindC, ?_⟩
        rintro ⟨ci, ⟨⟩⟩ m2e ⟨hm2e, hci⟩; subst m2e
        dsimp only [leanTcInferConstAfterCi]
        have hNmLive : LkLiveObjAtH H nm0 := by
          cases nm with
          | anonymous => rcases hnm with rfl; exact Or.inr (Or.inl (by decide))
          | str _ _ =>
            rcases hnm with ⟨_, _, hc, _, _⟩
            exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
              (fun ⟨_, hp, _⟩ => nomatch hp)
          | num _ _ =>
            rcases hnm with ⟨_, _, hc, _, _⟩
            exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
              (fun ⟨_, hp, _⟩ => nomatch hp)
        by_cases hci0 : ci = 0#64
        · rw [ite_eq_left hci0]
          exact khds_setErr_inv (extInv := extInv) extMono
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            (khdInvInf_to_inv hI2) (by decide)
            (hcE.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
              (fun ⟨_, hp, _⟩ => nomatch hp))
            (Or.inl rfl) hNmLive
            fun _ H3 m3 hMs3 hI3 => ⟨H3, hMs3, (fun _ => hI3), fun h => by cases h⟩
        · rw [ite_eq_right hci0]
          obtain ⟨cinfo, hciL, hRci, _, hfind⟩ := hci hci0
          have hlpNil := hLp0 cinfo hfind
          have hGetLps := hLiftExt (ex := Extern.mk "lk_cinfo_lparams" [i64] [i64])
            (by mext) (by decide) (by decide)
            (hEnvOps.cinfoLparams_ok ⟨H, khdInvInf_to_inv hI2, rfl⟩
              (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL) (rcReachMs_mask_iff.mpr hRci)
              (Q := fun (ps, ()) m' => m' = m2 ∧ LiveLpsIn H ps [])
              fun ps hps _ => ⟨rfl, liveLpsIn_mask_iff.mp (hlpNil ▸ hps)⟩)
          refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_lparams" [i64] [i64]) (by mext) hGetLps, ?_⟩
          rintro ⟨ps, ⟨⟩⟩ m2f ⟨hm2f, hps⟩; subst m2f
          have hLenP := hLiftExt (ex := Extern.mk "lk_list_length" [i64] [i64])
            (by mext) (by decide) (by decide)
            (hEnvOps.listLength_lps_ok ⟨H, khdInvInf_to_inv hI2, rfl⟩
              (liveLpsIn_mask_iff.mpr hps) (Q := fun _ m' => m' = m2) fun _ => rfl)
          refine ⟨_, hLiftP (ex := Extern.mk "lk_list_length" [i64] [i64]) (by mext) hLenP, ?_⟩
          rintro ⟨np, ⟨⟩⟩ m2g hm2g; subst m2g
          have hLenL := hLiftExt (ex := Extern.mk "lk_list_length" [i64] [i64])
            (by mext) (by decide) (by decide)
            (hEnvOps.listLength_lvls_ok ⟨H, khdInvInf_to_inv hI2, rfl⟩
              (liveLvlsIn_mask_iff.mpr hls) (Q := fun _ m' => m' = m2) fun _ => rfl)
          refine ⟨_, hLiftP (ex := Extern.mk "lk_list_length" [i64] [i64]) (by mext) hLenL, ?_⟩
          rintro ⟨nl, ⟨⟩⟩ m2h hm2h; subst m2h
          by_cases hlenNe : np ≠ nl
          · rw [ite_eq_left hlenNe]
            exact khds_setErr_inv (extInv := extInv) extMono
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              (khdInvInf_to_inv hI2) (by decide)
              (hcE.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                (fun ⟨_, hp, _⟩ => nomatch hp))
              (Or.inl rfl) hNmLive
              fun _ H3 m3 hMs3 hI3 => ⟨H3, hMs3, (fun _ => hI3), fun h => by cases h⟩
          · rw [ite_eq_right hlenNe, ite_eq_right (by decide)]
            have hGetTy := hLiftExt (ex := Extern.mk "lk_cinfo_type" [i64] [i64])
              (by mext) (by decide) (by decide)
              (hEnvOps.cinfoType_ok ⟨H, khdInvInf_to_inv hI2, rfl⟩
                (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL) (rcReachMs_mask_iff.mpr hRci)
                (Q := fun (ty, ()) m' => m' = m2 ∧ LiveExprIn H ty cinfo.toConstantVal.type)
                fun ty hty _ => ⟨rfl, liveExprIn_mask_iff.mp hty⟩)
            refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_type" [i64] [i64]) (by mext) hGetTy, ?_⟩
            rintro ⟨cty, ⟨⟩⟩ m2i ⟨hm2i, hcty⟩; subst m2i
            have hInst := khd_instLParams_empty_ok (extInv := extInv) (Ψ1b := Ψ1b) api ro (kB := kB)
              extMono extFramed hP1m hI2 hcty hps hls
              (Q := fun (res, ()) m3 => ∃ H3,
                MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
                khdInvInf cfgMs rawBase extInv P1 H3 (if res = 0#64 then R else rcAdd1 R res)
                  A F d kf' m3 ∧
                (res ≠ 0#64 → ∃ rE, LiveExprIn H3 res rE ∧
                  v2ExprInstRel [] [] cinfo.toConstantVal.type rE))
              fun _ H3 m3 hMs3 hI3 hr => ⟨H3, hMs3, hI3, hr⟩
            refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_instantiate_lparams"
              [i64, i64, i64, i64, i64] [i64]) (by mext) hInst, ?_⟩
            rintro ⟨res, ⟨⟩⟩ m3 ⟨H3, hMs3, hI3, hres⟩
            dsimp only [mAdoptExpr]
            by_cases hr0 : res = 0#64
            · subst hr0; rw [ite_eq_left rfl] at hI3 ⊢
              exact khd_failOom_ok
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI3
                fun _ m4 hI4 => ⟨H3, hMs3, (fun _ => khdInvInf_to_inv hI4), fun h => by cases h⟩
            · rw [ite_eq_right hr0] at hI3 ⊢
              obtain ⟨rE, hrL, hrel⟩ := hres hr0
              exact ⟨H3, hMs3, (fun h => by cases h), fun _ => ⟨hI3, cinfo, rE, hfind, hrL, hrel⟩⟩
      · rintro ⟨ok, r, ec, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
        cases ok
        · simp only [↓reduceIte]
          exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            (khds_recExit_inv (hF3 rfl) fun m4 hI4 =>
              hQ false 0#64 ec H3 m4 hMs3 (fun _ => msReach_fuel_le (by omega) hI4)
                (fun h => by cases h))
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hI3, cinfo, rE, hfind, hrL3, hrel⟩ := hT3 rfl
          refine khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) ?_
          have he3 : LiveExprIn H3 e (.const nm []) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRe)
              (liveExprIn_mask_iff.mpr he))
          have hIns := hLiftExt (ex := Extern.mk "lk_expr_map_insert"
              [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_extra (by mem_extra_idx_ds 33) _ _ _ _
              (khd_inferOnly_insert_noOvr_spec (extInv := extInv) (P1 := P1) (P2 := P2)
                extMono hI3 he3 hrL3
                hCapLen (fun Hr Hr' ms ms' hwfR h1 h2 h3 h4 h5 h6 =>
                  hStepP Hr Hr' ms ms' r hwfR h1 h2 h3 h4 h5 h6)
                (Q := fun (ins, ()) m4 => ∃ H4,
                  MsStep cfgMs.R_env (rcAdd1 R r) (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
                  (ins = 2#32 → khdInvInf cfgMs rawBase extInv (fun _ _ => True) H4 (rcAdd1 R r)
                    A F d kf' m4) ∧
                  (ins ≠ 2#32 → khdInvInf cfgMs rawBase extInv P2 H4 (rcAdd1 R r) A F d kf' m4))
                fun _ H4 m4 hMs4 h2 hne2 => ⟨H4, hMs4, h2, hne2⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32])
            (by mext) hIns, ?_⟩
          rintro ⟨ins, ⟨⟩⟩ m4 ⟨H4, hMs4, hIns2, hInsOk⟩
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            exact khd_failOom_ok
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hIns2 hi2)
              fun ec5 m5 hI5 =>
                khds_decObj_inv (extInv := extInv) extMono extFramed
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  (khdInvInf_to_inv hI5)
                  fun H6 m6 hMs6 hI6 => khds_recExit_inv hI6 fun m7 hI7 =>
                    hQ false 0#64 ec5 H6 m7
                      (khd_msStep_mask_trans hmInv0 hMs3
                        (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI3)
                          (msStep_weaken_add1 hMs4) hMs6))
                      (fun _ => msReach_fuel_le (by omega) hI7) (fun h => by cases h)
          · rw [ite_eq_right hi2]
            have hrL4 : LiveExprIn H4 r rE :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega))
                (liveExprIn_mask_iff.mpr hrL3))
            exact khd_recExit (hInsOk hi2) fun m5 hI5 =>
              hQ true r 0#32 H4 m5
                (khd_msStep_mask_trans hmInv0 hMs3 (msStep_weaken_add1 hMs4))
                (fun h => by cases h)
                fun _ => ⟨kf', hkf', hI5, cinfo, rE, hfind, hrL4, hrel⟩

end

/-! ## 2. `lean__tc_infer_app` Loop, `lk_tc_infer` on App Spine, `lk_tc_is_prop`, & `proof_irrel` -/

private theorem khds_inferAppLoop_ok {Γext Ψ cfgMs rawBase extInv P_inf H0 R A F d kf e
    data capB ptrs nargs tyNm m0} {Q : Post [.bool, i64, i32]}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hPm : khdPinfMono P_inf)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (htok : UnivTcWhnfDeepWpBase.BufTok A data capB ptrs)
    (hd0 : data ≠ 0#64) (hplen : ptrs.length ≤ 0x01000000)
    (hnEq : nargs.toNat = ptrs.length)
    (hptrs0 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H0 p aE ∧ RcReachMs cfgMs.R_env R H0 p)
    (rem : Nat) (i : BitVec 64) (fType : BitVec 64) (fTypeE : LkExpr)
    (hrem : i.toNat + rem = nargs.toNat)
    (hpi : khdHasPiSpineToConst rem tyNm fTypeE)
    (hm0 : khdInvInf cfgMs rawBase extInv P_inf H0 (rcAdd1 R fType)
      (UnivTcWhnfDeepWpBase.bufA A data capB) (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf m0)
    (hf0 : LiveExprIn H0 fType fTypeE)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → khdInvInf cfgMs rawBase extInv P_inf H' (rcAdd1 R r) A F d kf m' ∧
        LiveExprIn H' r (.const tyNm [])) → Q (ok, r, ec, ()) m') :
    leanTcInferAppLoop Γext cfgMs.rt cfgMs.tc e data nargs Q (rem + 1) i 0#64 fType m0 := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  induction rem generalizing H0 i fType fTypeE m0 with
  | zero =>
    dsimp only [leanTcInferAppLoop]
    have hnotLt : i.ult nargs = false := by
      unfold BitVec.ult; simp only [decide_eq_false_iff_not, Nat.not_lt]; omega
    rw [ite_eq_right (by rw [hnotLt]; decide), show nargs - 0#64 = nargs by simp]
    have hTyEq : fTypeE = .const tyNm [] := hpi; subst hTyEq
    have hInst := hLiftExt (ex := Extern.mk "lk_expr_instantiate_rev" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (khd_instRev_const_ok (extInv := extInv) extMono extFramed hPm hm0 hd0 hplen hf0
        (fun p hp => let ⟨aE, haE, _⟩ := hptrs0 p hp; ⟨aE, haE⟩) hnEq
        (Q := fun (res, ()) m1 => ∃ H1,
          MsStep cfgMs.R_env (rcAdd1 R fType) (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) ∧
          khdInvInf cfgMs rawBase extInv P_inf H1
            (if res = 0#64 then rcAdd1 R fType else rcAdd1 (rcAdd1 R fType) res)
            (UnivTcWhnfDeepWpBase.bufA A data capB) (UnivTcWhnfDeepWpBase.bufF data capB ptrs F)
            d kf m1 ∧
          (res ≠ 0#64 → LiveExprIn H1 res (.const tyNm [])))
        fun _ H1 m1 hMs1 hI1 hres => ⟨H1, hMs1, hI1, hres⟩)
    refine ⟨_, hInst, ?_⟩
    rintro ⟨res, ⟨⟩⟩ m1 ⟨H1, hMs1, hI1, hres⟩
    dsimp only [mAdoptExpr]
    by_cases hr0 : res = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hI1 ⊢
      exact khd_failOom_ok hLiftExt hI1 fun ec m2 hI2 =>
        ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
          (khd_dec_ok (extInv := extInv) extMono extFramed hPm hI2
            (Q := fun _ m3 => TypeChecker.EngineWpCore.cCall0 Γext "lk_tc_u64_vec_free" [i64, i64]
              (cfgMs.rt, data, ()) (fun m'' => Q (false, 0#64, ec, ()) m'') m3)
            fun _ H3 m3 hMs3 hI3 =>
              ⟨_, hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                (by mext) (by decide) (by decide)
                (khd_u64VecFree_ok extFramed htok hI3 fun m4 hI4 =>
                  hQ false 0#64 ec H3 m4
                    (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hm0) (msStep_weaken_add1 hMs1)
                      hMs3) (fun _ => khdInvInf_to_inv hI4) (fun h => by cases h)),
                fun _ _ hp => hp⟩),
          fun _ _ hp => hp⟩
    · rw [ite_eq_right hr0] at hI1 ⊢
      have hSwap : rcAdd1 (rcAdd1 R fType) res = rcAdd1 (rcAdd1 R res) fType := by
        funext q; unfold rcAdd1; split <;> split <;> omega
      rw [hSwap] at hI1
      refine ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32])
        (by mext) (by decide) (by decide)
        (khd_dec_ok (extInv := extInv) extMono extFramed hPm hI1
          (Q := fun _ m2 => ∃ H2,
            MsStep cfgMs.R_env (rcAdd1 R res) (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
            khdInvInf cfgMs rawBase extInv P_inf H2 (rcAdd1 R res)
              (UnivTcWhnfDeepWpBase.bufA A data capB) (UnivTcWhnfDeepWpBase.bufF data capB ptrs F)
              d kf m2)
          fun _ H2 m2 hMs2 hI2 => ⟨H2, hMs2, hI2⟩), ?_⟩
      rintro _ m2 ⟨H2, hMs2, hI2⟩
      have hres2 : LiveExprIn H2 res (.const tyNm []) :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs2
          (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega))
          (liveExprIn_mask_iff.mpr (hres hr0)))
      exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
        (by mext) (by decide) (by decide)
        (khd_u64VecFree_ok extFramed htok hI2 fun m3 hI3 =>
          hQ true res 0#32 H2 m3
            (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hm0) (msStep_weaken_add1 hMs1)
              (msStep_weaken_add1 hMs2))
            (fun h => by cases h) (fun _ => ⟨hI3, hres2⟩)),
        fun _ _ hp => hp⟩
  | succ rem' ih =>
    cases fTypeE with
    | forallE bNm bTy bBody bBi =>
      dsimp only [leanTcInferAppLoop]
      have hLt : i.ult nargs = true := by
        unfold BitVec.ult; simp only [decide_eq_true_eq]; omega
      rw [ite_eq_left hLt]
      have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
        (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
          (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 7#32 ∧ m' = m0)
            (msReach_to_liveHeapInv (khdInvInf_to_inv hm0)) hf0 ⟨rfl, rfl⟩))
      refine ⟨_, hTag, ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m0b ⟨rfl, hm0b⟩; subst m0b
      rw [ite_eq_left rfl]
      rcases hf0 with ⟨_, _, bp, hcF, _, _, hb⟩
      have hGet2 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
        (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
          (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = bp ∧ m' = m0)
            (msReach_to_liveHeapInv (khdInvInf_to_inv hm0)) hcF (i := 2) (by simp) (by decide)
            ⟨rfl, rfl⟩))
      refine ⟨_, hGet2, ?_⟩
      rintro ⟨b, ⟨⟩⟩ m0c ⟨hbEq, hm0c⟩; dsimp only at hbEq; subst b; subst hm0c
      refine ⟨_, hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
        (khd_inc_ok (extInv := extInv) extMono hPm hm0 (liveExprIn_liveObjAtH hb)
          (Q := fun () m1 => ∃ H1,
            MsStep cfgMs.R_env (rcAdd1 R fType) (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) ∧
            khdInvInf cfgMs rawBase extInv P_inf H1 (rcAdd1 (rcAdd1 R fType) bp)
              (UnivTcWhnfDeepWpBase.bufA A data capB) (UnivTcWhnfDeepWpBase.bufF data capB ptrs F)
              d kf m1)
          fun H1 m1 hMs1 hI1 => ⟨H1, hMs1, hI1⟩), ?_⟩
      rintro ⟨⟩ m1 ⟨H1, hMs1, hI1⟩
      have hSwap : rcAdd1 (rcAdd1 R fType) bp = rcAdd1 (rcAdd1 R bp) fType := by
        funext q; unfold rcAdd1; split <;> split <;> omega
      rw [hSwap] at hI1
      have hRb0 : RcReachMs cfgMs.R_env (rcAdd1 R fType) H0 bp :=
        UnivTcTotalTermBase.rcReachMs_child_ctor
          (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hcF (by simp)
      have hb1 : LiveExprIn H1 bp bBody :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRb0)
          (liveExprIn_mask_iff.mpr hb))
      refine ⟨_, hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32])
        (by mext) (by decide) (by decide)
        (khd_dec_ok (extInv := extInv) extMono extFramed hPm hI1
          (Q := fun _ m2 => ∃ H2,
            MsStep cfgMs.R_env (rcAdd1 R bp) (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
            khdInvInf cfgMs rawBase extInv P_inf H2 (rcAdd1 R bp)
              (UnivTcWhnfDeepWpBase.bufA A data capB) (UnivTcWhnfDeepWpBase.bufF data capB ptrs F)
              d kf m2)
          fun _ H2 m2 hMs2 hI2 => ⟨H2, hMs2, hI2⟩), ?_⟩
      rintro _ m2 ⟨H2, hMs2, hI2⟩
      have hMs02 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
        khd_msStep_mask_trans_add1 (khdInvInf_to_inv hm0) (msStep_weaken_add1 hMs1)
          (msStep_weaken_add1 hMs2)
      have hb2 : LiveExprIn H2 bp bBody :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs2
          (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega))
          (liveExprIn_mask_iff.mpr hb1))
      have hptrs2 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H2 p aE ∧ RcReachMs cfgMs.R_env R H2 p := by
        intro p hp; obtain ⟨aE, haE, hRp⟩ := hptrs0 p hp
        have ⟨hnd0, hL0⟩ := khd_msReach_live_mask (khdInvInf_to_inv hm0)
        exact ⟨aE, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs02
          (rcReachMs_mask_iff.mpr hRp) (liveExprIn_mask_iff.mpr haE)),
          rcReachMs_mask_iff.mp (UnivTcTotalTermBase.rcReachMs_step hnd0
            (fun q hq => hL0 q (by dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega))
            hMs02 (rcReachMs_mask_iff.mpr hRp))⟩
      have hiAdd : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ih hptrs2 (i + 1#64) bp bBody (by omega) hpi hI2 hb2
        fun ok r ec H3 m3 hMs3 hF3 hT3 =>
          hQ ok r ec H3 m3 (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hm0) hMs02 hMs3) hF3 hT3
    | _ => cases hpi

public section

/-- Steps `lk_tc_infer(tc, t)` on app spine `t` headed by `fnNm` (empty `mInferOnly`) at depth
`6`. -/
theorem khd_inferApp_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfgMs rawBase extInv H R A F d kf t tE fnNm tyNm m} {Q : Post [i64]}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 3 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : khdInvInf cfgMs rawBase extInv (fun _ ms => ms.cap = 0#64 ∧ ms.es = []) H R A F d kf m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfgMs.R_env R H t)
    (hn3 : 3 ≤ lkExprAppNumArgs tE) (hfn : lkExprGetAppFn tE = .const fnNm []) (hne : fnNm ≠ tyNm)
    (hFnDef : ∀ cinfo, cfgMs.lkenv.find? fnNm = some cinfo →
      ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
        khdHasPiSpineToConst (lkExprAppNumArgs tE) tyNm dv.toConstantVal.type)
    (hQ : ∀ rawT H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (rawT = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (rawT ≠ 0#64 → ∃ kf1, kf1 + 2 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv
          (fun H_r ms => ms.cap = 16#64 ∧ ms.len.toNat ≤ 2 ∧
            ∀ ent ∈ ms.es, ent.state ≠ 0#32 → ∃ ke, LiveExprIn H_r ent.key ke ∧
              ke.eqv (.const tyNm []) = false)
          H' (rcAdd1 R rawT) A F d kf1 m' ∧ LiveExprIn H' rawT (.const tyNm [])) →
      Q (rawT, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 6 "lk_tc_infer" [i64, i64] [i64] (cfgMs.tc, t, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := kB) hkB hkb ex hex h1 h2
        xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLkI : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLnI : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnApp : lean__tc_infer_app ∈ lkTcInferRemFns := by dsimp only [lkTcInferRemFns]; mfn
  let P_inf1 : LkHeapMap → SfMapState → Prop := fun H_r ms =>
    ms.cap = 16#64 ∧ ms.len.toNat ≤ 1 ∧
    ∀ ent ∈ ms.es, ent.state ≠ 0#32 → ∃ ke, LiveExprIn H_r ent.key ke ∧
      ke.eqv tE = false ∧ ke.eqv (.const tyNm []) = false
  let P_inf2 : LkHeapMap → SfMapState → Prop := fun H_r ms =>
    ms.cap = 16#64 ∧ ms.len.toNat ≤ 2 ∧
    ∀ ent ∈ ms.es, ent.state ≠ 0#32 → ∃ ke, LiveExprIn H_r ent.key ke ∧
      ke.eqv (.const tyNm []) = false
  have hP1m : khdPinfMono P_inf1 := by
    intro H0 H1 R_tot ms hPos hle ⟨hc, hl, hall⟩
    refine ⟨hc, hl, fun ent hent hs => ?_⟩
    obtain ⟨ke, hk, h1, h2⟩ := hall ent hent hs
    exact ⟨ke, liveExprIn_mono_on hle (heapClosed_reach H0 _)
        (TwoZoneReach.root (hPos ent hent hs)) hk,
      h1, h2⟩
  have hFnNeTyEqv : (LkExpr.const fnNm []).eqv (.const tyNm []) = false := by
    simp [LkExpr.eqv, LkExpr.eqWith, beq_eq_false_iff_ne.mpr hne]
  have htIsApp : ∃ fE aE, tE = .app fE aE := by
    cases tE with | app f a => exact ⟨f, a, rfl⟩ | _ => simp [lkExprAppNumArgs] at hn3
  have hFnNeTEqv : (LkExpr.const fnNm []).eqv tE = false := by
    obtain ⟨f, a, rfl⟩ := htIsApp; rfl
  have htNeTyEqv : tE.eqv (.const tyNm []) = false := by
    obtain ⟨f, a, rfl⟩ := htIsApp; rfl
  have hmInv0 := khdInvInf_to_inv hm
  refine lkTcFullRecEnv_core_intro hFnLkI ?_
  change lkTcInferSpec (lkTcFullStepPrev Γext 5) (cfgMs.tc, t, ()) m Q (fun _ _ _ _ => False)
  dsimp only [lkTcInferSpec, cWrapExpE, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt hmInv0
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let QlnT : Post [.bool, i64, i32] := fun (ok, v, err, ()) m1 =>
    if ok = false then
      TypeChecker.EngineWpCore.mTcEnsureErr (lkTcFullStepPrev Γext 5) cfgMs.tc err
        (fun m' => Q (0#64, ()) m') m1
    else TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 5) cfgMs.rt 1#64
      (fun m' => Q (v, ()) m') m1
  refine ⟨QlnT, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLnI),
    (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
      lkTcFullRecEnv_core_intro hFnLnI ?_⟩⟩, fun _ _ hp => hp⟩
  change leanTcInferSpec (lkTcFullStepPrev Γext 4) (cfgMs.rt, cfgMs.tc, t, ()) m QlnT
    (fun _ _ _ _ => False)
  dsimp only [leanTcInferSpec]
  refine ⟨QlnT, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
    (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨4, by omega,
      lkTcFullRecEnv_core_intro hFnCore ?_⟩⟩, fun _ _ hp => hp⟩
  change leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext 3) (cfgMs.rt, cfgMs.tc, t, true, ())
    m QlnT (fun _ _ _ _ => False)
  dsimp only [leanTcInferTypeCoreSpec]
  have hRetF : ∀ {H1 m1 err1}, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1 →
      QlnT (false, 0#64, err1, ()) m1 := fun {H1 _ _} hMs1 hI1 => by
    dsimp only [QlnT]; rw [ite_eq_left rfl]
    exact khds_ensureErr_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1
      fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
  have hHlb := hLiftExt (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.hasLooseBvars_has (t, ()) m (fun _ m' => m' = m) _
      (let ⟨hdr, R0, hda⟩ :=
        UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv hmInv0) ht
       ⟨hdr, tE.data, R0, hda, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext) hHlb, ?_⟩
  rintro ⟨hlb, ⟨⟩⟩ m1 hm1; subst m1
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0]
    exact khds_setErr_inv (extInv := extInv) extMono
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      hmInv0 (by decide) (liveExprIn_liveObjAtH ht) (Or.inl rfl) (Or.inl rfl)
      fun _ H1 m1 hMs1 hI1 => hRetF hMs1 hI1
  · rw [ite_eq_right hlb0]
    refine khds_scopedEnter (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => khds_tcErrCode_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hI1 (by decide) fun _ m2 hI2 => hRetF (msStep_refl _ _ _) hI2)
      fun kf1 m1 hkf1 hI1 => ?_
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (khdInvInf_to_inv hI1) rfl))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1b hm1b; subst m1b
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (khdInvInf_to_inv hI1)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    dsimp only; rw [ite_eq_left rfl]; dsimp only [leanTcInferCoreCache]
    have hFind := hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_extra (by mem_extra_idx_ds 32) _ _ _ _
        (khd_mapFind_miss_spec (slot := .inferOnly)
          (Q := fun (hit, ()) m2 => (hit = 0#64 ∨ hit = 2#64) ∧
            khdInvInf cfgMs rawBase extInv (fun _ ms => ms.cap = 0#64 ∧ ms.es = [])
              H R A F d kf1 m2)
          ht hI1 (fun _ _ _ _ ⟨_, hes⟩ ent hent => by rw [hes] at hent; cases hent)
          fun _ _ h02 hI2 => ⟨h02, hI2⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) hFind, ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m2 ⟨h02, hI2⟩
    by_cases h2 : hit = 2#64
    · rw [ite_eq_left h2]
      exact khd_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
        fun _ m3 hI3 => khds_recExit_inv (khdInvInf_to_inv hI3) fun m4 hI4 =>
          hRetF (msStep_refl _ _ _) (msReach_fuel_le (by omega) hI4)
    · have hh0 : hit = 0#64 := h02.resolve_right h2; subst hh0
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      have hTag5 : BitVec.ofNat 32 (lkExprTag tE) = 5#32 := by
        obtain ⟨f, a, rfl⟩ := htIsApp; rfl
      have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
        (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
          (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m2)
            (msReach_to_liveHeapInv (khdInvInf_to_inv hI2)) ht ⟨hTag5, rfl⟩))
      refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
      rintro ⟨tg, ⟨⟩⟩ m2b ⟨rfl, hm2b⟩; subst m2b
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]
      -- Call `lean__tc_infer_app(rt, tc, t, true)` at depth 3!
      let Qapp : Post [.bool, i64, i32] := fun (ok, r, _, ()) m3 =>
        ∃ H3, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
          (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf1 m3) ∧
          (ok = true → ∃ kf2, kf2 + 1 ≤ kf1 ∧
            khdInvInf cfgMs rawBase extInv P_inf1 H3 (rcAdd1 R r) A F d kf2 m3 ∧
            LiveExprIn H3 r (.const tyNm []))
      refine ⟨Qapp, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_inferRem hFnApp),
        (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨3, by omega,
          lkTcFullRecEnv_inferRem_intro hFnApp ?_⟩⟩, ?_⟩
      · change leanTcInferAppSpec (lkTcFullStepPrev Γext 2)
          (cfgMs.rt, cfgMs.tc, t, true, ()) m2 Qapp (fun _ _ _ _ => False)
        dsimp only [leanTcInferAppSpec, collectAppArgsSpec]
        rw [ite_eq_right (by decide)]
        have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
          (by mext) (by decide) (by decide)
          (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m2 ∧
              n.toNat = lkExprAppNumArgs tE)
            (khdInvInf_to_inv hI2) ht fun _ hn _ _ _ => ⟨rfl, hn⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
          (by mext) hNum, ?_⟩
        rintro ⟨nargs, ⟨⟩⟩ m2c ⟨hm2c, hnEq⟩; subst m2c
        have hnNe0 : nargs ≠ 0#64 := fun h => by
          have h1 := congrArg BitVec.toNat h
          rw [hnEq, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; omega
        rw [ite_eq_right hnNe0]
        have hAlloc := hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64])
          (by mext) (by decide) (by decide)
          (khd_u64VecAlloc_ok hI2 hnNe0 (Q := fun (raw, ()) m3 =>
            (raw = 0#64 ∧ khdInvInf cfgMs rawBase extInv (fun _ ms => ms.cap = 0#64 ∧ ms.es = [])
              H R A F d kf1 m3) ∨
            (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = nargs.toNat ∧ nargs.toNat ≤ 0x01000000 ∧
              UnivTcWhnfDeepWpBase.BufTok A raw capB ptrs ∧
              khdInvInf cfgMs rawBase extInv (fun _ ms => ms.cap = 0#64 ∧ ms.es = []) H R
                (UnivTcWhnfDeepWpBase.bufA A raw capB)
                (UnivTcWhnfDeepWpBase.bufF raw capB ptrs F) d kf1 m3)) fun _ _ h => h)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64])
          (by mext) hAlloc, ?_⟩
        rintro ⟨data, ⟨⟩⟩ m2d (⟨rfl, hI2d⟩ | ⟨capB, old, hd0, holdL, hnLe, htok, hI2d⟩)
        · rw [ite_eq_left rfl, ite_eq_left rfl]
          exact khd_failOom_ok
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2d
            fun ec m3 hI3 =>
              ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                  (by mext) (by decide) (by decide)
                  (khd_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := []) extFramed
                    (fun h => absurd rfl h) (by simpa [UnivTcWhnfDeepWpBase.bufA,
                      UnivTcWhnfDeepWpBase.bufF] using hI3)
                    (Q := fun () m4 => Qapp (false, 0#64, ec, ()) m4)
                    fun m4 hI4 => ⟨H, msStep_refl _ _ _, (fun _ => khdInvInf_to_inv hI4),
                      fun h => by cases h⟩)),
                fun _ _ hp => hp⟩
        · rw [ite_eq_right hd0]
          have hFill := hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64])
            (by mext) (by decide) (by decide)
            (khd_u64VecFill_exact_ok false hI2d ht hRt hd0 holdL hnEq hnLe
              (Q := fun (fRaw, ()) m3 => ∃ ptrs, ptrs.length = nargs.toNat ∧
                LiveExprIn H fRaw (.const fnNm []) ∧ RcReachMs cfgMs.R_env R H fRaw ∧
                (∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfgMs.R_env R H p) ∧
                khdInvInf cfgMs rawBase extInv (fun _ ms => ms.cap = 0#64 ∧ ms.es = []) H R
                  (UnivTcWhnfDeepWpBase.bufA A data capB)
                  (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf1 m3)
              fun hd ptrs m3 hpl hhd hRhd hall hI3 =>
                ⟨ptrs, hpl, hfn ▸ hhd, hRhd, hall, hI3⟩)
          refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] [i64])
            (by mext) hFill, ?_⟩
          rintro ⟨fRaw, ⟨⟩⟩ m3 ⟨ptrs, hptrsL, hfRawL, hRfRaw, hptrsR, hI3⟩
          have htok' : UnivTcWhnfDeepWpBase.BufTok A data capB ptrs := fun h => by
            obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by rw [hptrsL, ← holdL]; exact h3, h4⟩
          have hfNe0 : fRaw ≠ 0#64 := liveExprIn_ne_zero hfRawL
          rw [ite_eq_right hfNe0]
          -- Call `khd_inferConst_ok` on `fRaw = .const fnNm []` at depth 2!
          let QinfF : Post [.bool, i64, i32] := fun (okF, fType, _, ()) m4 =>
            ∃ H4, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) ∧
              (okF = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 R
                (UnivTcWhnfDeepWpBase.bufA A data capB)
                (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf1 m4) ∧
              (okF = true → ∃ kf2, kf2 + 1 ≤ kf1 ∧
                khdInvInf cfgMs rawBase extInv P_inf1 H4 (rcAdd1 R fType)
                  (UnivTcWhnfDeepWpBase.bufA A data capB)
                  (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf2 m4 ∧
                ∃ rE, LiveExprIn H4 fType rE ∧ khdHasPiSpineToConst nargs.toNat tyNm rE)
          refine ⟨QinfF, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
            (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
              khd_inferConst_ok (extInv := extInv) (P2 := P_inf1) api ro hΨM hΨLe hkB hkb
                extMono extFramed khdPinfMono_empty
                hI3 hfRawL hRfRaw
                (fun _ _ _ _ ⟨_, hes⟩ ent hent => by rw [hes] at hent; cases hent)
                (fun _ _ h => Or.inl h)
                (fun Hr Hr' ms ms' _ _ _ hfR' ⟨hc0, _⟩ hc16 hlen1 hall =>
                  ⟨hc16, by rw [hlen1, ite_eq_left hc0]; omega, fun ent hent hs => by
                    rcases hall ent hent hs with ⟨rfl, _⟩ | ⟨h0, _⟩
                    · exact ⟨.const fnNm [], hfR', hFnNeTEqv, hFnNeTyEqv⟩
                    · exact absurd hc0 h0⟩)
                (fun ci hci => let ⟨dv, hdv, hlp, _⟩ := hFnDef ci hci; by subst hdv; exact hlp)
                fun okF fType _ H4 m4 hMs4 hF4 hT4 =>
                  ⟨H4, hMs4, hF4, fun hok => by
                    obtain ⟨kf2, hkf2, hI4, ci, rE, hfind, hrL, hrel⟩ := hT4 hok
                    obtain ⟨dv, rfl, _, hpi⟩ := hFnDef ci hfind
                    exact ⟨kf2, hkf2, hI4, rE, hrL,
                      hnEq ▸ khds_v2ExprInstRel_nil_pi hpi hrel⟩⟩⟩⟩, ?_⟩
          rintro ⟨okF, fType, _, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
          cases okF
          · simp only [↓reduceIte]
            exact ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                (by mext) (by decide) (by decide)
                (sfMpzBoundLe_lift_asm
                  (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
                  _ _ _ _ (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok' (hF4 rfl)
                    (fun h => extFramed h) fun m5 hI5 =>
                      ⟨H4, hMs4, (fun _ => hI5), fun h => by cases h⟩))),
              fun _ _ hp => hp⟩
          · simp only [Bool.true_eq_false, ↓reduceIte]
            obtain ⟨kf2, hkf2, hI4, rE, hrL4, hpi4⟩ := hT4 rfl
            have hptrs4 : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H4 p aE ∧ RcReachMs cfgMs.R_env R H4 p := by
              intro p hp; obtain ⟨aE, haE, hRp⟩ := hptrsR p hp
              have ⟨hnd0, hL0⟩ := khd_msReach_live_mask (khdInvInf_to_inv hI3)
              exact ⟨aE, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                (rcReachMs_mask_iff.mpr hRp) (liveExprIn_mask_iff.mpr haE)),
                rcReachMs_mask_iff.mp (UnivTcTotalTermBase.rcReachMs_step hnd0 hL0 hMs4
                  (rcReachMs_mask_iff.mpr hRp))⟩
            refine ⟨nargs.toNat + 1, khds_inferAppLoop_ok (extInv := extInv) extMono extFramed hP1m
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) htok' hd0
              (by omega) hptrsL.symm hptrs4 nargs.toNat 0#64 fType rE (by simp) hpi4 hI4 hrL4
              fun okL rL _ H5 m5 hMs5 hFL hTL =>
                ⟨H5, khd_msStep_mask_trans (khdInvInf_to_inv hI3) hMs4 hMs5,
                  (fun h => msReach_fuel_le (by omega) (hFL h)),
                  fun h => let ⟨hI5, hr5⟩ := hTL h; ⟨kf2, hkf2, hI5, hr5⟩⟩⟩
      · rintro ⟨okA, tTy, _, ⟨⟩⟩ m3 ⟨H3, hMs3, hFA, hTA⟩
        cases okA
        · simp only [↓reduceIte]
          exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            (khds_recExit_inv (hFA rfl) fun m4 hI4 =>
              hRetF hMs3 (msReach_fuel_le (by omega) hI4))
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨kf2, hkf2, hI3, htTy3⟩ := hTA rfl
          refine khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) ?_
          have ht3 : LiveExprIn H3 t tE :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRt)
              (liveExprIn_mask_iff.mpr ht))
          have hIns := hLiftExt (ex := Extern.mk "lk_expr_map_insert"
              [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_extra (by mem_extra_idx_ds 33) _ _ _ _
              (khd_inferOnly_insert_noOvr_spec (extInv := extInv) (P1 := P_inf1) (P2 := P_inf2)
                extMono hI3
                ht3 htTy3
                (fun _ _ ⟨hc16, hl1, hall⟩ => Or.inr ⟨hc16, by omega, fun ent hent hs =>
                  let ⟨ke, hke, hneqT, _⟩ := hall ent hent hs; ⟨ke, hke, hneqT⟩⟩)
                (fun Hr Hr' ms ms' hwfR hPres htR' ⟨hc16, hl1, hall⟩ hc16' hlen' hall' =>
                  ⟨hc16', by rw [hlen', ite_eq_right (by rw [hc16]; decide)]; omega,
                   fun ent hent hs => by
                     rcases hall' ent hent hs with ⟨rfl, _⟩ | ⟨_, hm0, hs0⟩
                     · exact ⟨tE, htR', htNeTyEqv⟩
                     · obtain ⟨ke, hke0, _, hneqTy⟩ := hall ent hm0 hs0
                       obtain ⟨ke', hke0', hke'⟩ := hPres ent hm0 hs0
                       have hkeEq : ke' = ke :=
                         lkExpr_realizes_det (lkHeapWf_twoZoneWf hwfR) hke0' hke0
                       exact ⟨ke, hkeEq ▸ hke', hneqTy⟩⟩)
                (Q := fun (ins, ()) m4 => ∃ H4,
                  MsStep cfgMs.R_env (rcAdd1 R tTy) (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H4) ∧
                  (ins = 2#32 → khdInvInf cfgMs rawBase extInv (fun _ _ => True) H4 (rcAdd1 R tTy)
                    A F d kf2 m4) ∧
                  (ins ≠ 2#32 → khdInvInf cfgMs rawBase extInv P_inf2 H4 (rcAdd1 R tTy)
                    A F d kf2 m4))
                fun _ H4 m4 hMs4 h2 hne2 => ⟨H4, hMs4, h2, hne2⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32])
            (by mext) hIns, ?_⟩
          rintro ⟨ins, ⟨⟩⟩ m4 ⟨H4, hMs4, hIns2, hInsOk⟩
          by_cases hi2 : ins = 2#32
          · rw [ite_eq_left hi2]
            exact khd_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              (hIns2 hi2) fun _ m5 hI5 =>
                khds_decObj_inv (extInv := extInv) extMono extFramed
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  (khdInvInf_to_inv hI5)
                  fun H6 m6 hMs6 hI6 => khds_recExit_inv hI6 fun m7 hI7 =>
                    hRetF (khd_msStep_mask_trans hmInv0 hMs3
                      (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI3)
                        (msStep_weaken_add1 hMs4) hMs6)) (msReach_fuel_le (by omega) hI7)
          · rw [ite_eq_right hi2]
            have htTy4 : LiveExprIn H4 tTy (.const tyNm []) :=
              liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega))
                (liveExprIn_mask_iff.mpr htTy3))
            exact khd_recExit (hInsOk hi2) fun m5 hI5 => by
              dsimp only [QlnT]; rw [ite_eq_right (by decide)]
              exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                (hQ tTy H4 m5 (khd_msStep_mask_trans hmInv0 hMs3 (msStep_weaken_add1 hMs4))
                  (fun h => absurd h (liveExprIn_ne_zero htTy4))
                  fun _ => ⟨kf2, by omega, hI5, htTy4⟩)

/-- Steps `lk_tc_is_prop(tc, tTy)` on `.const tyNm []` (non-Prop type) at depth `6`. -/
theorem khd_isPropFalse_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfgMs rawBase extInv H R A F d kf tTy tyNm m} {Q : Post [i32]}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 3 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : khdInvInf cfgMs rawBase extInv
      (fun H_r ms => ms.cap = 16#64 ∧ ms.len.toNat ≤ 2 ∧
        ∀ ent ∈ ms.es, ent.state ≠ 0#32 → ∃ ke, LiveExprIn H_r ent.key ke ∧
          ke.eqv (.const tyNm []) = false) H R A F d kf m)
    (htTy : LiveExprIn H tTy (.const tyNm [])) (hRtTy : RcReachMs cfgMs.R_env R H tTy)
    (hTySort : ∀ cinfo, cfgMs.lkenv.find? tyNm = some cinfo →
      cinfo.toConstantVal.levelParams = [] ∧
      ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false)
    (hQ : ∀ p H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (p = 2#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (p ≠ 2#32 → p = 0#32 ∧ ∃ kf2, kf2 + 1 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv (fun _ _ => True) H' R A F d kf2 m') →
      Q (p, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 6 "lk_tc_is_prop" [i64, i64] [i32] (cfgMs.tc, tTy, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := kB) hkB hkb ex hex h1 h2
        xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLkI : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLnI : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLkP : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLnP : lean__tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnES : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnESC : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hP2m := khdPinfMono_avoidConst tyNm 2
  refine lkTcFullRecEnv_core_intro hFnLkP ?_
  change lkTcIsPropSpec (lkTcFullStepPrev Γext 5) (cfgMs.tc, tTy, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcIsPropSpec, cWrapExpB, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm', hm2'⟩ := khds_tcStRt (khdInvInf_to_inv hm)
  refine ⟨cfgMs.st, R1, hm', cfgMs.rt, R2, hm2', ?_⟩
  let QlnP : Post [.bool, .bool, i32] := fun (okP, isP, errP, ()) m2 =>
    if okP = false then
      TypeChecker.EngineWpCore.mTcEnsureErr (lkTcFullStepPrev Γext 5) cfgMs.tc errP
        (fun m' => Q (2#32, ()) m') m2
    else Q (if isP then 1#32 else 0#32, ()) m2
  refine ⟨QlnP, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLnP),
    (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
      lkTcFullRecEnv_core_intro hFnLnP ?_⟩⟩, fun _ _ hp => hp⟩
  change leanTcIsPropSpec (lkTcFullStepPrev Γext 4) (cfgMs.rt, cfgMs.tc, tTy, ()) m
    QlnP (fun _ _ _ _ => False)
  dsimp only [leanTcIsPropSpec]
  have hRetPF : ∀ {H2 m2 err2},
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 R A F d kf m2 →
      QlnP (false, false, err2, ()) m2 := fun {H2 _ _} hMs2 hI2 => by
    dsimp only [QlnP]; rw [ite_eq_left rfl]
    exact khds_ensureErr_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
      fun m3 hI3 => hQ 2#32 H2 m3 hMs2 (fun _ => hI3) (fun h => absurd rfl h)
  -- Call `lk_tc_infer(tc, tTy)` at depth 4 via `khd_inferConst_ok`!
  let QinfTy : Post [i64] := fun (tTyy, ()) m2 =>
    ∃ H2, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) ∧
      (tTyy = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 R
        A F d kf m2) ∧
      (tTyy ≠ 0#64 → ∃ kf2, kf2 + 1 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv (fun _ _ => True) H2 (rcAdd1 R tTyy)
          A F d kf2 m2 ∧
        ∃ u, LiveExprIn H2 tTyy (.sort u) ∧ u.isAlwaysZero = false)
  refine ⟨QinfTy, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLkI),
    (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨4, by omega,
      lkTcFullRecEnv_core_intro hFnLkI ?_⟩⟩, ?_⟩
  · change lkTcInferSpec (lkTcFullStepPrev Γext 3) (cfgMs.tc, tTy, ()) m QinfTy
      (fun _ _ _ _ => False)
    dsimp only [lkTcInferSpec, cWrapExpE, TypeChecker.EngineWpCore.mTcRt]
    refine ⟨cfgMs.st, R1, hm', cfgMs.rt, R2, hm2', ?_⟩
    let QlnTy : Post [.bool, i64, i32] := fun (ok, v, err, ()) m2 =>
      if ok = false then
        TypeChecker.EngineWpCore.mTcEnsureErr (lkTcFullStepPrev Γext 3) cfgMs.tc err
          (fun m' => QinfTy (0#64, ()) m') m2
      else TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 3) cfgMs.rt 1#64
        (fun m' => QinfTy (v, ()) m') m2
    refine ⟨QlnTy, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLnI),
      (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨3, by omega,
        lkTcFullRecEnv_core_intro hFnLnI ?_⟩⟩, fun _ _ hp => hp⟩
    change leanTcInferSpec (lkTcFullStepPrev Γext 2) (cfgMs.rt, cfgMs.tc, tTy, ()) m
      QlnTy (fun _ _ _ _ => False)
    dsimp only [leanTcInferSpec]
    refine ⟨QlnTy, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
      (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
        khd_inferConst_ok (extInv := extInv) api ro hΨM hΨLe hkB hkb extMono extFramed hP2m hm htTy
          hRtTy
          (fun H_r _ hwfR _ ⟨_, _, hall⟩ ent hent hs kE hkE => by
            obtain ⟨ke0, hke0, hneq⟩ := hall ent hent hs
            have hkeEq : kE = ke0 :=
              lkExpr_realizes_det (lkHeapWf_twoZoneWf hwfR) hkE hke0
            rw [hkeEq]; exact hneq)
          (fun _ _ ⟨hc16, hl2, hall⟩ => Or.inr ⟨hc16, hl2, hall⟩)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
          (fun ci hci => (hTySort ci hci).1)
          fun ok r ec H2 m2 hMs2 hF2 hT2 => by
            cases ok
            · dsimp only [QlnTy]; rw [ite_eq_left rfl]
              exact khds_ensureErr_inv
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                (hF2 rfl) fun m3 hI3 => ⟨H2, hMs2, fun _ => hI3, fun h => absurd rfl h⟩
            · dsimp only [QlnTy]; rw [ite_eq_right (by decide)]
              obtain ⟨kf2, hkf2, hI2, ci, rE, hfind, hrL2, hrel⟩ := hT2 rfl
              obtain ⟨_, u, hEqS, hnz⟩ := hTySort ci hfind
              rw [hEqS] at hrel; have hSr := khds_v2ExprInstRel_nil_sort hrel; subst hSr
              exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                ⟨H2, hMs2, (fun h => absurd h (liveExprIn_ne_zero hrL2)),
                  fun _ => ⟨kf2, hkf2, hI2, u, hrL2, hnz⟩⟩⟩⟩, fun _ _ hp => hp⟩
  · rintro ⟨tTyy, ⟨⟩⟩ m2 ⟨H2, hMs2, hFTy, hTTy⟩
    dsimp only [mAdoptTcRes]
    by_cases hty0 : tTyy = 0#64
    · subst hty0
      refine khd_rdErr (hFTy rfl) fun err2 => ?_
      by_cases he2 : err2 ≠ 0#32
      · rw [ite_eq_left he2, ite_eq_right (by decide)]; exact hRetPF hMs2 (hFTy rfl)
      · rw [ite_eq_right he2, ite_eq_left rfl]
        exact khds_setErr_inv (extInv := extInv) extMono
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          (hFTy rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun _ H3 m3 hMs3 hI3 =>
            hRetPF (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs2 hMs3) hI3
    · obtain ⟨kf2, hkf2, hI2, u, huL2, hnz⟩ := hTTy hty0
      refine khd_rdErr (khdInvInf_to_inv hI2) fun err2 => ?_
      by_cases he2 : err2 ≠ 0#32
      · rw [ite_eq_left he2, ite_eq_left hty0]
        exact khds_decObj_inv (extInv := extInv) extMono extFramed
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (khdInvInf_to_inv hI2)
          fun H3 m3 hMs3 hI3 => khd_rdErr hI3 fun _ =>
            hRetPF (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs2 hMs3)
              (msReach_fuel_le (by omega) hI3)
      · rw [ite_eq_right he2, ite_eq_right hty0]
        -- Call `lean__tc_ensure_sort(rt, tc, tTyy, tTyy)` (tag 3 = Sort!) at depth 2!
        let Qes : Post [.bool, i64, i32] := fun (okS, sP, _, ()) m3 =>
          okS = true ∧ sP = tTyy ∧ ∃ H3,
            MsStep cfgMs.R_env (rcAdd1 R tTyy)
              (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) ∧
            khdInvInf cfgMs rawBase extInv (fun _ _ => True) H3
              (rcAdd1 (rcAdd1 R tTyy) tTyy) A F d kf2 m3 ∧
            LiveExprIn H3 tTyy (.sort u)
        refine ⟨Qes, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnES),
          (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨2, by omega,
            lkTcFullRecEnv_core_intro hFnES ?_⟩⟩, ?_⟩
        · change leanTcEnsureSortSpec (lkTcFullStepPrev Γext 1)
            (cfgMs.rt, cfgMs.tc, tTyy, tTyy, ()) m2 Qes (fun _ _ _ _ => False)
          dsimp only [leanTcEnsureSortSpec]
          refine ⟨Qes, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnESC),
            (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
              lkTcFullRecEnv_core_intro hFnESC ?_⟩⟩, fun _ _ hp => hp⟩
          change leanTcEnsureSortCoreSpec (lkTcFullStepPrev Γext 0)
            (cfgMs.rt, cfgMs.tc, tTyy, tTyy, ()) m2 Qes (fun _ _ _ _ => False)
          dsimp only [leanTcEnsureSortCoreSpec]
          have hTagS := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
            (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
              (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 3#32 ∧ m' = m2)
                (msReach_to_liveHeapInv (khdInvInf_to_inv hI2)) huL2 ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagS, ?_⟩
          rintro ⟨tg, ⟨⟩⟩ m2b ⟨rfl, hm2b⟩; subst m2b
          rw [ite_eq_left rfl]
          exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
              (khd_inc_ok (extInv := extInv) extMono khdPinfMono_true hI2
                (liveExprIn_liveObjAtH huL2)
                fun H3 m3 hMs3 hI3 =>
                  ⟨rfl, rfl, H3, hMs3, hI3, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3
                    (TwoZoneReach.root (by
                      dsimp only [rcSupp, UnivTcWhnfDeepWpBase.rcFull, rcAdd1]; simp; omega))
                    (liveExprIn_mask_iff.mpr huL2))⟩)),
            fun _ _ hp => hp⟩
        · rintro ⟨okS, sP, _, ⟨⟩⟩ m3 ⟨hOkS, hsP, H3, hMs3, hI3, huL3⟩
          subst hOkS; subst sP; dsimp only; rw [ite_eq_right (by decide)]
          rcases huL3 with ⟨uP, hcS, hu3⟩
          have hGetU := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
            (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
              (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = uP ∧ m' = m3)
                (msReach_to_liveHeapInv (khdInvInf_to_inv hI3)) hcS (i := 0) (by simp)
                (by decide) ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
            (by mext) hGetU, ?_⟩
          rintro ⟨u0, ⟨⟩⟩ m3b ⟨rfl, hm3b⟩; subst m3b
          have hNz := hLiftExt (ex := Extern.mk "lk_level_normalizes_to_zero"
              [i64, i64] [i32]) (by mext) (by decide) (by decide)
            (khd_normZero_sem_ok hI3 hu3.1
              (Q := fun (z, ()) m4 => (z ≠ 2#32 → z = 0#32) ∧
                khdInvInf cfgMs rawBase extInv (fun _ _ => True) H3
                  (rcAdd1 (rcAdd1 R tTyy) tTyy) A F d kf2 m4)
              fun z m4 hI4 hz => ⟨(fun hne2 => Classical.byContradiction fun hne0 => by
                have htr := hz hne2 hne0; rw [hnz] at htr; cases htr), hI4⟩)
          refine ⟨_, hLiftP (ex := Extern.mk "lk_level_normalizes_to_zero"
            [i64, i64] [i32]) (by mext) hNz, ?_⟩
          rintro ⟨z, ⟨⟩⟩ m4 ⟨hz0, hI4⟩
          by_cases hz2 : z = 2#32
          · rw [ite_eq_left hz2]
            exact khd_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              hI4 fun _ m5 hI5 =>
                khds_decObj_inv (extInv := extInv) extMono extFramed
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  (khdInvInf_to_inv hI5) fun H6 m6 hMs6 hI6 =>
                  khds_decObj_inv (extInv := extInv) extMono extFramed
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6
                    fun H7 m7 hMs7 hI7 =>
                      hRetPF (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs2
                        (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI2)
                          (msStep_weaken_add1
                            (khd_msStep_mask_trans (khdInvInf_to_inv hI2) hMs3 hMs6))
                          hMs7))
                        (msReach_fuel_le (by omega) hI7)
          · have hzEq0 : z = 0#32 := hz0 hz2; subst hzEq0
            rw [ite_eq_right (by decide)]
            refine ⟨_, hLiftP (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext)
              (hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32])
                (by mext) (by decide) (by decide)
                (khd_dec_ok (extInv := extInv) extMono extFramed khdPinfMono_true hI4
                  (Q := fun _ m5 => ∃ H5,
                    MsStep cfgMs.R_env (rcAdd1 R tTyy)
                      (lkHeapMaskTwoZone H3) (lkHeapMaskTwoZone H5) ∧
                    khdInvInf cfgMs rawBase extInv (fun _ _ => True) H5
                      (rcAdd1 R tTyy) A F d kf2 m5)
                  fun _ H5 m5 hMs5 hI5 => ⟨H5, hMs5, hI5⟩)), ?_⟩
            rintro _ m5 ⟨H5, hMs5, hI5⟩
            exact ⟨_, hLiftP (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext)
              (hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32])
                (by mext) (by decide) (by decide)
                (khd_dec_ok (extInv := extInv) extMono extFramed khdPinfMono_true hI5
                  (Q := fun _ m6 => QlnP (true, decide ((0#32 : BitVec 32) ≠ 0#32), 0#32, ()) m6)
                  fun _ H6 m6 hMs6 hI6 => by
                    dsimp only [QlnP]; simp only [Bool.true_eq_false, ↓reduceIte,
                      ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
                    exact hQ 0#32 H6 m6 (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs2
                      (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI2)
                        (msStep_weaken_add1
                          (khd_msStep_mask_trans (khdInvInf_to_inv hI2) hMs3 hMs5))
                        hMs6))
                      (fun h => absurd h (by decide))
                      (fun _ => ⟨rfl, kf2, hkf2, hI6⟩))),
              fun _ _ hp => hp⟩

/-- Steps `lean__tc_is_def_eq_proof_irrel(rt, tc, t, s)` on `t` (app spine headed by `fnNm` whose
type is a Pi spine to `tyNm`, with `tyNm` non-Prop!) starting from empty `mInferOnly`:
ALWAYS returns `(true, 2#32, 0#32)` (with `fl` dropped by 3) or `(false, 0#32, ec)` on error! -/
theorem khd_proofIrrelUndef_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfgMs rawBase extInv H R A F d kf t s tE fnNm tyNm m} {Q : Post [.bool, i32, i32]}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 3 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : khdInvInf cfgMs rawBase extInv (fun _ ms => ms.cap = 0#64 ∧ ms.es = []) H R A F d kf m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfgMs.R_env R H t)
    (hn3 : 3 ≤ lkExprAppNumArgs tE) (hfn : lkExprGetAppFn tE = .const fnNm []) (hne : fnNm ≠ tyNm)
    (hFnDef : ∀ cinfo, cfgMs.lkenv.find? fnNm = some cinfo →
      ∃ dv, cinfo = .defnInfo dv ∧ dv.toConstantVal.levelParams = [] ∧
        khdHasPiSpineToConst (lkExprAppNumArgs tE) tyNm dv.toConstantVal.type)
    (hTySort : ∀ cinfo, cfgMs.lkenv.find? tyNm = some cinfo →
      cinfo.toConstantVal.levelParams = [] ∧
      ∃ u, cinfo.toConstantVal.type = .sort u ∧ u.isAlwaysZero = false)
    (hQ : ∀ ok piR ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → piR = 2#32 ∧ ∃ kf', kf' + 3 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv (fun _ _ => True) H' R A F d kf' m') →
      Q (ok, piR, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 7 "lean__tc_is_def_eq_proof_irrel" [i64, i64, i64, i64]
      [.bool, i32, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := kB) hkB hkb ex hex h1 h2
        xs m0 Q0 _ _ h
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnLkI : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLkP : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hmInv0 := khdInvInf_to_inv hm
  refine lkTcFullRecEnv_core_intro hFnPI ?_
  change leanTcIsDefEqProofIrrelSpec (lkTcFullStepPrev Γext 6)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqProofIrrelSpec]
  refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLkI),
    (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨6, by omega,
      khd_inferApp_ok (extInv := extInv) api ro hΨM hΨLe hkB hkb extMono extFramed hm ht hRt hn3
        hfn hne hFnDef
        (Q := fun (rawT, ()) m1 =>
          ∃ H1, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
            (rawT = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
            (rawT ≠ 0#64 → ∃ kf1, kf1 + 2 ≤ kf ∧
              khdInvInf cfgMs rawBase extInv
                (fun H_r ms => ms.cap = 16#64 ∧ ms.len.toNat ≤ 2 ∧
                  ∀ ent ∈ ms.es, ent.state ≠ 0#32 → ∃ ke, LiveExprIn H_r ent.key ke ∧
                    ke.eqv (.const tyNm []) = false)
                H1 (rcAdd1 R rawT) A F d kf1 m1 ∧ LiveExprIn H1 rawT (.const tyNm [])))
        fun _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, ?_⟩
  rintro ⟨rawT, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
  dsimp only [mAdoptTcRes]
  by_cases hr0 : rawT = 0#64
  · subst hr0
    refine khd_rdErr (hF1 rfl) fun err1 => ?_
    by_cases he1 : err1 ≠ 0#32
    · rw [ite_eq_left he1, ite_eq_right (by decide)]
      exact hQ false 0#32 err1 H1 m1 hMs1 (fun _ => hF1 rfl) (fun h => by cases h)
    · rw [ite_eq_right he1, ite_eq_left rfl]
      exact khds_setErr_inv (extInv := extInv) extMono
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        (hF1 rfl) (by decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H2 m2 hMs2 hI2 =>
          hQ false 0#32 ec H2 m2 (khd_msStep_mask_trans hmInv0 hMs1 hMs2)
            (fun _ => hI2) (fun h => by cases h)
  · obtain ⟨kf1, hkf1, hI1, htTy1⟩ := hT1 hr0
    refine khd_rdErr (khdInvInf_to_inv hI1) fun err1 => ?_
    by_cases he1 : err1 ≠ 0#32
    · rw [ite_eq_left he1, ite_eq_left hr0]
      exact khds_decObj_inv (extInv := extInv) extMono extFramed
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (khdInvInf_to_inv hI1)
        fun H2 m2 hMs2 hI2 => khd_rdErr hI2 fun ec2 =>
          hQ false 0#32 ec2 H2 m2 (khd_msStep_mask_trans hmInv0 hMs1 hMs2)
            (fun _ => msReach_fuel_le (by omega) hI2) (fun h => by cases h)
    · rw [ite_eq_right he1, ite_eq_right hr0]
      refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLkP),
        (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨6, by omega,
          khd_isPropFalse_ok (extInv := extInv) api ro hΨM hΨLe hkB hkb extMono extFramed hI1 htTy1
            (TwoZoneReach.root (by dsimp only [rcSupp, rcFull, rcAdd1]; simp; omega)) hTySort
            (Q := fun (p, ()) m2 =>
              ∃ H2, MsStep cfgMs.R_env (rcAdd1 R rawT)
                  (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
                (p = 2#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 (rcAdd1 R rawT)
                  A F d kf1 m2) ∧
                (p ≠ 2#32 → p = 0#32 ∧ ∃ kf2, kf2 + 1 ≤ kf1 ∧
                  khdInvInf cfgMs rawBase extInv (fun _ _ => True) H2 (rcAdd1 R rawT) A F d kf2 m2))
            fun _ H2 m2 hMs2 hFp hTp => ⟨H2, hMs2, hFp, hTp⟩⟩⟩, ?_⟩
      rintro ⟨p, ⟨⟩⟩ m2 ⟨H2, hMs2, hFp, hTp⟩
      by_cases hp2 : p = 2#32
      · rw [ite_eq_left hp2]
        exact khds_tcErrCode_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
          (hFp hp2) (by decide) fun ec m3 hI3 =>
            khds_decObj_inv (extInv := extInv) extMono extFramed
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI3
              fun H4 m4 hMs4 hI4 =>
                hQ false 0#32 ec H4 m4
                  (khd_msStep_mask_trans hmInv0 hMs1
                    (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI1)
                      (msStep_weaken_add1 hMs2) hMs4))
                  (fun _ => msReach_fuel_le (by omega) hI4) (fun h => by cases h)
      · obtain ⟨rfl, kf2, hkf2, hI2⟩ := hTp hp2
        rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        exact ⟨_, hLiftP (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext)
          (hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
            (khd_dec_ok (extInv := extInv) extMono extFramed khdPinfMono_true hI2
              (Q := fun _ m3 => Q (true, 2#32, 0#32, ()) m3)
              fun _ H3 m3 hMs3 hI3 =>
                hQ true 2#32 0#32 H3 m3
                  (khd_msStep_mask_trans hmInv0 hMs1
                    (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI1)
                      (msStep_weaken_add1 hMs2) hMs3))
                  (fun h => by cases h) fun _ => ⟨rfl, kf2, by omega, hI3⟩)),
          fun _ _ hp => hp⟩

end

#assert_std3 khds_scopedEnter
#assert_std3 khds_tcErrCode_inv
#assert_std3 khds_ensureErr_inv
#assert_std3 khds_recExit_inv
#assert_std3 khds_setErr_inv
#assert_std3 khds_decObj_inv
#assert_std3 khds_dec1_inv
#assert_std3 khds_tcStRt
#assert_std3 khds_tcStPool
#assert_std3 khds_tcStEnv
#assert_std3 khd_inferConst_ok
#assert_std3 khd_inferApp_ok
#assert_std3 khd_isPropFalse_ok
#assert_std3 khd_proofIrrelUndef_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer
