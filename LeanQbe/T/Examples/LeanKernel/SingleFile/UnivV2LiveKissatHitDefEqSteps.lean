/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer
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
# V2 Live Kissat HIT DefEq Sub-Call Stepping (`SingleFile/UnivV2LiveKissatHitDefEqSteps`)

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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqSteps

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.LeanObj Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.Recursor TypeChecker.DefEq
  TypeChecker.State
open TypeChecker.EngineProofs (lkTypeCheckerMem)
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
open TypeChecker.EngineWpRecursor
  (leanTcInductiveReduceRecSpec recIndAfterRecInfo recTcFindCinfo lkTcRecursorRemFns)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_whnfRem_intro lkTcFullRecEnv_inferRem_intro
   lkTcFullRecEnv_recRem_intro lkTcFullRecMod_mem_core lkTcFullRecMod_mem_whnfRem
   lkTcFullRecMod_mem_inferRem lkTcFullRecMod_mem_recRem)
open TypeChecker.EngineWpState (SpecMono)
open Kernel FullWpCanon FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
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
open UnivMpzBoundLePart3a (msReach_getAppFn_ok msReach_getAppNumArgs_ok)
open UnivMpzBoundLePart3b (msReach_isDelta_spec)
open UnivMpzBoundLePart4 (sfMpzBoundLe_envOps_compiled_rawExt)
open UnivTcBudgetStepMemSafeBase (lk_sf_tc_unfold_app_spine_cCall_wp)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b)
open UnivV2LiveKissatHitDefEqBase
open UnivV2LiveKissatHitDefEqOps
open UnivV2LiveKissatHitDefEqInfer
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
    throwError "SingleFile.UnivV2LiveKissatHitDefEqSteps leaked arch imports: {arch.toList}"

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_ds" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

public section

/-! ## 3. `lk_tc_whnf_core` (Easy, Defn-App, & Fail-at-1), `offset`, `reduce_nat`, `proj`, &
`unfold_app_spine` -/

/-- Steps `lean__tc_whnf_core` on easy tags (`4 = .const`, `9 = .lit`) at depth `2`. -/
theorem khd_leanWhnfCoreEasy_ok {Γext Ψ cfgMs rawBase extInv P_inf H R A F d kf e eE cr cp m}
    {Q : Post [.bool, i64, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hPm : khdPinfMono P_inf)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m)
    (he : LiveExprIn H e eE) (hEasy : lkExprTag eE = 4 ∨ lkExprTag eE = 9)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r = e ∧ ∃ kf', kf' + 1 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv P_inf H' (rcAdd1 R e) A F d kf' m') →
      Q (ok, r, ec, ()) m') :
    lkTcFullRecEnv Γext 2 "lean__tc_whnf_core" [i64, i64, i64, .bool, .bool] [.bool, i64, i32]
      (cfgMs.rt, cfgMs.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnC : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnW : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnC ?_
  change leanTcWhnfCoreSpec (lkTcFullStepPrev Γext 1)
    (cfgMs.rt, cfgMs.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcWhnfCoreSpec]
  refine ⟨Q, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnW),
    (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
      lkTcFullRecEnv_whnfRem_intro hFnW ?_⟩⟩, fun _ _ hp => hp⟩
  change leanTcWhnfCoreCachedSpec (lkTcFullStepPrev Γext 0)
    (cfgMs.rt, cfgMs.tc, e, cr, cp, true, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcWhnfCoreCachedSpec]
  refine khds_scopedEnter (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
    (fun m1 hI1 => khds_tcErrCode_inv
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
      hI1 (by decide) fun ec m2 hI2 =>
        hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => hI2) (fun h => by cases h))
    fun kf' m1 hkf' hI1 => ?_
  have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = BitVec.ofNat 32 (lkExprTag eE) ∧ m' = m1)
        (msReach_to_liveHeapInv (khdInvInf_to_inv hI1)) he ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
  rintro ⟨tg, ⟨⟩⟩ m1b ⟨rfl, hm1b⟩; subst m1b
  have hDisj : BitVec.ofNat 32 (lkExprTag eE) = 0#32 ∨ BitVec.ofNat 32 (lkExprTag eE) = 3#32 ∨
      BitVec.ofNat 32 (lkExprTag eE) = 2#32 ∨ BitVec.ofNat 32 (lkExprTag eE) = 7#32 ∨
      BitVec.ofNat 32 (lkExprTag eE) = 4#32 ∨ BitVec.ofNat 32 (lkExprTag eE) = 6#32 ∨
      BitVec.ofNat 32 (lkExprTag eE) = 9#32 := by
    rcases hEasy with h4 | h9
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h4])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h9]))))))
  rw [ite_eq_left hDisj]
  exact ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
    (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
      (khd_inc_ok (extInv := extInv) extMono hPm hI1 (liveExprIn_liveObjAtH he)
        fun H2 m2 hMs2 hI2 =>
        khd_recExit hI2 fun m3 hI3 =>
          hQ true e 0#32 H2 m3 hMs2 (fun h => by cases h) fun _ => ⟨rfl, kf', hkf', hI3⟩)),
    fun _ _ hp => hp⟩

/-- Steps `lk_tc_whnf_core(tc, e, cr, cp)` on easy tags (`4 = .const`, `9 = .lit`) at depth `3`. -/
theorem khd_whnfCoreEasy_ok {Γext Ψ cfgMs rawBase extInv P_inf H R A F d kf e eE cr cp m}
    {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hPm : khdPinfMono P_inf)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m)
    (he : LiveExprIn H e eE) (hEasy : lkExprTag eE = 4 ∨ lkExprTag eE = 9)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (r ≠ 0#64 → r = e ∧ ∃ kf', kf' + 1 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv P_inf H' (rcAdd1 R e) A F d kf' m') →
      Q (r, ()) m') :
    lkTcFullRecEnv Γext 3 "lk_tc_whnf_core" [i64, i64, i32, i32] [i64]
      (cfgMs.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 2 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLk : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcWhnfCoreSpec (lkTcFullStepPrev Γext 2) (cfgMs.tc, e, cr, cp, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcWhnfCoreSpec, cWrapExpE, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (khdInvInf_to_inv hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
      khd_leanWhnfCoreEasy_ok (extInv := extInv) extMono hPm hLiftExt hm he hEasy
        fun ok r ec H1 m1 hMs1 hF1 hT1 => by
        cases ok
        · simp only [↓reduceIte]
          exact khds_ensureErr_inv
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
            fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hrEq, kf', hkf', hI1⟩ := hT1 rfl
          subst r
          exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
            (hQ e H1 m1 hMs1 (fun h => absurd h (liveExprIn_ne_zero he))
              fun _ => ⟨rfl, kf', hkf', hI1⟩)⟩⟩, fun _ _ hp => hp⟩

/-- Steps `lk_tc_whnf_core(tc, e, cr, cp)` on ANY `.app` (`tag = 5`) with `kf ≤ 1` and empty
`mWhnf`: ALWAYS fails cleanly with `LK_ERR_FUEL` (returning `0#64`)! -/
theorem khd_whnfCoreAppFail1_ok {Γext Ψ cfgMs rawBase extInv P_inf H R A F d kf e fE aE cr cp m}
    {Q : Post [i64]}
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hkf1 : kf ≤ 1)
    (hm : khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m)
    (he : LiveExprIn H e (.app fE aE)) (hRe : RcReachMs cfgMs.R_env R H e)
    (hQ : ∀ m', SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m' → Q (0#64, ()) m') :
    lkTcFullRecEnv Γext 6 "lk_tc_whnf_core" [i64, i64, i32, i32] [i64]
      (cfgMs.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {n : Nat} {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext n ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {_ ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLk : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnW : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcWhnfCoreSpec (lkTcFullStepPrev Γext 5) (cfgMs.tc, e, cr, cp, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcWhnfCoreSpec, cWrapExpE, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (khdInvInf_to_inv hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  refine ⟨fun (ok, _, err, ()) m1 => ok = false ∧
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m1,
    Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
      (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
        lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcWhnfCoreSpec (lkTcFullStepPrev Γext 4)
      (cfgMs.rt, cfgMs.tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), ()) m _
      (fun _ _ _ _ => False)
    dsimp only [leanTcWhnfCoreSpec]
    refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnW),
      (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨4, by omega,
        lkTcFullRecEnv_whnfRem_intro hFnW ?_⟩⟩, fun _ _ hp => hp⟩
    change leanTcWhnfCoreCachedSpec (lkTcFullStepPrev Γext 3)
      (cfgMs.rt, cfgMs.tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), true, ()) m _
      (fun _ _ _ _ => False)
    dsimp only [leanTcWhnfCoreCachedSpec]
    refine khds_scopedEnter (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => khds_tcErrCode_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hI1 (by decide) fun _ m2 hI2 => ⟨rfl, hI2⟩)
      fun kf0 m1 hkf0 hI1 => ?_
    have hkfZ : kf0 = 0 := by omega
    subst hkfZ
    have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m1)
          (msReach_to_liveHeapInv (khdInvInf_to_inv hI1)) he ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
    rintro ⟨tg, ⟨⟩⟩ m1b ⟨rfl, hm1b⟩; subst m1b
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [leanTcWhnfCoreAfterEasy]
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (khdInvInf_to_inv hI1)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (khdInvInf_to_inv hI1) rfl))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1c hm1c; subst m1c
    have hFind := hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_extra (by mem_extra_idx_ds 32) _ _ _ _
        (khd_mapFind_miss_spec (slot := .whnf)
          (Q := fun (hit, ()) m2 => (hit = 0#64 ∨ hit = 2#64) ∧
            khdInvInf cfgMs rawBase extInv P_inf H R A F d 0 m2)
          he hI1 (fun _ _ _ hC _ ent hent => by rw [hC.2.1] at hent; cases hent)
          fun _ _ h02 hI2 => ⟨h02, hI2⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) hFind, ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m2 ⟨h02, hI2⟩
    by_cases h2 : hit = 2#64
    · rw [ite_eq_left h2]
      exact khd_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
        fun _ m3 hI3 => khds_recExit_inv (khdInvInf_to_inv hI3) fun m4 hI4 =>
          ⟨rfl, msReach_fuel_le (by omega) hI4⟩
    · have hh0 : hit = 0#64 := h02.resolve_right h2; subst hh0
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only [leanTcWhnfCoreDisp]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      dsimp only [leanTcWhnfCoreApp, whnfCollectAppRevArgs]
      have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
        (by mext) (by decide) (by decide)
        (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m2 ∧
            n.toNat = lkExprAppNumArgs (.app fE aE) ∧ n ≠ 0#64)
          (khdInvInf_to_inv hI2) he fun _ hn _ _ hne => ⟨rfl, hn, hne.mpr ⟨fE, aE, rfl⟩⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
      rintro ⟨sz, ⟨⟩⟩ m2b ⟨hm2b, hszEq, hszNe0⟩; subst m2b
      rw [ite_eq_right hszNe0]
      have hAlloc := hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64])
        (by mext) (by decide) (by decide)
        (khd_u64VecAlloc_ok hI2 hszNe0 (Q := fun (raw, ()) m3 =>
          (raw = 0#64 ∧ khdInvInf cfgMs rawBase extInv P_inf H R A F d 0 m3) ∨
          (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = sz.toNat ∧ sz.toNat ≤ 0x01000000 ∧
            UnivTcWhnfDeepWpBase.BufTok A raw capB ptrs ∧
            khdInvInf cfgMs rawBase extInv P_inf H R
              (UnivTcWhnfDeepWpBase.bufA A raw capB)
              (UnivTcWhnfDeepWpBase.bufF raw capB ptrs F) d 0 m3)) fun _ _ h => h)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64])
        (by mext) hAlloc, ?_⟩
      rintro ⟨data, ⟨⟩⟩ m2c (⟨rfl, hI2c⟩ | ⟨capB, old, hd0, holdL, hszLe, htok, hI2c⟩)
      · rw [ite_eq_left rfl]; dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
        exact khd_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2c
          fun _ m3 hI3 =>
            ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                (by mext) (by decide) (by decide)
                (khd_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := []) extFramed
                  (fun h => absurd rfl h) (by simpa [UnivTcWhnfDeepWpBase.bufA,
                    UnivTcWhnfDeepWpBase.bufF] using hI3)
                  fun m4 hI4 => khds_dec1_inv
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    (khds_recExit_inv (khdInvInf_to_inv hI4) fun m5 hI5 =>
                      ⟨rfl, msReach_fuel_le (by omega) hI5⟩))),
              fun _ _ hp => hp⟩
      · rw [ite_eq_right hd0]
        have hFill := hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
          (by mext) (by decide) (by decide)
          (khd_u64VecFill_exact_ok true hI2c he hRe hd0 holdL hszEq hszLe
            (Q := fun (f0, ()) m3 => ∃ ptrs, ptrs.length = sz.toNat ∧ f0 ≠ 0#64 ∧
              khdInvInf cfgMs rawBase extInv P_inf H R
                (UnivTcWhnfDeepWpBase.bufA A data capB)
                (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d 0 m3)
            fun hd ptrs m3 hpl hhd _ _ hI3 => ⟨ptrs, hpl, liveExprIn_ne_zero hhd, hI3⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
          (by mext) hFill, ?_⟩
        rintro ⟨f0, ⟨⟩⟩ m3 ⟨ptrs, hpl, hf0Ne, hI3⟩
        have htok' : UnivTcWhnfDeepWpBase.BufTok A data capB ptrs := fun h => by
          obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by rw [hpl, ← holdL]; exact h3, h4⟩
        dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right hf0Ne]
        -- Call `lean__tc_whnf_core(f0)` with `kf = 0` → immediate `LK_ERR_FUEL`!
        refine ⟨fun (okF, _, _, ()) m4 => okF = false ∧
            SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R
              (UnivTcWhnfDeepWpBase.bufA A data capB)
              (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d 0 m4,
          Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
            (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨2, by omega,
              lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
        · change leanTcWhnfCoreSpec (lkTcFullStepPrev Γext 1)
            (cfgMs.rt, cfgMs.tc, f0, decide (cr ≠ 0#32), decide (cp ≠ 0#32), ()) m3 _
            (fun _ _ _ _ => False)
          dsimp only [leanTcWhnfCoreSpec]
          refine ⟨_, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnW),
            (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
              lkTcFullRecEnv_whnfRem_intro hFnW ?_⟩⟩, fun _ _ hp => hp⟩
          change leanTcWhnfCoreCachedSpec (lkTcFullStepPrev Γext 0)
            (cfgMs.rt, cfgMs.tc, f0, decide (cr ≠ 0#32), decide (cp ≠ 0#32), true, ()) m3 _
            (fun _ _ _ _ => False)
          dsimp only [leanTcWhnfCoreCachedSpec]
          exact khds_scopedEnter
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI3
            (fun m4 hI4 => khds_tcErrCode_inv
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              hI4 (by decide) fun _ m5 hI5 => ⟨rfl, hI5⟩)
            (fun _ _ h0 _ => by omega)
        · rintro ⟨okF, _, _, ⟨⟩⟩ m4 ⟨rfl, hI4⟩
          rw [ite_eq_left rfl]
          exact ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
              (by mext) (by decide) (by decide)
              (sfMpzBoundLe_lift_asm
                (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
                _ _ _ _ (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok' hI4
                  (fun h => extFramed h) fun m5 hI5 =>
                    khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      (khds_recExit_inv hI5 fun m6 hI6 =>
                        ⟨rfl, msReach_fuel_le (by omega) hI6⟩)))),
            fun _ _ hp => hp⟩
  · rintro ⟨ok, _, err, ⟨⟩⟩ m1 ⟨rfl, hI1⟩
    simp only [↓reduceIte]
    exact khds_ensureErr_inv
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 hQ

/-- Steps `lk_tc_whnf_core(tc, t, 0#32, 1#32)` on `t` with head `.const fnNm []` (non-quot,
non-rec) and empty `mWhnf`: returns `tN0 = t` (dropping `fl` by 2) or `0#64` on error! -/
theorem khd_whnfCoreAppDefn_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfgMs rawBase extInv P_inf H R A F d kf t tE fnNm m} {Q : Post [i64]}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 3 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPm : khdPinfMono P_inf)
    (hm : khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfgMs.R_env R H t)
    (hn1 : 1 ≤ lkExprAppNumArgs tE) (hfn : lkExprGetAppFn tE = .const fnNm [])
    (hNotQ : fnNm ≠ lkStrName2 "Quot" "lift" ∧ fnNm ≠ lkStrName2 "Quot" "ind")
    (hNotRec : ∀ cinfo, cfgMs.lkenv.find? fnNm = some cinfo → ∀ rv, cinfo ≠ .recInfo rv)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (r ≠ 0#64 → r = t ∧ ∃ kf', kf' + 2 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv P_inf H' (rcAdd1 R t) A F d kf' m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 6 "lk_tc_whnf_core" [i64, i64, i32, i32] [i64]
      (cfgMs.tc, t, 0#32, 1#32, ()) m Q (fun _ _ _ _ => False) := by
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
  have hFnLk : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnW : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  have hFnLkR : lk_tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLnR : lean__tc_reduce_recursor ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnQR : lean__tc_quot_reduce_rec ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnIR : lean__tc_inductive_reduce_rec ∈ lkTcRecursorRemFns := by
    dsimp only [lkTcRecursorRemFns]; mfn
  have htIsApp : ∃ fE aE, tE = .app fE aE := by
    cases tE with | app f a => exact ⟨f, a, rfl⟩ | _ => simp [lkExprAppNumArgs] at hn1
  have hmInv0 := khdInvInf_to_inv hm
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcWhnfCoreSpec (lkTcFullStepPrev Γext 5) (cfgMs.tc, t, 0#32, 1#32, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcWhnfCoreSpec, cWrapExpE, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt hmInv0
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 =>
    ∃ H1, MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
      (ok = true → r = t ∧ ∃ kf', kf' + 2 ≤ kf ∧
        khdInvInf cfgMs rawBase extInv P_inf H1 (rcAdd1 R t) A F d kf' m1)
  refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
      lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcWhnfCoreSpec (lkTcFullStepPrev Γext 4)
      (cfgMs.rt, cfgMs.tc, t, false, true, ()) m Qln (fun _ _ _ _ => False)
    dsimp only [leanTcWhnfCoreSpec]
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnW),
      (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨4, by omega,
        lkTcFullRecEnv_whnfRem_intro hFnW ?_⟩⟩, fun _ _ hp => hp⟩
    change leanTcWhnfCoreCachedSpec (lkTcFullStepPrev Γext 3)
      (cfgMs.rt, cfgMs.tc, t, false, true, true, ()) m Qln (fun _ _ _ _ => False)
    dsimp only [leanTcWhnfCoreCachedSpec]
    refine khds_scopedEnter (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => khds_tcErrCode_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        hI1 (by decide) fun _ m2 hI2 => ⟨H, msStep_refl _ _ _, (fun _ => hI2), fun h => by cases h⟩)
      fun kf1 m1 hkf1 hI1 => ?_
    have hTag5 : BitVec.ofNat 32 (lkExprTag tE) = 5#32 := by obtain ⟨f, a, rfl⟩ := htIsApp; rfl
    have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m1)
          (msReach_to_liveHeapInv (khdInvInf_to_inv hI1)) ht ⟨hTag5, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
    rintro ⟨tg, ⟨⟩⟩ m1b ⟨rfl, hm1b⟩; subst m1b
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [leanTcWhnfCoreAfterEasy]
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (khdInvInf_to_inv hI1)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (khdInvInf_to_inv hI1) rfl))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1c hm1c; subst m1c
    have hFind := hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_extra (by mem_extra_idx_ds 32) _ _ _ _
        (khd_mapFind_miss_spec (slot := .whnf)
          (Q := fun (hit, ()) m2 => (hit = 0#64 ∨ hit = 2#64) ∧
            khdInvInf cfgMs rawBase extInv P_inf H R A F d kf1 m2)
          ht hI1 (fun _ _ _ hC _ ent hent => by rw [hC.2.1] at hent; cases hent)
          fun _ _ h02 hI2 => ⟨h02, hI2⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) hFind, ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m2 ⟨h02, hI2⟩
    by_cases h2 : hit = 2#64
    · rw [ite_eq_left h2]
      exact khd_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
        fun _ m3 hI3 => khds_recExit_inv (khdInvInf_to_inv hI3) fun m4 hI4 =>
          ⟨H, msStep_refl _ _ _, (fun _ => msReach_fuel_le (by omega) hI4), fun h => by cases h⟩
    · have hh0 : hit = 0#64 := h02.resolve_right h2; subst hh0
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only [leanTcWhnfCoreDisp]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      dsimp only [leanTcWhnfCoreApp, whnfCollectAppRevArgs]
      have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
        (by mext) (by decide) (by decide)
        (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m2 ∧
            n.toNat = lkExprAppNumArgs tE ∧ n ≠ 0#64)
          (khdInvInf_to_inv hI2) ht fun _ hn _ _ hne => ⟨rfl, hn, hne.mpr htIsApp⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
      rintro ⟨sz, ⟨⟩⟩ m2b ⟨hm2b, hszEq, hszNe0⟩; subst m2b
      rw [ite_eq_right hszNe0]
      have hAlloc := hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64])
        (by mext) (by decide) (by decide)
        (khd_u64VecAlloc_ok hI2 hszNe0 (Q := fun (raw, ()) m3 =>
          (raw = 0#64 ∧ khdInvInf cfgMs rawBase extInv P_inf H R A F d kf1 m3) ∨
          (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = sz.toNat ∧ sz.toNat ≤ 0x01000000 ∧
            UnivTcWhnfDeepWpBase.BufTok A raw capB ptrs ∧
            khdInvInf cfgMs rawBase extInv P_inf H R
              (UnivTcWhnfDeepWpBase.bufA A raw capB)
              (UnivTcWhnfDeepWpBase.bufF raw capB ptrs F) d kf1 m3)) fun _ _ h => h)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64])
        (by mext) hAlloc, ?_⟩
      rintro ⟨data, ⟨⟩⟩ m2c (⟨rfl, hI2c⟩ | ⟨capB, old, hd0, holdL, hszLe, htok, hI2c⟩)
      · rw [ite_eq_left rfl]; dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
        exact khd_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2c
          fun _ m3 hI3 =>
            ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                (by mext) (by decide) (by decide)
                (khd_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := []) extFramed
                  (fun h => absurd rfl h) (by simpa [UnivTcWhnfDeepWpBase.bufA,
                    UnivTcWhnfDeepWpBase.bufF] using hI3)
                  fun m4 hI4 => khds_dec1_inv
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    (khds_recExit_inv (khdInvInf_to_inv hI4) fun m5 hI5 =>
                      ⟨H, msStep_refl _ _ _, (fun _ => msReach_fuel_le (by omega) hI5),
                        fun h => by cases h⟩))),
              fun _ _ hp => hp⟩
      · rw [ite_eq_right hd0]
        have hFill := hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
          (by mext) (by decide) (by decide)
          (khd_u64VecFill_exact_ok true hI2c ht hRt hd0 holdL hszEq hszLe
            (Q := fun (f0, ()) m3 => ∃ ptrs, ptrs.length = sz.toNat ∧
              LiveExprIn H f0 (.const fnNm []) ∧ RcReachMs cfgMs.R_env R H f0 ∧
              khdInvInf cfgMs rawBase extInv P_inf H R
                (UnivTcWhnfDeepWpBase.bufA A data capB)
                (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf1 m3)
            fun hd ptrs m3 hpl hhd hRhd _ hI3 => ⟨ptrs, hpl, hfn ▸ hhd, hRhd, hI3⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
          (by mext) hFill, ?_⟩
        rintro ⟨f0, ⟨⟩⟩ m3 ⟨ptrs, hpl, hf0L, hRf0, hI3⟩
        have htok' : UnivTcWhnfDeepWpBase.BufTok A data capB ptrs := fun h => by
          obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by rw [hpl, ← holdL]; exact h3, h4⟩
        dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right (liveExprIn_ne_zero hf0L)]
        -- Call `khd_leanWhnfCoreEasy_ok` on `f0 = .const fnNm []` (`tag = 4`) at depth 2!
        refine ⟨fun (okF, f, _, ()) m4 => ∃ H4,
            MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) ∧
            (okF = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 R
              (UnivTcWhnfDeepWpBase.bufA A data capB)
              (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf1 m4) ∧
            (okF = true → f = f0 ∧ ∃ kf2, kf2 + 1 ≤ kf1 ∧
              khdInvInf cfgMs rawBase extInv P_inf H4 (rcAdd1 R f0)
                (UnivTcWhnfDeepWpBase.bufA A data capB)
                (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf2 m4),
          Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
            (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨2, by omega,
              khd_leanWhnfCoreEasy_ok (extInv := extInv) extMono hPm hLiftExt hI3 hf0L (Or.inl rfl)
                fun okF f _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, hF4, hT4⟩⟩⟩, ?_⟩
        rintro ⟨okF, f, _, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
        cases okF
        · simp only [↓reduceIte]
          exact ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
            (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
              (by mext) (by decide) (by decide)
              (sfMpzBoundLe_lift_asm
                (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
                _ _ _ _ (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok' (hF4 rfl)
                  (fun h => extFramed h) fun m5 hI5 =>
                    khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      (khds_recExit_inv hI5 fun m6 hI6 =>
                        ⟨H4, hMs4, (fun _ => msReach_fuel_le (by omega) hI6),
                          fun h => by cases h⟩)))),
            fun _ _ hp => hp⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hfEq, kf2, hkf2, hI4⟩ := hT4 rfl; subst f
          have hf0L4 : LiveExprIn H4 f0 (.const fnNm []) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4 (rcReachMs_mask_iff.mpr hRf0)
              (liveExprIn_mask_iff.mpr hf0L))
          have hTag4 := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
            (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
              (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m4)
                (msReach_to_liveHeapInv (khdInvInf_to_inv hI4)) hf0L4 ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag4, ?_⟩
          rintro ⟨tg, ⟨⟩⟩ m4b ⟨rfl, hm4b⟩; subst m4b
          rw [ite_eq_right (by decide), ite_eq_left rfl]
          dsimp only [leanTcWhnfSameCont]
          rw [ite_eq_right (by decide), ite_eq_left (by decide)]
          -- Call `lk_tc_reduce_recursor(tc, t, 0#32, 1#32)` at depth 3 → returns `0#64`!
          have ht4 : LiveExprIn H4 t tE :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4 (rcReachMs_mask_iff.mpr hRt)
              (liveExprIn_mask_iff.mpr ht))
          have hRt4 : RcReachMs cfgMs.R_env (rcAdd1 R f0) H4 t :=
            rcReachMs_mask_iff.mp (UnivTcTotalTermBase.rcReachMs_step
              (khd_msReach_live_mask (khdInvInf_to_inv hI3)).1
              (khd_msReach_live_mask (khdInvInf_to_inv hI3)).2 hMs4 (rcReachMs_mask_iff.mpr hRt))
            |> heapReach_mono_root (fun q hq => by
              dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega) _
          let Qrec : Post [i64] := fun (rawRr, ()) m5 => rawRr = 0#64 ∧ m5 = m4
          refine ⟨Qrec, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLkR),
            (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨3, by omega,
              lkTcFullRecEnv_core_intro hFnLkR ?_⟩⟩, ?_⟩
          · change lkTcReduceRecursorSpec (lkTcFullStepPrev Γext 2)
              (cfgMs.tc, t, 0#32, 1#32, ()) m4 Qrec (fun _ _ _ _ => False)
            dsimp only [lkTcReduceRecursorSpec, cWrapExpOE, TypeChecker.EngineWpCore.mTcRt]
            obtain ⟨Rr1, Rr2, hmr1, hmr2⟩ := khds_tcStRt (khdInvInf_to_inv hI4)
            refine ⟨cfgMs.st, Rr1, hmr1, cfgMs.rt, Rr2, hmr2, ?_⟩
            let QlnR : Post [.bool, .bool, i64, i32] := fun (ok, hasV, _, _, ()) m5 =>
              ok = true ∧ hasV = false ∧ m5 = m4
            refine ⟨QlnR, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLnR),
              (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
                lkTcFullRecEnv_core_intro hFnLnR ?_⟩⟩, ?_⟩
            · change leanTcReduceRecursorSpec (lkTcFullStepPrev Γext 1)
                (cfgMs.rt, cfgMs.tc, t, false, true, ()) m4 QlnR (fun _ _ _ _ => False)
              dsimp only [leanTcReduceRecursorSpec]
              have hDoInd : TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 1)
                  "lean__tc_inductive_reduce_rec" [i64, i64, i64, .bool, .bool]
                  [.bool, .bool, i64, i32] (cfgMs.rt, cfgMs.tc, t, false, true, ()) QlnR m4 := by
                refine ⟨QlnR, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_recRem hFnIR),
                  (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
                    lkTcFullRecEnv_recRem_intro hFnIR ?_⟩⟩, fun _ _ hp => hp⟩
                change leanTcInductiveReduceRecSpec (lkTcFullStepPrev Γext 0)
                  (cfgMs.rt, cfgMs.tc, t, false, true, ()) m4 QlnR (fun _ _ _ _ => False)
                dsimp only [leanTcInductiveReduceRecSpec]
                have hGf := hLiftExt (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
                  (by mext) (by decide) (by decide)
                  (msReach_getAppFn_ok (Q := fun (f, ()) m' => m' = m4 ∧
                      LiveExprIn H4 f (.const fnNm []))
                    (khdInvInf_to_inv hI4) ht4 hRt4 fun _ _ hfl => ⟨rfl, hfn ▸ hfl⟩)
                refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
                  (by mext) hGf, ?_⟩
                rintro ⟨recFn, ⟨⟩⟩ m4c ⟨hm4c, hrfL⟩; subst m4c
                have hTg := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
                  (by mext) (by decide) (by decide)
                  (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                    (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m4)
                      (msReach_to_liveHeapInv (khdInvInf_to_inv hI4)) hrfL ⟨rfl, rfl⟩))
                refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTg, ?_⟩
                rintro ⟨ft, ⟨⟩⟩ m4d ⟨rfl, hm4d⟩; subst m4d
                rw [ite_eq_right (by decide)]
                rcases hrfL with ⟨nmp, _, hcRf, hnmRf, _, _⟩
                have hG0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                  (by mext) (by decide) (by decide)
                  (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                    (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmp ∧ m' = m4)
                      (msReach_to_liveHeapInv (khdInvInf_to_inv hI4)) hcRf (i := 0) (by simp)
                      (by decide) ⟨rfl, rfl⟩))
                refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                  (by mext) hG0, ?_⟩
                rintro ⟨rNm, ⟨⟩⟩ m4e ⟨rfl, hm4e⟩; subst m4e
                dsimp only [recTcFindCinfo]
                obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4⟩ :=
                  khds_tcStEnv (khdInvInf_to_inv hI4)
                refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩
                dsimp only; rw [ite_eq_left cfgMs.envPNe]
                refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
                have hFc := hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64])
                  (by mext) (by decide) (by decide)
                  (khd_envFind_ok (Q := fun (ci, ()) m' => m' = m4 ∧
                    (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H4 ci cinfo ∧
                      cfgMs.lkenv.find? fnNm = some cinfo))
                    (khdInvInf_to_inv hI4) ⟨Re2, hme2⟩ hnmRf fun _ hci =>
                      ⟨rfl, fun h0 => let ⟨ciV, hL, _, _, hf⟩ := hci h0; ⟨ciV, hL, hf⟩⟩)
                refine ⟨_, hLiftP (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64])
                  (by mext) hFc, ?_⟩
                rintro ⟨ci, ⟨⟩⟩ m4f ⟨hm4f, hci⟩; subst m4f
                dsimp only [recIndAfterRecInfo]
                by_cases hci0 : ci = 0#64
                · rw [ite_eq_left hci0]; exact ⟨rfl, rfl, rfl⟩
                · rw [ite_eq_right hci0]
                  obtain ⟨cinfo, hciL, hfind⟩ := hci hci0
                  have hIsRec := hLiftExt (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32])
                    (by mext) (by decide) (by decide)
                    (hEnvOps.cinfoIsRec_ok ⟨H4, khdInvInf_to_inv hI4, rfl⟩
                      (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL)
                      (Q := fun (r, ()) m' => r = 0#32 ∧ m' = m4)
                      fun r hr => ⟨Classical.byContradiction fun hrNe => by
                        obtain ⟨rv, hEq⟩ := hr hrNe; exact hNotRec cinfo hfind rv hEq, rfl⟩)
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32])
                    (by mext) hIsRec, ?_⟩
                  rintro ⟨isR, ⟨⟩⟩ m4g ⟨rfl, hm4g⟩; subst m4g
                  rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl⟩
              obtain ⟨Re1, Re2, _, _, hme1, hme2, _, _⟩ := khds_tcStEnv (khdInvInf_to_inv hI4)
              refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩
              dsimp only; rw [ite_eq_left cfgMs.envPNe]
              have hQI := khd_isQuotInit_cs_ok api ro (Ψ1b := Ψ1b) (kB := kB) hI4 ⟨Re2, hme2⟩
                (Q := fun _ m' => m' = m4) fun _ => rfl
              refine ⟨_, hLiftP (ex := Extern.mk "lk_env_is_quot_init" [i64] [i32])
                (by mext) hQI, ?_⟩
              rintro ⟨qi, ⟨⟩⟩ m4c hm4c; subst m4c
              by_cases hqi0 : qi ≠ 0#32
              · rw [ite_eq_left hqi0]
                refine ⟨QlnR, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnQR),
                  (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
                    lkTcFullRecEnv_core_intro hFnQR ?_⟩⟩, ?_⟩
                · change leanTcQuotReduceRecSpec (lkTcFullStepPrev Γext 0)
                    (cfgMs.rt, cfgMs.tc, t, ()) m4 QlnR (fun _ _ _ _ => False)
                  dsimp only [leanTcQuotReduceRecSpec]
                  have hGf := hLiftExt (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
                    (by mext) (by decide) (by decide)
                    (msReach_getAppFn_ok (Q := fun (f, ()) m' => m' = m4 ∧
                        LiveExprIn H4 f (.const fnNm []))
                      (khdInvInf_to_inv hI4) ht4 hRt4 fun _ _ hfl => ⟨rfl, hfn ▸ hfl⟩)
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
                    (by mext) hGf, ?_⟩
                  rintro ⟨qFn, ⟨⟩⟩ m4d ⟨hm4d, hqfL⟩; subst m4d
                  have hTg := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
                    (by mext) (by decide) (by decide)
                    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m4)
                        (msReach_to_liveHeapInv (khdInvInf_to_inv hI4)) hqfL ⟨rfl, rfl⟩))
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTg, ?_⟩
                  rintro ⟨ft, ⟨⟩⟩ m4e ⟨rfl, hm4e⟩; subst m4e
                  rw [ite_eq_right (by decide)]
                  rcases hqfL with ⟨nmp, _, hcQf, hnmQf, _, _⟩
                  have hG0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                    (by mext) (by decide) (by decide)
                    (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmp ∧ m' = m4)
                        (msReach_to_liveHeapInv (khdInvInf_to_inv hI4)) hcQf (i := 0) (by simp)
                        (by decide) ⟨rfl, rfl⟩))
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
                    (by mext) hG0, ?_⟩
                  rintro ⟨qNm, ⟨⟩⟩ m4f ⟨rfl, hm4f⟩; subst m4f
                  have hQN := hLiftExt (ex := Extern.mk "lk_tc_is_quot_name" [i64] [i32])
                    (by mext) (by decide) (by decide)
                    (khd_isQuotName_sem_ok (khdInvInf_to_inv hI4) hnmQf
                      (Q := fun (qk, ()) m' => qk ≠ 2#32 ∧ qk ≠ 3#32 ∧ m' = m4)
                      fun qk h2 h3 => ⟨fun h => hNotQ.1 (h2.mp h), fun h => hNotQ.2 (h3.mp h), rfl⟩)
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_quot_name" [i64] [i32])
                    (by mext) hQN, ?_⟩
                  rintro ⟨qk, ⟨⟩⟩ m4g ⟨hq2, hq3, hm4g⟩; subst m4g
                  rw [ite_eq_left ⟨hq2, hq3⟩]; exact ⟨rfl, rfl, rfl⟩
                · rintro ⟨okQ, hvQ, _, _, ⟨⟩⟩ m4d ⟨rfl, rfl, hm4d⟩; subst m4d
                  dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hDoInd
              · rw [ite_eq_right hqi0]; exact hDoInd
            · rintro ⟨okR, hvR, _, _, ⟨⟩⟩ m5 ⟨rfl, rfl, hm5⟩; subst m5
              dsimp only; rw [ite_eq_right (by decide), ite_eq_left rfl]; exact ⟨rfl, rfl⟩
          · rintro ⟨rawRr, ⟨⟩⟩ m5 ⟨rfl, hm5⟩; subst m5
            dsimp only [mAdoptTcOptRes]
            refine khd_rdErr (khdInvInf_to_inv hI4) fun err4 => ?_
            by_cases he4 : err4 ≠ 0#32
            · rw [ite_eq_left he4, ite_eq_right (by decide)]
              exact khds_decObj_inv (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                (khdInvInf_to_inv hI4)
                fun H5 m5 hMs5 hI5 =>
                  ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                    (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                      (by mext) (by decide) (by decide)
                      (sfMpzBoundLe_lift_asm
                        (UnivTcFullAssemblyWpBase.sfAssemblyCore_whnfRecCompiledSpecs Ψ
                          ).has_u64VecFree
                        _ _ _ _ (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok' hI5
                          (fun h => extFramed h) fun m6 hI6 =>
                            khds_dec1_inv
                              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                              (khds_recExit_inv hI6 fun m7 hI7 =>
                                ⟨H5, khd_msStep_mask_trans hmInv0 hMs4 hMs5,
                                  (fun _ => msReach_fuel_le (by omega) hI7),
                                  fun h => by cases h⟩)))),
                    fun _ _ hp => hp⟩
            · rw [ite_eq_right he4, ite_eq_left rfl]
              -- `onNone`: `lk_inc(t)` → `lk_dec(f0)` → `u64_vec_free(data)` → `dec(1)` → `recExit`!
              refine ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
                  (khd_inc_ok (extInv := extInv) extMono hPm hI4 (liveExprIn_liveObjAtH ht4)
                    (Q := fun () m5 => ∃ H5,
                      MsStep cfgMs.R_env (rcAdd1 R f0)
                        (lkHeapMaskTwoZone H4) (lkHeapMaskTwoZone H5) ∧
                      khdInvInf cfgMs rawBase extInv P_inf H5 (rcAdd1 (rcAdd1 R f0) t)
                        (UnivTcWhnfDeepWpBase.bufA A data capB)
                        (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf2 m5)
                    fun H5 m5 hMs5 hI5 => ⟨H5, hMs5, hI5⟩)), ?_⟩
              rintro ⟨⟩ m5 ⟨H5, hMs5, hI5⟩
              have hSwap : rcAdd1 (rcAdd1 R f0) t = rcAdd1 (rcAdd1 R t) f0 := by
                funext q; unfold rcAdd1; split <;> split <;> omega
              rw [hSwap] at hI5
              refine ⟨_, hLiftP (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext)
                (hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32])
                  (by mext) (by decide) (by decide)
                  (khd_dec_ok (extInv := extInv) extMono extFramed hPm hI5
                    (Q := fun _ m6 => ∃ H6,
                      MsStep cfgMs.R_env (rcAdd1 R t)
                        (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H6) ∧
                      khdInvInf cfgMs rawBase extInv P_inf H6 (rcAdd1 R t)
                        (UnivTcWhnfDeepWpBase.bufA A data capB)
                        (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf2 m6)
                    fun _ H6 m6 hMs6 hI6 => ⟨H6, hMs6, hI6⟩)), ?_⟩
              rintro _ m6 ⟨H6, hMs6, hI6⟩
              exact ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                  (by mext) (by decide) (by decide)
                  (khd_u64VecFree_ok extFramed htok' hI6 fun m7 hI7 =>
                    khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      (khd_recExit hI7 fun m8 hI8 =>
                        ⟨H6, khd_msStep_mask_trans hmInv0 hMs4
                          (khd_msStep_mask_trans_add1 (khdInvInf_to_inv hI4)
                            (msStep_weaken_add1 hMs5) (msStep_weaken_add1 hMs6)),
                          (fun h => by cases h), fun _ => ⟨rfl, kf2, by omega, hI8⟩⟩))),
                fun _ _ hp => hp⟩
  · rintro ⟨ok, r, err, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]
      exact khds_ensureErr_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
        fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hrEq, kf', hkf', hI1⟩ := hT1 rfl; subst r
      exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        (hQ t H1 m1 hMs1 (fun h => absurd h (liveExprIn_ne_zero ht))
          fun _ => ⟨rfl, kf', hkf', hI1⟩)

/-- Steps `lean__tc_is_def_eq_offset(rt, tc, t, s)` when `3 ≤ lkExprAppNumArgs tE` and
`s = .lit lS`: ALWAYS returns `(true, 2#32, 0#32)` or `(false, 0#32, ec)`! -/
theorem khd_offsetUndef_ok {Γext Ψ cfgMs rawBase extInv P_inf H R A F d kf t s tE lS m}
    {Q : Post [.bool, i32, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPm : khdPinfMono P_inf)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s (.lit lS)) (hn3 : 3 ≤ lkExprAppNumArgs tE)
    (hQ : ∀ ok rOff ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → rOff = 2#32 ∧ khdInvInf cfgMs rawBase extInv P_inf H' R A F d kf m') →
      Q (ok, rOff, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_is_def_eq_offset" [i64, i64, i64, i64] [.bool, i32, i32]
      (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnO : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnO ?_
  change leanTcIsDefEqOffsetSpec (lkTcFullStepPrev Γext 0)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqOffsetSpec]
  have hNzT : sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_zero" [i64] [i32] (t, ()) m
      (fun (r, ()) m' => r = 0#32 ∧ m' = m) (fun _ _ _ _ => False) := by
    apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hNatZ
    dsimp only [TypeChecker.EngineWpState2.lkTcIsNatZeroSpec, TypeChecker.EngineWpState.lkCps]
    cases tE with
    | app fnA argA =>
      refine liveExprIn_lkObjTagSpec (msReach_to_liveHeapInv (khdInvInf_to_inv hm)) ht ?_
      have h5 : BitVec.ofNat 32 (lkExprTag (LkExpr.app fnA argA)) = 5#32 := rfl
      dsimp only; rw [h5, ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨rfl, rfl⟩
    | _ => simp [lkExprAppNumArgs] at hn3
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_zero" [i64] [i32]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_tc_is_nat_zero" [i64] [i32]) (by mext) (by decide) (by decide)
      hNzT), ?_⟩
  rintro ⟨zt, ⟨⟩⟩ m0 ⟨rfl, hm0⟩; subst m0
  rw [ite_eq_right (by decide)]; dsimp only [leanTcOffsetBody]
  have hSuccT := hLiftExt (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64])
    (by mext) (by decide) (by decide)
    (khd_isNatSucc_app3_ok (Q := fun x m' => x.1 = 0#64 ∧ m' = m) (khdInvInf_to_inv hm) ht hn3
      ⟨rfl, rfl⟩)
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext) hSuccT, ?_⟩
  rintro ⟨rawPt, ⟨⟩⟩ m1 ⟨rfl, hm1⟩; subst m1
  dsimp only [mAdoptTcOptRes]
  refine khd_rdErr (khdInvInf_to_inv hm) fun err0 => ?_
  by_cases he0 : err0 ≠ 0#32
  · rw [ite_eq_left he0, ite_eq_right (by decide)]
    exact hQ false 0#32 err0 H m (msStep_refl _ _ _) (fun _ => khdInvInf_to_inv hm)
      (fun h => by cases h)
  · rw [ite_eq_right he0, ite_eq_left rfl]
    have hSuccS := hLiftExt (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (khd_isNatSucc_lit_ok (extInv := extInv) extMono extFramed hPm hm hs
        (Q := fun (rawPs, ()) m2 => ∃ H2,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) ∧
          khdInvInf cfgMs rawBase extInv P_inf H2
            (if rawPs = 0#64 then R else rcAdd1 R rawPs) A F d kf m2)
        fun _ H2 m2 hMs2 hI2 => ⟨H2, hMs2, hI2⟩)
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext) hSuccS, ?_⟩
    rintro ⟨rawPs, ⟨⟩⟩ m2 ⟨H2, hMs2, hI2⟩
    dsimp only [mAdoptTcOptRes]
    refine khd_rdErr (khdInvInf_to_inv hI2) fun err2 => ?_
    by_cases he2 : err2 ≠ 0#32
    · rw [ite_eq_left he2]
      by_cases hp0 : rawPs ≠ 0#64
      · rw [ite_eq_left hp0]; rw [ite_eq_right hp0] at hI2
        exact khds_decObj_inv (extInv := extInv) extMono extFramed
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (khdInvInf_to_inv hI2)
          fun H3 m3 hMs3 hI3 => khd_rdErr hI3 fun ec3 =>
            hQ false 0#32 ec3 H3 m3 (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs2 hMs3)
              (fun _ => hI3) (fun h => by cases h)
      · rw [ite_eq_right hp0]
        have hpEq : rawPs = 0#64 := Decidable.of_not_not hp0; subst hpEq
        rw [ite_eq_left rfl] at hI2
        exact hQ false 0#32 err2 H2 m2 hMs2 (fun _ => khdInvInf_to_inv hI2) (fun h => by cases h)
    · rw [ite_eq_right he2]
      by_cases hp0 : rawPs = 0#64
      · subst hp0; rw [ite_eq_left rfl] at hI2 ⊢
        exact hQ true 2#32 0#32 H2 m2 hMs2 (fun h => by cases h) fun _ => ⟨rfl, hI2⟩
      · rw [ite_eq_right hp0] at hI2 ⊢
        exact ⟨_, hLiftP (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext)
          (hLiftExt (ex := Extern.mk "lk_dec" [i64, i64] [i32]) (by mext) (by decide) (by decide)
            (khd_dec_ok (extInv := extInv) extMono extFramed hPm hI2 fun _ H3 m3 hMs3 hI3 =>
              hQ true 2#32 0#32 H3 m3 (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs2 hMs3)
                (fun h => by cases h) fun _ => ⟨rfl, hI3⟩)),
          fun _ _ hp => hp⟩

/-- Steps `lk_tc_reduce_nat(tc, e)` when `lkExprAppNumArgs eE ≠ 1 ∧ lkExprAppNumArgs eE ≠ 2`:
IMMEDIATELY returns `0#64` without modifying memory! -/
theorem khd_reduceNatNone_ok {Γext Ψ cfgMs rawBase extInv H R A F d kf e eE m} {Q : Post [i64]}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hne1 : lkExprAppNumArgs eE ≠ 1) (hne2 : lkExprAppNumArgs eE ≠ 2)
    (hQ : Q (0#64, ()) m) :
    lkTcFullRecEnv Γext 2 "lk_tc_reduce_nat" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnLk : lk_tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  have hFnLn : lean__tc_reduce_nat ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  refine lkTcFullRecEnv_whnfRem_intro hFnLk ?_
  change lkTcReduceNatSpec (lkTcFullStepPrev Γext 1) (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False)
  dsimp only [lkTcReduceNatSpec, cWrapExpOE, TypeChecker.EngineWpCore.mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt hm
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  refine ⟨fun (ok, hv, _, _, ()) m' => ok = true ∧ hv = false ∧ m' = m,
    Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnLn),
      (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
        lkTcFullRecEnv_whnfRem_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcReduceNatSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, e, ()) m _
      (fun _ _ _ _ => False)
    dsimp only [leanTcReduceNatSpec]
    have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
      (by mext) (by decide) (by decide)
      (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m ∧ n ≠ 1#64 ∧ n ≠ 2#64) hm he
        fun n hn _ _ _ => ⟨rfl,
          fun h1 => hne1 (by rw [← hn, h1]; rfl),
          fun h2 => hne2 (by rw [← hn, h2]; rfl)⟩)
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
    rintro ⟨n, ⟨⟩⟩ m' ⟨hm', h1, h2⟩; subst m'
    rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨ok, hv, _, _, ⟨⟩⟩ m' ⟨rfl, rfl, hm'⟩; subst m'
    dsimp only; rw [ite_eq_right (by decide), ite_eq_left rfl]; exact hQ

/-- Steps `lean__tc_try_unfold_proj_app(rt, tc, s)` on `s = .lit lS`: returns `(true, false, 0, 0)`.
-/
theorem khd_tryUnfoldProjNone_ok {Γext Ψ cfgMs rawBase extInv H R A F d kf s lS m}
    {Q : Post [.bool, .bool, i64, i32]}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m)
    (hs : LiveExprIn H s (.lit lS)) (hRs : RcReachMs cfgMs.R_env R H s)
    (hQ : Q (true, false, 0#64, 0#32, ()) m) :
    lkTcFullRecEnv Γext 1 "lean__tc_try_unfold_proj_app" [i64, i64, i64]
      [.bool, .bool, i64, i32] (cfgMs.rt, cfgMs.tc, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnP : lean__tc_try_unfold_proj_app ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnP ?_
  change leanTcTryUnfoldProjAppSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcTryUnfoldProjAppSpec]
  have hGf := hLiftExt (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
    (by mext) (by decide) (by decide)
    (msReach_getAppFn_ok (Q := fun (f, ()) m' => m' = m ∧ LiveExprIn H f (.lit lS)) hm hs hRs
      fun _ _ hf => ⟨rfl, hf⟩)
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) hGf, ?_⟩
  rintro ⟨f, ⟨⟩⟩ m1 ⟨hm1, hfL⟩; subst m1
  have hTg := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 9#32 ∧ m' = m)
        (msReach_to_liveHeapInv hm) hfL ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTg, ?_⟩
  rintro ⟨ft, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; subst m2
  rw [ite_eq_left (by decide)]; exact hQ

/-- Steps `lk_sf_tc_unfold_app_spine(tc, t)` in `semAt Γ1b kB` (`minFloor + 4 * stepCost ≤ kB`)
on `t` with `1 ≤ lkExprAppNumArgs tE` and head `.const fnNm []`: returns either `0#64` OR a live
`.app _ _` (`tag = 5`) while preserving `khdInvInf`! -/
theorem khd_unfoldAppSpine_isApp_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfgMs rawBase extInv P_inf H R A F d kf t tE fnNm m} {Q : Post [i64]}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 4 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPm : khdPinfMono P_inf)
    (hm : khdInvInf cfgMs rawBase extInv P_inf H R A F d kf m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfgMs.R_env R H t)
    (hn1 : 1 ≤ lkExprAppNumArgs tE) (hfn : lkExprGetAppFn tE = .const fnNm [])
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (r ≠ 0#64 → khdInvInf cfgMs rawBase extInv P_inf H' (rcAdd1 R r) A F d kf m' ∧
        ∃ fE aE, LiveExprIn H' r (.app fE aE)) →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semAt Γ1b kB "lk_sf_tc_unfold_app_spine" [i64, i64] [i64] (cfgMs.tc, t, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ' := semAt Γ1b (kB - stepCost)
  have hFnMem : lk_sf_tc_unfold_app_spine ∈ lkSfTcEngineSccMod.fns := List.mem_cons_self
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLift : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γ' ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := kB - stepCost)
        (by omega) (by omega) ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftCore : ∀ {xs m0 Q0},
      sfMpzBoundLeCompiledEnv Ψ "lk_tc_unfold_definition_core" [i64, i64] [i64] xs m0 Q0
        (fun _ _ _ _ => False) →
      Γ' "lk_tc_unfold_definition_core" [i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False) := by
    intro xs m0 Q0 h
    have hMem : lk_tc_unfold_definition_core ∈ lkSfTcEngineSccMod.fns := by
      have hInOwn : lk_tc_unfold_definition_core ∈ TypeChecker.Engine.lkTcEngineOwn_fns := by
        simp only [TypeChecker.Engine.lkTcEngineOwn_fns, List.mem_append]
        refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
        dsimp only [lkTcState_fns, lkTcStateSrc_fns]; mfn
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨lk_tc_unfold_definition_core, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
    exact api.hbmono _ (minFloor + 3 * stepCost) (kB - stepCost) (by omega) _ _ _ _ _ _ _
      (UnivV2Layer1bGlue.sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b api ro hΨM hΨLe (D := 3)
        (by omega) (by omega) hMem (by decide) (by decide) h)
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (khdInvInf_to_inv hm)
  have hR0 : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆ R0) m := by
    rcases khdInvInf_to_inv hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hmR0⟩ := hR0
  refine api.hstep Γ1b kB lk_sf_tc_unfold_app_spine hFnMem (by omega) (by omega) hkb
    (cfgMs.tc, t, ()) m Q _ (lk_sf_tc_unfold_app_spine_cCall_wp Γ' hmR0 ?_)
  have hGf := hLift (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
    (by mext) (by decide) (by decide)
    (msReach_getAppFn_ok (Q := fun (f0, ()) m' => m' = m ∧ LiveExprIn H f0 (.const fnNm []))
      (khdInvInf_to_inv hm) ht hRt fun _ _ hfl => ⟨rfl, hfn ▸ hfl⟩)
  refine ⟨_, hGf, ?_⟩
  rintro ⟨f0, ⟨⟩⟩ m0 ⟨hm0, hf0L⟩; subst m0
  -- Step 2: `lk_tc_unfold_definition_core(tc, f0)` where `f0 = .const fnNm []` (`us = 1#64`)!
  have hUCore : sfMpzBoundLeCompiledEnv Ψ "lk_tc_unfold_definition_core" [i64, i64] [i64]
      (cfgMs.tc, f0, ()) m
      (fun (f, ()) m1 => ∃ H1,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
        khdInvInf cfgMs rawBase extInv P_inf H1 (if f = 0#64 then R else rcAdd1 R f) A F d kf m1 ∧
        (f ≠ 0#64 → ∃ fE, LiveExprIn H1 f fE)) (fun _ _ _ _ => False) := by
    apply sfMpzBoundLe_lift_extra (by mem_extra_idx_ds 37)
    dsimp only [UnivMpzBoundLeEnv.sfMsUnfoldCoreLe2Spec,
      UnivTcCicEnvWpMaps.lkTcUnfoldCoreLiveSpec, TypeChecker.EngineWpState.lkCps]
    have hinv := msReach_to_liveHeapInv (khdInvInf_to_inv hm)
    refine liveExprIn_lkObjTagSpec hinv hf0L ?_; dsimp only
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const fnNm [])) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide)]
    refine msReach_isDelta_spec (khdInvInf_to_inv hm) hf0L fun ci hci => ?_; dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      exact ⟨H, msStep_refl _ _ _, (by rw [ite_eq_left rfl]; exact hm), fun h => absurd rfl h⟩
    · rw [ite_eq_right hci0]
      obtain ⟨dv, _, _, hciL, hRci, _⟩ := hci hci0
      have hStP : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆
          cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R0) m := by
        rcases khdInvInf_to_inv hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
        unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rs, hRs⟩ := hStP
      refine ⟨cfgMs.st, cfgMs.rt, cfgMs.pool, Rs, hRs, ?_⟩
      rcases hf0L with ⟨_, lsp, hcF, _, hls, _⟩
      have hlsp1 : lsp = 1#64 := hls; subst hlsp1
      refine liveCtor_ctorGetSpec hinv hcF (i := 1) (by simp) (by decide) ?_
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ite_eq_right (by decide)]
      rcases hciL with ⟨dvp, hcCi, ⟨_, valp, _, _, hcDv, _, hval, _⟩⟩
      obtain ⟨hdrCi, _, hTagCi, _, _, hmCi⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcCi
      obtain ⟨_, _, _, _, _, hmDv⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcDv
      rw [array64_cons, array64_nil] at hmCi
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dvp + 8#64 + 8 = dvp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmDv
      have hTag1 : hdrCi.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hTagCi)
      refine ⟨hcCi.2.1, hdrCi, _, by fperm hmCi, ?_⟩
      rw [ite_eq_left (Or.inl hTag1)]
      refine ⟨dvp, valp, _, _, by fperm hmCi, by fperm hmDv, ?_⟩
      dsimp only [TypeChecker.EngineWpState.lkCps]
      have hRval : RcReachMs cfgMs.R_env R H valp :=
        UnivTcTotalTermBase.rcReachMs_child_ctor
          (UnivTcTotalTermBase.rcReachMs_child_ctor hRci hcCi (by simp)) hcDv (by simp)
      -- Direct `lkIncSpec` preserving `khdInvInf`:
      rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
        nodes, hC0, hP0, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
        hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
        hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩
      let R_loc := fun q => UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q
      let R_tot := fun q => R_loc q + UnivTcWhnfDeepWpBase.rcFull cfgMs.R_env R q
      have hRc0 : UnivAlgNatRecWpBase.LkAlgHeapInvLe cfgMs.M H_real R_tot :=
        ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
      have hpayWf0 := khd_twoZoneExt_payWf hmem
      have hxR : LkLiveObjAtH H_real valp :=
        (liveExprIn_liveObjAtH hval).elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
          Or.inr (Or.inr ⟨o, hSub.1 valp o ho⟩)
      refine UnivMpzBoundLeCoreOps.lkAlgLe_inc hRc0 hxR hmem fun m1 hle hRc' hm1' => ?_
      have hext := UnivTcDefEqDeltaWpRc.lkHeapExt_of_incAtN H_real valp
      have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN valp 1)
          (UnivTcWhnfDeepWpBase.rcSupp (UnivTcWhnfDeepWpBase.rcAdd1 R_tot valp)) := by
        have hB0 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf0 hmpzLe
          (liveExprIn_liveObjAtH hval)
        refine ⟨hB0.1, fun p o a s d ls c hr hp hpay => hB0.2 p o a s d ls c ?_ hp hpay⟩
        refine UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => ?_) p hr
        by_cases hqx : q = valp
        · exact Or.inr hqx
        · left; dsimp only [UnivTcWhnfDeepWpBase.rcSupp, UnivTcWhnfDeepWpBase.rcAdd1] at hq ⊢
          simp only [hqx, ↓reduceIte] at hq; omega
      have hEq := khd_rcAdd1_eq R_loc cfgMs.R_env R valp
      let H1 := lkHeapUnionReach H (H_real.incAtN valp 1)
        (UnivTcWhnfDeepWpBase.rcSupp (UnivTcWhnfDeepWpBase.rcAdd1 R_tot valp))
      have hSub' := lkHeapUnionReach_strictSub hSub hnd hRc'.1 hext.1 hB'
      have hMs1 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) :=
        msStep_mask (msStep_of_heapExt (lkHeapUnionReach_ext hSub hext))
      exact ⟨H1, hMs1,
        by rw [ite_eq_right (liveExprIn_ne_zero hval)]
           exact khd_repack_sameCs (extInv := extInv) extMono hPm hC0 hP0 hmF hAF hFr hmExt hmEnv
             hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng
             hngIdx hle.to_on (hEq.symm ▸ hRc') (hEq.symm ▸ hSub') hm1',
        fun _ => ⟨dv.value, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1
          (rcReachMs_mask_iff.mpr hRval) (liveExprIn_mask_iff.mpr hval))⟩⟩
  refine ⟨_, hLiftCore hUCore, ?_⟩
  rintro ⟨f, ⟨⟩⟩ m1 ⟨H1, hMs1, hI1, hf1⟩
  dsimp only
  by_cases hf0 : f = 0#64
  · subst hf0; rw [ite_eq_left rfl] at hI1 ⊢
    exact hQ 0#64 H1 m1 hMs1 (fun _ => khdInvInf_to_inv hI1) (fun h => absurd rfl h)
  · rw [ite_eq_right hf0] at hI1 ⊢
    obtain ⟨fE, hfL1⟩ := hf1 hf0
    have ht1 : LiveExprIn H1 t tE :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRt)
        (liveExprIn_mask_iff.mpr ht))
    have hRt1_R : RcReachMs cfgMs.R_env R H1 t :=
      rcReachMs_mask_iff.mp (UnivTcTotalTermBase.rcReachMs_step
        (khd_msReach_live_mask (khdInvInf_to_inv hm)).1
        (khd_msReach_live_mask (khdInvInf_to_inv hm)).2 hMs1 (rcReachMs_mask_iff.mpr hRt))
    have htIsApp : ∃ fa aa, tE = .app fa aa := by
      cases tE with | app fa aa => exact ⟨fa, aa, rfl⟩ | _ => simp [lkExprAppNumArgs] at hn1
    have hNum := hLift (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
      (by mext) (by decide) (by decide)
      (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m1 ∧
          n.toNat = lkExprAppNumArgs tE ∧ n ≠ 0#64)
        (khdInvInf_to_inv hI1) ht1 fun _ hn _ _ hne => ⟨rfl, hn, hne.mpr htIsApp⟩)
    refine ⟨_, hNum, ?_⟩
    rintro ⟨n, ⟨⟩⟩ m1b ⟨hm1b, hnEq, hnNe0⟩; subst m1b
    rw [ite_eq_right hnNe0]
    have hAlloc := hLift (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (khd_u64VecAlloc_ok hI1 hnNe0 (Q := fun (raw, ()) m2 =>
        (raw = 0#64 ∧ khdInvInf cfgMs rawBase extInv P_inf H1 (rcAdd1 R f) A F d kf m2) ∨
        (∃ capB ptrs, raw ≠ 0#64 ∧ ptrs.length = n.toNat ∧ n.toNat ≤ 0x01000000 ∧
          UnivTcWhnfDeepWpBase.BufTok A raw capB ptrs ∧
          khdInvInf cfgMs rawBase extInv P_inf H1 (rcAdd1 R f)
            (UnivTcWhnfDeepWpBase.bufA A raw capB)
            (UnivTcWhnfDeepWpBase.bufF raw capB ptrs F) d kf m2)) fun _ _ h => h)
    refine ⟨_, hAlloc, ?_⟩
    rintro ⟨data, ⟨⟩⟩ m2 (⟨rfl, hI2⟩ | ⟨capB, old, hd0, holdL, hnLe, htok, hI2⟩)
    · dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨_, hLift (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
        (by mext) (by decide) (by decide)
        (khd_setErr_ok hI2 (by decide) fun m3 hI3 =>
          ⟨_, hLift (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
            (by mext) (by decide) (by decide)
            (khd_u64VecFree_ok (data := 0#64) (capB := 0) (ptrs := []) extFramed
              (fun h => absurd rfl h) (by simpa [UnivTcWhnfDeepWpBase.bufA,
                UnivTcWhnfDeepWpBase.bufF] using hI3)
              fun m4 hI4 => khds_decObj_inv (extInv := extInv) extMono extFramed hLift
                (khdInvInf_to_inv hI4)
                fun H5 m5 hMs5 hI5 =>
                  hQ 0#64 H5 m5 (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs1 hMs5)
                    (fun _ => hI5) (fun h => absurd rfl h)),
            fun _ _ hp => hp⟩),
        fun _ _ hp => hp⟩
    · dsimp only; rw [ite_eq_right hd0]
      have hFill := hLift (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
        (by mext) (by decide) (by decide)
        (khd_u64VecFill_exact_ok (R_src := R) true hI2 ht1 hRt1_R hd0 holdL hnEq hnLe
          (Q := fun (hd, ()) m3 => ∃ ptrs, ptrs.length = n.toNat ∧ hd ≠ 0#64 ∧
            (∀ p ∈ ptrs, ∃ aE, LiveExprIn H1 p aE ∧ RcReachMs cfgMs.R_env R H1 p) ∧
            khdInvInf cfgMs rawBase extInv P_inf H1 (rcAdd1 R f)
              (UnivTcWhnfDeepWpBase.bufA A data capB)
              (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf m3)
          fun hd ptrs m3 hpl hhd _ hall hI3 => ⟨ptrs, hpl, liveExprIn_ne_zero hhd, hall, hI3⟩)
      refine ⟨_, hFill, ?_⟩
      rintro ⟨hd, ⟨⟩⟩ m3 ⟨ptrs, hpl, hhdNe, hptrs1, hI3⟩
      have htok' : UnivTcWhnfDeepWpBase.BufTok A data capB ptrs := fun h => by
        obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by rw [hpl, ← holdL]; exact h3, h4⟩
      dsimp only; rw [ite_eq_right hhdNe]
      have hApp := hLift (ex := Extern.mk "lk_apply_rev_args" [i64, i64, i64, i64] [i64])
        (by mext) (by decide) (by decide)
        (khd_applyRevArgs_pos_isApp_ok (extInv := extInv) extMono extFramed hPm hI3 hd0
          (by rw [hpl]; exact hnLe) hfL1 hptrs1 (by rw [hnEq]; exact hn1)
          (by rw [hpl]; exact Nat.le_refl _)
          (Q := fun (out, ()) m4 => ∃ H4,
            MsStep cfgMs.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H4) ∧
            khdInvInf cfgMs rawBase extInv P_inf H4 (if out = 0#64 then R else rcAdd1 R out)
              (UnivTcWhnfDeepWpBase.bufA A data capB)
              (UnivTcWhnfDeepWpBase.bufF data capB ptrs F) d kf m4 ∧
            (out ≠ 0#64 → ∃ fE aE, LiveExprIn H4 out (.app fE aE)))
          fun _ H4 m4 hMs4 hI4 hout => ⟨H4, hMs4, hI4, hout⟩)
      refine ⟨_, hApp, ?_⟩
      rintro ⟨out, ⟨⟩⟩ m4 ⟨H4, hMs4, hI4, hout⟩
      dsimp only
      by_cases ho0 : out = 0#64
      · subst ho0; rw [ite_eq_left rfl] at hI4 ⊢
        exact ⟨_, hLift (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
          (by mext) (by decide) (by decide)
          (khd_setErr_ok hI4 (by decide) fun m5 hI5 =>
            ⟨_, hLift (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
              (by mext) (by decide) (by decide)
              (khd_u64VecFree_ok extFramed htok' hI5 fun m6 hI6 =>
                khds_dec1_inv hLift (hQ 0#64 H4 m6
                  (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs1 hMs4)
                  (fun _ => khdInvInf_to_inv hI6) (fun h => absurd rfl h))),
              fun _ _ hp => hp⟩),
          fun _ _ hp => hp⟩
      · rw [ite_eq_right ho0] at hI4 ⊢
        exact ⟨_, hLift (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
          (by mext) (by decide) (by decide)
          (khd_u64VecFree_ok extFramed htok' hI4 fun m5 hI5 =>
            khds_dec1_inv hLift (hQ out H4 m5
              (khd_msStep_mask_trans (khdInvInf_to_inv hm) hMs1 hMs4)
              (fun h => absurd h ho0) fun _ => ⟨hI5, hout ho0⟩)),
          fun _ _ hp => hp⟩

end

#assert_std3 khd_leanWhnfCoreEasy_ok
#assert_std3 khd_whnfCoreEasy_ok
#assert_std3 khd_whnfCoreAppFail1_ok
#assert_std3 khd_whnfCoreAppDefn_ok
#assert_std3 khd_offsetUndef_ok
#assert_std3 khd_reduceNatNone_ok
#assert_std3 khd_tryUnfoldProjNone_ok
#assert_std3 khd_unfoldAppSpine_isApp_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqSteps
