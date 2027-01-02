/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcApps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqInfer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqOps
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 8:
  `AkfTcInv` App-`whnf_core`, `evalNativeBinRc` Spine Unfold & 5-λ Beta Reduction
  (`SingleFile/UnivV2ArbCircuitDeclHooksHitCore`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves the `AkfTcInv`-preserving WHNF, unfold-spine, 5-λ beta-reduction, and lit/app offset
building blocks needed by Call 5 (`lk_tc_is_def_eq(valTy, thmType)`) at **unrestricted `kf`**
(including the real `lk_sf_v2_check_decl_hooks` fuel `kf = 128`):
1. `akf_inst_ok`, `akf_applyRevArgs_zero_ok`, `akf_applyRevArgs_spine_ok`,
2. `akf_offsetUndef_litApp_ok`: `lean__tc_is_def_eq_offset(.lit (.natVal n), app3)` → `2#32`,
3. `akf_unfoldAppSpine_evalNb_ok`: `lk_sf_tc_unfold_app_spine` on `(akfCallExpr progNat fuelNat
    workCap)` → 5-arg app
   headed by `kwPinEvalNbVal stubRet`,
4. `akf_whnfCore_appNonRec_ok`: `lk_tc_whnf_core` on any non-recursor `.const`-headed app
   (both `evalNativeBinRc` and `Eq.{1}`, both `cp = 1` and `cp = 0`),
5. `akf_whnfCore_evalNbBeta_ok`: `lk_tc_whnf_core` beta-reduces the 5-λ `kwPinEvalNbVal stubRet` app
   in one step to `.lit (.natVal stubRet)` at unrestricted `kf`!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksHitCore leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksHitCore

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.State
  TypeChecker.Recursor TypeChecker.Engine
open TypeChecker.EngineProofs (lkTypeCheckerMem)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open TypeChecker.EngineWpCore
  (lkTcWhnfCoreSpec leanTcWhnfCoreSpec leanTcIsDefEqOffsetSpec leanTcOffsetBody
   lkTcReduceRecursorSpec leanTcReduceRecursorSpec leanTcQuotReduceRecSpec
   cWrapExpE cWrapExpOE mAdoptExpr mAdoptTcOptRes mTcRt)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open TypeChecker.EngineWpWhnf
  (lkTcWhnfRemFns leanTcWhnfCoreCachedSpec leanTcWhnfCoreAfterEasy leanTcWhnfCoreDisp
   leanTcWhnfCoreApp whnfCollectAppRevArgs leanTcWhnfAppAfterVec leanTcWhnfSameCont
   leanTcWhnfBetaLoop leanTcWhnfBetaCont leanTcWhnfCoreCacheStore)
open TypeChecker.EngineWpRecursor
  (lkTcRecursorRemFns leanTcInductiveReduceRecSpec recTcFindCinfo recIndAfterRecInfo)
open TypeChecker.EngineWpFullRec
  (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv lkTcFullRecBelow_iff lkTcFullStepPrev
   lkTcFullRecEnv_core_intro lkTcFullRecEnv_whnfRem_intro lkTcFullRecEnv_recRem_intro
   lkTcFullRecMod_mem_core lkTcFullRecMod_mem_whnfRem lkTcFullRecMod_mem_recRem)
open TypeChecker.EngineWpState (SpecMono lkTcU64VecFreeSpec)
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivTcCicEnvWpMaps (lkApplyRevArgsLiveLoop)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_unpack_mh)
open UnivTcCicEnvWpFreshRc (lkExprLitData_eq_data)
open UnivAlgExprWpBase (rcAddList)
open UnivMpzBoundLeStrLit2 (lkTwoZoneExt_liveLit_to_hashAt_le)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn
  BufTok bufA bufF u64VecMem array64_frame_rd64)
open UnivAlgExprWpInstCore (LkExprListLiveBvr lkExprMaxSubMDataDepth lkListMaxMDataDepth)
open UnivTcWhnfDeepWpInstBase (allocMapUnion lkEnvLiveMemCov_to_liveMem)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec
  liveCtor_ctorGetSpec lkExprTag)
open UnivTcMemSafeLowerBase (sfMs_has_applyRevArgs)
open UnivTcTotalTermBase (SfTcMemSafeCfg MsStep msStep_refl msStep_weaken_add1
  RcReachMs lkExprGetAppFn liveExprIn_msStep liveExprIn_ne_zero)
open UnivTcTotalTermEnv (msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe lkAlgHeapInvLe_of_freshMpzStep)
open UnivAlgNatRecWpMpzAdd (lkAlg_natSub_twoZoneExt)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv sfAssemblyCore_whnfRecCompiledSpecs)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivMpzBoundLeBase
open UnivMpzBoundLeNats (LkExprNatsBound liveExprIn_to_natsBound liveNatIn_to_natsBound
  liveExprIn_natsBound_mpzOnReach lkHeapMpzBoundWfOnReach_rcAdd1)
open UnivMpzBoundLeReach
open UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_exprMkApp_step lkAlgLe_insert_fresh_steal)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeInstCore (lkExprInstantiateLeSpec)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLe_lift_totalTerm sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (liveExprIn_of_strictSub)
open UnivMpzBoundLePart3a (msReach_getAppFn_ok msReach_getAppNumArgs_ok)
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_quot_init)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivTcBudgetStepMemSafeBase (lk_sf_tc_unfold_app_spine_cCall_wp)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b
  sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b)
open UnivV2PinDynSem (kwPinEvalNbVal lkSfEnvPassesPins
  lkSfPinMatchesInfo)
open UnivV2LiveKissatHitDefEqBase
  (khd_msStep_mask_trans khd_msStep_mask_trans_add1 khd_msReach_live_mask khd_rdErr
   khd_twoZoneExt_payWf khd_rcAdd1_eq)
open UnivV2LiveKissatHitDefEqOps (khd_envFind_ok khd_isNatSucc_app3_ok)
open UnivV2LiveKissatHitDefEqInfer
  (khds_tcStPool khds_tcStRt khds_tcStEnv khds_recExit_inv khds_decObj_inv khds_dec1_inv)
open UnivV2LiveKissatFileCache (kfc_strictSub_msStep kfc_mpzOnReach_mono_roots)
open UnivV2LiveKissatFileOps (kf_dec1_ok)
open UnivV2LiveKissatFileTcDefEq (kf_rcReachMs_step)
open UnivV2ArbCircuitKissatPin (kwPinSpecsArb)
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open UnivV2ArbCircuitDeclHooksOps
open UnivV2ArbCircuitDeclHooksTcCore
open UnivV2ArbCircuitDeclHooksTcCheck
open UnivV2ArbCircuitDeclHooksTcDefEq
open UnivV2ArbCircuitDeclHooksTcApps
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_dhc" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

private theorem dhc_msStep_mask_trans_sub {cfg rawBase extInv H0 H1 H2 R R' A F d k m0}
    (hm0 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H0 R' A F d k m0)
    (hsub : ∀ q, rcSupp (rcFull cfg.R_env R) q → rcSupp (rcFull cfg.R_env R') q)
    (h01 : MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h12 : MsStep cfg.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  let ⟨hnd, hL⟩ := khd_msReach_live_mask hm0
  UnivTcTotalTermBase.msStep_trans hnd (fun q hq => hL q (hsub q hq)) h01 h12

private theorem dhc_array64_dom_eq :
    ∀ {base : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
      array64 base xs m1 → array64 base xs m2 → ∀ p, p ∈ m1 ↔ p ∈ m2
  | _, [], _, _, h1, h2, _ => by
    simp only [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]
  | base, _ :: xs, _, _, h1, h2, p => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hEqA : a1 = a2 := ha1.symm.trans ha2
    subst hEqA
    exact Std.ExtHashMap.mem_union_iff.trans
      ((or_congr Iff.rfl (dhc_array64_dom_eq hb1 hb2 p)).trans Std.ExtHashMap.mem_union_iff.symm)

private theorem dhc_array64_det :
    ∀ {base : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64},
      array64 base xs m1 → array64 base xs m2 → m1 = m2
  | _, [], _, _, h1, h2 => by simp only [array64_nil] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]
  | base, _ :: xs, _, _, h1, h2 => by
    simp only [array64_cons] at h1 h2
    obtain ⟨a1, b1, rfl, _, ha1, hb1⟩ := sep_iff.mp h1
    obtain ⟨a2, b2, rfl, _, ha2, hb2⟩ := sep_iff.mp h2
    have hEqA : a1 = a2 := ha1.symm.trans ha2
    rw [hEqA, dhc_array64_det hb1 hb2]

private theorem dhc_maxSubMData_le_M {H : LkHeapMap} {M : Nat}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → lkExprMaxSubMDataDepth e ≤ M := by
  intro p e; induction e generalizing p with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _; exact Nat.zero_le _
  | app f a ihf iha =>
    rintro ⟨fp, ap, _, hf, ha⟩
    exact Nat.max_le.mpr ⟨ihf hf, iha ha⟩
  | lam _ d b _ ihd ihb | forallE _ d b _ ihd ihb =>
    rintro ⟨_, dp, bp, _, _, hd, hb⟩
    exact Nat.max_le.mpr ⟨ihd hd, ihb hb⟩
  | letE _ t v b _ iht ihv ihb =>
    rintro ⟨_, tp, vp, bp, _, _, ht, hv, hb⟩
    exact Nat.max_le.mpr ⟨iht ht, Nat.max_le.mpr ⟨ihv hv, ihb hb⟩⟩
  | mdata md b ih =>
    intro h; rcases h with ⟨mp, bp, hc, hmp, hb⟩
    exact Nat.max_le.mpr ⟨hmd p (.mdata md b) ⟨mp, bp, hc, hmp, hb⟩, ih hb⟩
  | proj _ _ b ih =>
    rintro ⟨_, _, bp, _, _, _, hb⟩; exact ih hb

/-! ## 1. `lk_expr_instantiate`, `lk_apply_rev_args`, & `lit/app` Offset over `AkfTcInv` -/

public section

/-- `lk_expr_instantiate(rt, e, cnt, data)` over `AkfTcInv` (`rev = false`, index `21`). -/
theorem akf_inst_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k e eE
    data capB ptrs argEs cnt m} {Q : Post [i64]}
    (hM0 : cfg.M = 0)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hd0 : data ≠ 0#64) (hplen : ptrs.length ≤ 0x01000000)
    (he : LiveExprIn H e eE) (hzip : LkExprListLiveBvr H argEs ptrs)
    (hcnt : cnt.toNat = ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 argEs false)) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_instantiate" [i64, i64, i64, i64] [i64]
      (cfg.rt, e, cnt, data, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprInstantiateLeSpec) (by mem_extra_idx_dhc 21)
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ext := allocMapUnion A_base (bufA A data capB)
  have hSt : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hFrAll := msReachEx_extFramed (dyn := dyn) (ngPfx := ngPfx) (ngIdx := ngIdx)
    hRaw (extFramed hmExt) hcsWf hFr
  rw [bufF, ite_eq_right hd0] at hmF
  obtain ⟨mV, mB0, huF, hdF, hmV, hmB0⟩ := sep_iff.mp hmF
  unfold u64VecMem at hmV
  obtain ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩ := sep_iff.mp hmV
  let Frest : Mem 64 → Prop :=
    Eq mTail ⋆ Eq mB0 ⋆
    (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt)
  have hmF3 : (array64 data ptrs ⋆ Eq mTail ⋆ Eq mB0) mF := by
    have h1 := sep_iff.mpr ⟨mV, mB0, huF, hdF, sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, rfl⟩, rfl⟩
    fperm h1
  have hmSplit : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆
      array64 data ptrs ⋆ Frest) m := by
    have h0 := sep_mono (P := Eq mF) (fun _ h => h ▸ hmF3) (by
      dsimp only [ext, A_base]; fperm hmem :
      (Eq mF ⋆ (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt))) m)
    dsimp only [Frest]; fperm h0
  have hFrSplit : LkExtFramed ext (array64 data ptrs ⋆ Frest) := by
    intro q c hq mx hmx
    have hdomA : ∀ m1, array64 data ptrs m1 → ∀ p, p ∈ m1 ↔ p ∈ mArr := fun m1 hm1 p =>
      dhc_array64_dom_eq hm1 hmArr p
    obtain ⟨mA1, mR1, rfl, hd1', hmA1, hmR1⟩ := sep_iff.mp hmx
    obtain ⟨mT1, mR2, rfl, hd2', hmT1, hmR2⟩ := sep_iff.mp (by
      dsimp only [Frest] at hmR1; fperm hmR1 :
      (Eq mTail ⋆ (Eq mB0 ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt))) mR1)
    obtain ⟨mB1, mR3, rfl, hd3', hmB1, hmR3⟩ := sep_iff.mp hmR2
    have hT1 : mT1 = mTail := hmT1.symm; subst hT1
    have hB1 : mB1 = mB0 := hmB1.symm; subst hB1
    have hF1 : mV ∪ mB1 = mF := huF
    have hV1 : mArr ∪ mT1 = mV := huV
    have hd1 : mA1 ∩ (mT1 ∪ (mB1 ∪ mR3)) = ∅ := hd1'
    have hd2 : mT1 ∩ (mB1 ∪ mR3) = ∅ := hd2'
    have hd3 : mB1 ∩ mR3 = ∅ := hd3'
    have hmemF : q ∈ (mA1 ∪ (mT1 ∪ mB1)) ∪ mR3 → q ∈ mA1 ∪ (mT1 ∪ (mB1 ∪ mR3)) := by
      simp [Std.ExtHashMap.mem_union_iff, or_assoc]
    apply hmemF
    have hmemEq : ∀ p, p ∈ (mA1 ∪ (mT1 ∪ mB1)) ↔ p ∈ mF := fun p => by
      rw [← hF1, ← hV1]; simp only [Std.ExtHashMap.mem_union_iff, hdomA mA1 hmA1 p, or_assoc]
    have hmFake : (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
        (mF ∪ mR3) := by
      have hdFake : mF ∩ mR3 = ∅ := by
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
        intro p hp; rw [Std.ExtHashMap.mem_inter_iff] at hp
        have hp' := (hmemEq p).mpr hp.1
        rw [Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff] at hp'
        rcases hp' with h1 | h2 | h3
        · have : p ∈ mA1 ∩ (mT1 ∪ (mB1 ∪ mR3)) := Std.ExtHashMap.mem_inter_iff.mpr
            ⟨h1, Std.ExtHashMap.mem_union_iff.mpr (Or.inr (Std.ExtHashMap.mem_union_iff.mpr
              (Or.inr hp.2)))⟩
          rw [hd1] at this; simp at this
        · have : p ∈ mT1 ∩ (mB1 ∪ mR3) := Std.ExtHashMap.mem_inter_iff.mpr
            ⟨h2, Std.ExtHashMap.mem_union_iff.mpr (Or.inr hp.2)⟩
          rw [hd2] at this; simp at this
        · have : p ∈ mB1 ∩ mR3 := Std.ExtHashMap.mem_inter_iff.mpr ⟨h3, hp.2⟩
          rw [hd3] at this; simp at this
      have h0 := sep_iff.mpr ⟨mF, mR3, rfl, hdFake, rfl, hmR3⟩; fperm h0
    have hqIn := hFrAll q c hq _ hmFake
    rw [Std.ExtHashMap.mem_union_iff] at hqIn ⊢
    exact hqIn.imp (hmemEq q).mpr id
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have heR := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have heNb := liveExprIn_to_natsBound hSub.2.1 he
  have hzipHelp : ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps →
      es.length = ps.length ∧ LkExprListLiveBvr H_real es ps ∧
      (∀ a ∈ es, LkExprNatsBound a) ∧
      (∀ a ∈ es, ∃ p, LiveExprIn H_real p a) := by
    intro es; induction es with
    | nil =>
      intro ps h; cases ps with
      | nil => exact ⟨rfl, trivial, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      | cons _ _ => exact False.elim h
    | cons x xt ih =>
      intro ps h; cases ps with
      | nil => exact False.elim h
      | cons p pt =>
        dsimp only [LkExprListLiveBvr] at h ⊢
        obtain ⟨hx, htl⟩ := h
        obtain ⟨hl, hr, hnb, hliv⟩ := ih htl
        have hxR := liveExprIn_mono (lkHeapStrictSub_le hSub) hx
        refine ⟨by simp [hl], ⟨hxR, hr⟩, fun a ha => ?_, fun a ha => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | hm'
          · exact liveExprIn_to_natsBound hSub.2.1 hx
          · exact hnb a hm'
        · rcases List.mem_cons.mp ha with rfl | hm'
          · exact ⟨p, hxR⟩
          · exact hliv a hm'
  obtain ⟨hzipLen, hzipR, hargNb, hargLive⟩ := hzipHelp hzip
  have hMdBound : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth argEs ≤ cfg.M := by
    have h1 := dhc_maxSubMData_le_M (fun _ _ h => (hmd _ _ h).1) heR
    have h2 : ∀ es : List LkExpr, (∀ a ∈ es, ∃ p, LiveExprIn H_real p a) →
        lkListMaxMDataDepth es ≤ cfg.M := by
      intro es; induction es with
      | nil => intro _; exact Nat.zero_le _
      | cons x xt ih =>
        intro hall
        have ⟨p, hp⟩ := hall x List.mem_cons_self
        have hx := (hmd _ _ hp).1
        have htl := ih fun a ha => hall a (List.mem_cons_of_mem _ ha)
        simp only [lkListMaxMDataDepth]; exact Nat.max_le.mpr ⟨hx, htl⟩
    have h2e := h2 argEs hargLive; omega
  refine ⟨cfg.M, cfg.M, H_real, R_tot0, ext, eE, argEs, ptrs, Frest, Nat.le_refl _,
    hMdBound, hFrSplit, hSt, heR, hzipR, hzipLen.trans hcnt.symm, by omega, hmSplit,
    fun r H' m' hle hSt' hm' hres => ?_⟩
  have hBbase := lkHeapMpzBoundWfOnReach_of_leOn hSt'.1 hnd hLive hB0
    (fun _ h => h) hle.to_on hSt'.2.2.2.2.1
  have hB' : LkHeapMpzBoundWfOnReach H'
      (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; exact hBbase
    · rw [ite_eq_right hr0]
      have hnb := UnivMpzBoundLePart3b.lkExprNatsBound_instantiatePure_live heNb hargNb (hres hr0)
      exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase
        (liveExprIn_natsBound_mpzOnReach hSt'.1 hSt'.2.2.2.2.1 (hres hr0)
          (hSt'.2.2.1 r _ (hres hr0)).2 hnb)
  have hEqR : (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) =
      fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q := by
    by_cases hr0 : r = 0#64
    · simp only [hr0, ↓reduceIte, R_tot0]
    · simp only [hr0, ↓reduceIte]; exact khd_rcAdd1_eq R_loc cfg.R_env R r
  let H'_sub := lkHeapReachPart H'
    (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H H'_sub :=
    kfc_strictSub_msStep hSub hle.to_on
      (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega)
      (fun q hq => by
        by_cases hr0 : r = 0#64
        · simp only [hr0, ↓reduceIte, rcSupp, R_tot0]; dsimp only [rcSupp] at hq; omega
        · simp only [hr0, ↓reduceIte, rcSupp, rcAdd1, R_tot0]; dsimp only [rcSupp] at hq
          split <;> omega)
  have hmBack : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m' := by
    obtain ⟨mT, mRest, hu1, hd1', hmT, hmRest⟩ := sep_iff.mp (by
      dsimp only [Frest] at hm'; fperm hm' :
      ((array64 data ptrs ⋆ (Eq mTail ⋆ Eq mB0)) ⋆
       (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt))) m')
    obtain ⟨mA1, mTB, hu2, hd2', hmA1, hmTB⟩ := sep_iff.mp hmT
    obtain ⟨mT1, mB1, hu3, hd3', hmT1, hmB1⟩ := sep_iff.mp hmTB
    have hT1 : mT1 = mTail := hmT1.symm; subst hT1
    have hB1 : mB1 = mB0 := hmB1.symm; subst hB1
    have hEqA : mA1 = mArr := dhc_array64_det hmA1 hmArr; subst hEqA
    have hEqF : mT = mF := by
      have h1 : mV ∪ mB1 = mF := huF
      have h2 : mA1 ∪ mT1 = mV := huV
      have h3 : mA1 ∪ mTB = mT := hu2
      have h4 : mT1 ∪ mB1 = mTB := hu3
      rw [← h1, ← h2, ← h3, ← h4]
      apply Std.ExtHashMap.ext_getElem?; intro p
      simp only [Std.ExtHashMap.getElem?_union]
      cases mA1[p]? <;> cases mT1[p]? <;> cases mB1[p]? <;> rfl
    subst hEqF
    have h0 := sep_iff.mpr ⟨mT, mRest, hu1, hd1', rfl, hmRest⟩; fperm h0
  exact hQ r H'_sub m' (msStep_mask hst')
    (akf_repack_sameCs_direct extMono hC (by
        rw [bufF, ite_eq_right hd0]; exact sep_iff.mpr
          ⟨mV, mB0, huF, hdF,
            by unfold u64VecMem; exact sep_iff.mpr ⟨mArr, mTail, huV, hdV, hmArr, hmTail⟩, hmB0⟩)
      hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0
      hlen hch hlp hng hngIdx hle.to_on (hEqR ▸ hSt') (hEqR ▸ hSub') hmBack)
    fun hr0 => liveExprIn_of_strictSub hSub'
      (TwoZoneReach.root (by
        rw [ite_eq_right hr0]; dsimp only [rcSupp, rcAdd1]; rw [ite_eq_left rfl]; omega)) (hres hr0)

/-- `lk_apply_rev_args(rt, fn, data, 0#64)` is a 0-step identity returning `fn`! -/
theorem akf_applyRevArgs_zero_ok {cfg : SfTcMemSafeCfg} {Ψ fn data m} {Q : Post [i64]}
    (hQ : Q (fn, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_applyRevArgs Ψ)
  exact ⟨by decide, hQ⟩

/-- `lk_apply_rev_args(rt, fn, data, cnt)` over `AkfTcInv` when `fnE` is non-app (`lkExprGetAppFn
    fnE
= fnE`, `lkExprAppNumArgs fnE = 0`): returns `out` with `LiveExprIn H' out outE`,
`lkExprGetAppFn outE = fnE`, AND `lkExprAppNumArgs outE = cnt.toNat`! -/
theorem akf_applyRevArgs_spine_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R
    A F d k fn fnE
    data capB ptrs cnt m} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H (rcAdd1 R fn)
      (bufA A data capB) (bufF data capB ptrs F) d k m)
    (hd0 : data ≠ 0#64) (hplen : ptrs.length ≤ 0x01000000)
    (hfn : LiveExprIn H fn fnE) (hfnHead : lkExprGetAppFn fnE = fnE)
    (hfnN0 : lkExprAppNumArgs fnE = 0)
    (hptrs : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H p aE ∧ RcReachMs cfg.R_env R H p)
    (hcnt : cnt.toNat ≤ ptrs.length)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        (bufA A data capB) (bufF data capB ptrs F) d k m' →
      (r ≠ 0#64 → ∃ outE, LiveExprIn H' r outE ∧ lkExprGetAppFn outE = fnE ∧
        lkExprAppNumArgs outE = cnt.toNat) → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_apply_rev_args" [i64, i64, i64, i64] [i64]
      (cfg.rt, fn, data, cnt, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_totalTerm (sfMs_has_applyRevArgs Ψ)
  refine ⟨by omega, ?_⟩
  suffices hLoop : ∀ (rem acc : Nat) (H0 : LkHeapMap) (cur : BitVec 64)
      (curE : LkExpr) (m0 : Mem 64),
      rem ≤ ptrs.length → lkExprGetAppFn curE = fnE → lkExprAppNumArgs curE = acc →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H0 (rcAdd1 R cur)
        (bufA A data capB) (bufF data capB ptrs F) d k m0 →
      LiveExprIn H0 cur curE →
      (∀ p ∈ ptrs, ∃ aE, LiveExprIn H0 p aE ∧ RcReachMs cfg.R_env R H0 p) →
      (∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H') →
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
          else rcAdd1 R r)
          (bufA A data capB) (bufF data capB ptrs F) d k m' →
        (r ≠ 0#64 → ∃ outE, LiveExprIn H' r outE ∧ lkExprGetAppFn outE = fnE ∧
          lkExprAppNumArgs outE = acc + rem) → Q (r, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.rt data rem cur Q m0 from
    hLoop cnt.toNat 0 H fn fnE m hcnt hfnHead hfnN0 hm hfn hptrs fun r H' m' hMs hI hOut =>
      hQ r H' m' hMs hI fun hr0 => by simpa using hOut hr0
  intro rem; induction rem with
  | zero =>
    intro acc H0 cur curE m0 _ hHead hAcc hm0 hcur _ hQ0
    have hne0 : cur ≠ 0#64 := liveExprIn_ne_zero hcur
    unfold lkApplyRevArgsLiveLoop
    exact hQ0 cur H0 m0 (msStep_refl _ _ _) (by rw [ite_eq_right hne0]; exact hm0)
      fun _ => ⟨curE, hcur, hHead, by omega⟩
  | succ rem ih =>
    intro acc H0 cur curE m0 hle hHead hAcc hm0 hcur hptrs0 hQ0
    unfold lkApplyRevArgsLiveLoop
    have hidxLt : rem < ptrs.length := by omega
    let arg := ptrs[rem]'hidxLt
    obtain ⟨aE, haE, _⟩ := hptrs0 arg (List.getElem_mem hidxLt)
    have hInv0 := akf_inv_to_ms hm0
    have hCell : ∃ R0, (cell64 (data + BitVec.ofNat 64 (rem * 8)) arg ⋆ R0) m0 := by
      rcases hInv0 with ⟨mF, _, _, _, _, _, _, _, _, _, _, _, _, hmF, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
      rw [bufF, ite_eq_right hd0] at hmF; unfold u64VecMem at hmF
      obtain ⟨R1, h1⟩ : ∃ R1, (Eq mF ⋆ R1) m0 := ⟨_, by fperm hmem⟩
      have h2 := sep_mono (fun _ hx => hx ▸ hmF) h1
      simpa [arg] using array64_frame_rd64 (by fperm h2 : (array64 data ptrs ⋆ _) m0) rem hidxLt
    obtain ⟨R0, hCell⟩ := hCell
    refine ⟨arg, R0, hCell, ?_⟩
    rcases hm0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem⟩
    let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
    let R_tot0 := fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R cur) q
    let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hSt0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hFrRest : LkExtFramed (allocMapUnion A_base (bufA A data capB))
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
      msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFr
    have haR : LiveExprIn H_real arg aE := liveExprIn_mono (lkHeapStrictSub_le hSub) haE
    have hcurR : LiveExprIn H_real cur curE := liveExprIn_mono (lkHeapStrictSub_le hSub) hcur
    refine lkAlgLe_inc hSt0 (liveExprIn_liveObjAtH haR) hmem fun m1 hle1 hSt1 hm1 => ?_
    have hle1On : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real (H_real.incAtN arg 1) :=
      hle1.to_on
    have hcur1 : LiveExprIn (H_real.incAtN arg 1) cur curE := liveExprIn_mono hle1 hcurR
    have ha1 : LiveExprIn (H_real.incAtN arg 1) arg aE := liveExprIn_mono hle1 haR
    have hEq2 : rcAdd1 R_tot0 arg =
        rcAdd1 (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) cur) arg := by
      rw [show R_tot0 = rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) cur from
        (khd_rcAdd1_eq R_loc cfg.R_env R cur).symm]
    refine lkAlgLe_exprMkApp_step hFrRest (hEq2 ▸ hSt1) hcur1 ha1 hm1 fun nxt H2 m2 hres => ?_
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    let R_base : BitVec 64 → Nat := fun q => R_loc q + rcFull cfg.R_env R q
    have hSubBase : ∀ q, rcSupp R_base q → rcSupp R_tot0 q := fun q hq => by
      dsimp only [rcSupp, R_base, R_tot0, rcFull, rcAdd1] at hq ⊢; split <;> omega
    have hLiveR : ∀ q, rcSupp R_base q → LkLiveObjAtH H_real q :=
      fun q hq => hLive q (hSubBase q hq)
    have hB0_R : LkHeapMpzBoundWfOnReach H_real (rcSupp R_base) :=
      ⟨hB0.1, fun p o a s d ls c hr hp hpay =>
        hB0.2 p o a s d ls c (heapReach_mono_root hSubBase p hr) hp hpay⟩
    have hSubBase_strict : LkHeapStrictSub H0 H_real (rcSupp R_base) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun p o hr ho =>
        hSub.2.2.2 p o (heapReach_mono_root hSubBase p hr) ho⟩
    have hfp := UnivTcDefEqDeltaWpBase.liveFootprint_reach hnd hLive
    have hsub1 := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1On (fun _ hq => TwoZoneReach.root hq)
    dsimp only
    rcases hres with ⟨rfl, hle2, hSt2, hm2⟩ | ⟨hn0, hle2, _, hSt2, hnxt, hm2⟩
    · rw [ite_eq_left rfl]
      have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H2 := by
        have hsubR : ∀ q, HeapReach H_real (rcSupp R_base) q →
            HeapReach (H_real.incAtN arg 1) (rcSupp R_base) q :=
          fun q hq => heapReach_mono_leOn_sub (heapClosed_reach H_real _)
            (hle1On.anti (heapReach_mono_root hSubBase)) (fun _ h => TwoZoneReach.root h) q hq
        exact (hle1On.anti (heapReach_mono_root hSubBase)).trans (hle2.anti hsubR)
      have hBbase2 := lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hnd hLiveR hB0_R (fun _ h => h)
        hle12 hSt2.2.2.2.2.1
      let H2_sub := lkHeapReachPart H2 (rcSupp R_base)
      have hSub2 := lkHeapReachPart_strictSub hBbase2
      have hst2 : MsStep cfg.R_env R H0 H2_sub :=
        lkHeapStrictSub_msStep hSubBase_strict hle12
          fun q hq => by dsimp only [rcSupp, R_base] at hq ⊢; omega
      exact hQ0 0#64 H2_sub m2 (msStep_mask hst2) (by
        rw [ite_eq_left rfl]
        exact akf_repack_sameCs_direct (extInv := extInv) (R := R) extMono hC hmF hAF hFr hmExt
          hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLiveR
          hcsWf hfl herr0 hlen hch hlp hng hngIdx hle12 hSt2 hSub2 hm2)
        fun h => absurd rfl h
    · rw [ite_eq_right hn0]
      have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H2 :=
        hle1On.trans (hle2.to_on.anti hsub1)
      have hle12_R : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H2 :=
        hle12.anti (heapReach_mono_root hSubBase)
      have hBbase2 := lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hnd hLiveR hB0_R (fun _ h => h)
        hle12_R hSt2.2.2.2.2.1
      have hnbNxt : LkExprNatsBound (.app curE aE) :=
        ⟨liveExprIn_to_natsBound hSub.2.1 hcur, liveExprIn_to_natsBound hSub.2.1 haE⟩
      have hB2 := lkHeapMpzBoundWfOnReach_rcAdd1 hBbase2
        (liveExprIn_natsBound_mpzOnReach hSt2.1 hSt2.2.2.2.2.1 hnxt
          (hSt2.2.2.1 nxt _ hnxt).2 hnbNxt)
      have hEqNxt : rcAdd1 R_base nxt =
          fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R nxt) q :=
        khd_rcAdd1_eq R_loc cfg.R_env R nxt
      let H2_sub := lkHeapReachPart H2 (rcSupp (rcAdd1 R_base nxt))
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst2 : MsStep cfg.R_env R H0 H2_sub :=
        kfc_strictSub_msStep hSubBase_strict hle12_R
          (fun q hq => by dsimp only [rcSupp, R_base] at hq ⊢; omega)
          (fun q hq => by dsimp only [rcSupp, rcAdd1, R_base] at hq ⊢; split <;> omega)
      have hI2 : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H2_sub (rcAdd1
        R nxt)
          (bufA A data capB) (bufF data capB ptrs F) d k m2 :=
        akf_repack_sameCs_direct (extInv := extInv) (R := R) extMono hC hmF hAF hFr hmExt
          hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLiveR hcsWf hfl herr0 hlen hch hlp hng
          hngIdx hle12_R (hEqNxt ▸ hSt2) (hEqNxt ▸ hSub2) hm2
      have hnxt2 : LiveExprIn H2_sub nxt (.app curE aE) :=
        liveExprIn_of_strictSub hSub2
          (TwoZoneReach.root (by dsimp only [rcSupp, rcAdd1]; rw [ite_eq_left rfl]; omega)) hnxt
      have hptrs2 : ∀ p ∈ ptrs, ∃ eP, LiveExprIn H2_sub p eP ∧ RcReachMs cfg.R_env R H2_sub p :=
        fun p hp => by
          obtain ⟨eP, heP, hRp⟩ := hptrs0 p hp
          exact ⟨eP, liveExprIn_mask_iff.mp (liveExprIn_msStep (msStep_mask hst2)
            (rcReachMs_mask_iff.mpr hRp) (liveExprIn_mask_iff.mpr heP)),
            let ⟨hnd0, hL0⟩ := khd_msReach_live_mask hInv0
            rcReachMs_mask_iff.mp (UnivTcTotalTermBase.rcReachMs_step hnd0
              (fun q hq => hL0 q (by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega))
              (msStep_mask hst2) (rcReachMs_mask_iff.mpr hRp))⟩
      exact ih (acc + 1) H2_sub nxt (.app curE aE) m2 (by omega)
        (by simpa [lkExprGetAppFn] using hHead) (by simp [lkExprAppNumArgs, hAcc])
        hI2 hnxt2 hptrs2 fun r H' m' hMs2' hI' hOut' =>
          hQ0 r H' m' (khd_msStep_mask_trans_add1 hInv0 (msStep_mask hst2) hMs2') hI' fun hr0 => by
            obtain ⟨outE, hout, hhd, hna⟩ := hOut' hr0
            exact ⟨outE, hout, hhd, by omega⟩

private theorem dhc_nat_lt_pow64_limbLenNat (n : Nat) : n < 2 ^ (64 * limbLenNat n) := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : n.log2 + 1 ≤ 64 * (n.log2 / 64 + 1) := by omega
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

private theorem dhc_limbLenNat_le_of_lt {n k : Nat} (hlt : n < 2 ^ (64 * k)) :
    limbLenNat n ≤ k := by
  unfold limbLenNat
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0]
    have hlog : n.log2 < 64 * k := (Nat.log2_lt hn0).mpr hlt
    omega

private theorem dhc_limbLenNat_mono {a b : Nat} (hle : a ≤ b) : limbLenNat a ≤ limbLenNat b :=
  dhc_limbLenNat_le_of_lt (Nat.lt_of_le_of_lt hle (dhc_nat_lt_pow64_limbLenNat b))

private theorem dhc_setErr_spec
    {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k code m}
    {Q : Post []}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m) (hcode
      : code ≠ 0#32)
    (hQ : ∀ m', AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m'
      → Q () m') :
    TypeChecker.EngineProofs.lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, 0#64, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]
    exact hQ m ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem⟩
  · rw [ite_eq_right herr]; intro m' hm'
    exact hQ m' ⟨mF, mExt, mEnv, H_real, { dyn with err := code }, cs, R_pin, R_ext, A_ext, ngPfx,
      ngIdx, pfxNm, nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
      hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl,
      (fun h => absurd h hcode), hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
      by unfold msTcFixedMem lkTypeCheckerMem; fperm hm'⟩

private theorem dhc_liveExprIn_no_emptySc {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    {objs : List (BitVec 64)} (hpay : eo.pay = .ctor objs []) :
    ∀ e : LkExpr, ¬ LiveExprIn (H.insert p eo) p e := by
  intro e he
  have hne : ∀ tag os sc, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p tag os sc →
      sc ≠ [] → False := fun tag os sc hc hsc => by
    rcases hc.2.2 with ⟨o, ho, _, _, hp⟩ | ⟨_, hp, _⟩
    · simp [LkHeapMap.insert] at ho; subst ho; rw [hpay] at hp; injection hp with _ hs
      exact hsc hs.symm
    · cases hp
  have hlen8 : ∀ d : BitVec 64, scalarToBytes i64 d ≠ [] := fun d h => by
    have := congrArg List.length h; simp [scalarToBytes_length] at this
    exact absurd this (by decide)
  cases e with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact hne _ _ _ hc (hlen8 _)
  | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; exact hne _ _ _ hc (hlen8 _)
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact hne _ _ _ hc (hlen8 _)
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact hne _ _ _ hc (hlen8 _)
  | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact hne _ _ _ hc (hlen8 _)
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩; exact hne _ _ _ hc (by intro h; simp at h)
  | proj _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact hne _ _ _ hc (hlen8 _)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact hne _ _ _ hc (by intro h; simp at h)

private theorem dhc_liveExprIn_tag9 {H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (htag : eo.hdr.tag.toNat = 9) :
    ∀ e : LkExpr, LiveExprIn (H.insert p eo) p e → ∃ l, e = .lit l := by
  intro e he
  have htagEq : ∀ tag os sc, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p tag os sc →
      tag = 9 := fun tag os sc hc => by
    rcases hc.2.2 with ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩
    · simp [LkHeapMap.insert] at ho; subst ho; omega
    · cases hp
  cases e with
  | lit l => exact ⟨l, rfl⟩
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact absurd (htagEq _ _ _ hc) (by decide)
  | fvar _ | mvar _ => rcases he with ⟨_, hc, _⟩; exact absurd (htagEq _ _ _ hc) (by decide)
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact absurd (htagEq _ _ _ hc) (by decide)
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact absurd (htagEq _ _ _ hc) (by decide)
  | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩; exact absurd (htagEq _ _ _ hc) (by decide)
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩; exact absurd (htagEq _ _ _ hc) (by decide)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact absurd (htagEq _ _ _ hc) (by decide)

private theorem dhc_ctor_obj_wf_cs {tag nObj nSc cap : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (ht : tag ≤ lkMaxCtorTag) (ho : objs.length = nObj)
    (hon : nObj ≤ lkMaxCtorNumObjs) (hs : sc.length = nSc) (hSc8 : nSc % 8 = 0)
    (hcsLt : 8 + nObj * 8 + nSc < 65536) (hge : 8 + nObj * 8 + nSc ≤ cap) (hle : cap ≤ 2 ^ 64) :
    (LkObjPayload.ctor objs sc).Wf (lkMkCtorHdr tag nObj nSc) cap ∧
    LkObjCsSzWf ⟨lkMkCtorHdr tag nObj nSc, cap, .ctor objs sc⟩ ∧
    (lkMkCtorHdr tag nObj nSc).rc = 1#32 ∧ (lkMkCtorHdr tag nObj nSc).rc ≠ 0#32 ∧
    (lkMkCtorHdr tag nObj nSc).tag.toNat = tag ∧ (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
  have ht256 : tag < 256 := Nat.lt_of_le_of_lt ht (by decide)
  have ho256 : nObj < 256 := Nat.lt_of_le_of_lt hon (by decide)
  have hal : lkCtorAlignedSize nObj nSc = 8 + nObj * 8 + nSc := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; omega
  have h1 : (lkMkCtorHdr tag nObj nSc).tag.toNat = tag := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht256]
  have h2 : (lkMkCtorHdr tag nObj nSc).other.toNat = nObj := by
    simp [lkMkCtorHdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho256]
  have h3 : (lkMkCtorHdr tag nObj nSc).csSz.toNat = 8 + nObj * 8 + nSc := by
    simp only [lkMkCtorHdr, hal, ite_eq_left hcsLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsLt]
  refine ⟨⟨h1.symm ▸ ht, h2.trans ho.symm, ho.symm ▸ hon, by rw [ho, hs]; exact hge, hle⟩,
    fun _ _ hp => by
      cases hp; exact ⟨by rw [ho, hs, h3]; exact Nat.le_refl _, by rw [h3]; exact hge⟩,
    rfl, by simp [lkMkCtorHdr], h1, h2⟩

private theorem dhc_pay_ctor1 (p a : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] []).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ region (p + 16#64) (cap - 16)) := by
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, array64_cons, array64_nil,
    bytes_nil, sep_emp, show 8 + 1 * 8 + 0 = 16 from rfl]

private theorem dhc_pay_ctor1_u64 (p a v : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [a] (scalarToBytes i64 v)).atPtr p cap =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) v ⋆ region (p + 24#64) (cap - 24)) := by
  have hlen : (scalarToBytes i64 v).length = 8 := by rw [scalarToBytes_length]; rfl
  simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, hlen, array64_cons, array64_nil,
    sep_emp, show p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 from rfl,
    show 8 + 1 * 8 + 8 = 24 from rfl]
  rfl

/-- `lk_tc_is_nat_succ(tc, .lit (.natVal n))` over `AkfTcInv`: returns `0#64` (if `n = 0` or OOM)
or `out` (with `LiveExprIn H' out (.lit (.natVal (n - 1)))`), preserving `AkfTcInv`! -/
private theorem dhc_isNatSucc_lit_ok
    {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ H R A F d k e n m}
    {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (he : LiveExprIn H e (.lit (.natVal n)))
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' (if r = 0#64 then R
        else rcAdd1 R r)
        A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := msReach_to_liveHeapInv (akf_inv_to_ms hm)
  apply sfMpzBoundLe_lift_extra (S := UnivMpzBoundLeEnv.sfMsIsNatSuccLeSpec)
    (by mem_extra_idx_dhc 39)
  have hptrs : ∃ R0, (cell64 cfg.tc cfg.st ⋆ cell64 cfg.st cfg.rt ⋆
      cell64 (cfg.st + 8#64) cfg.pool ⋆ R0) m := by
    rcases akf_inv_to_ms hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hptrs
  refine ⟨cfg.st, cfg.rt, cfg.pool, R0, hR0, ?_⟩
  dsimp only [TypeChecker.EngineWpState.lkCps]
  refine liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  have h9 : BitVec.ofNat 32 (lkExprTag (.lit (.natVal n))) = 9#32 := rfl
  rw [h9, ite_eq_left rfl]
  rcases he with ⟨lp, hc, hl⟩
  refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
  simp only [List.getElem_cons_zero]
  rcases hl with ⟨np, hlc, hn⟩
  obtain ⟨hdrL, _, htagL, _, _, hmL⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hlc
  simp only [TypeChecker.EngineWpState.lkCps, lkObjTagSpec]
  rw [ite_eq_right (by rw [hlc.2.1]; decide)]
  have hEq0 : hdrL.tag.setWidth 32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdrL.tag.isLt; omega), htagL]; decide
  refine ⟨hdrL, _, by fperm hmL, ?_⟩; rw [hEq0, ite_eq_left rfl]
  refine liveCtor_ctorGetSpec hinv hlc (i := 0) (by simp) (by decide) ?_
  simp only [List.getElem_cons_zero]
  by_cases hv1 : np = 1#64
  · rw [ite_eq_left hv1]
    exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hm)
  · rw [ite_eq_right hv1]
    -- Use `khd_isNatSucc_lit_ok`? No, repack directly with `akf_repack_sameCs_direct`!
    rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hC0, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hmem⟩
    let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
    let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
    let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hSt : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
      ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hFrRest : LkExtFramed (allocMapUnion A_base A)
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
      msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFr
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have hnNb := liveNatIn_to_natsBound hSub.2.1 hn
    have hnSubNb : limbLenNat (n - 1) < lkMaxMpzLimbs :=
      Nat.lt_of_le_of_lt (dhc_limbLenNat_mono (Nat.sub_le n 1)) hnNb
    have hnR := liveNatIn_mono (lkHeapStrictSub_le hSub) hn
    have h1Live : LiveNatIn H_real 3#64 1 := Or.inl (Or.inl ⟨by decide, rfl⟩)
    refine lkAlg_natSub_twoZoneExt hmpzLe hnR h1Live hmem fun pred H1 m1 hStep _ hm1 => ?_
    obtain ⟨hle1, hSt1, _⟩ := lkAlgHeapInvLe_of_freshMpzStep hSt hStep
    have hBbase1 := lkHeapMpzBoundWfOnReach_of_leOn hSt1.1 hnd hLive hB0 (fun _ h => h)
      hle1.to_on hSt1.2.2.2.2.1
    dsimp only
    by_cases hp0 : pred = 0#64
    · rw [ite_eq_left hp0]; rw [ite_eq_left hp0] at hSt1
      let H1_sub := lkHeapReachPart H1 (rcSupp R_tot0)
      have hSub1 := lkHeapReachPart_strictSub hBbase1
      have hst1 : MsStep cfg.R_env R H H1_sub :=
        kfc_strictSub_msStep hSub hle1.to_on
          (fun _ h => by dsimp only [rcSupp, R_tot0] at h ⊢; omega)
          (fun _ h => by dsimp only [rcSupp, R_tot0] at h ⊢; omega)
      have hI1 := akf_repack_sameCs_direct (extInv := extInv) extMono hC0 hmF hAF hFr hmExt hmEnv
        hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx
        hle1.to_on hSt1 hSub1 hm1
      exact dhc_setErr_spec hI1 (by decide) fun m2 hI2 =>
        hQ 0#64 H1_sub m2 (msStep_mask hst1) (by rw [ite_eq_left rfl]; exact hI2)
    · rw [ite_eq_right hp0]; rw [ite_eq_right hp0] at hSt1
      have hpredL := (hStep.2 hp0).1
      -- Allocate `LkLiteral.natVal (n - 1)` then `LkExpr.lit (.natVal (n - 1))`
      obtain ⟨regs1, live1, rm1, R1, hmU1, _, hKeep1, hIns1⟩ := lkTwoZoneExt_unpack_mh hm1
      refine ⟨regs1, live1, rm1, R1, hmU1, fun m2 _ hm2 => ?_, fun plit m2 hres2 => ?_⟩
      · have hm2Ext := hKeep1 regs1 m2 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm2
        exact lkAlgLe_dec hFrRest hSt1 hm2Ext fun _ H2 m3 hle2 _ hSt2 hm3 => by
          have hfp := UnivTcDefEqDeltaWpBase.liveFootprint_reach hnd hLive
          have hsub := heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1.to_on
            (fun _ hq => TwoZoneReach.root hq)
          have hle12 := hle1.to_on.trans (hle2.anti hsub)
          have hBbase2 := lkHeapMpzBoundWfOnReach_of_leOn hSt2.1 hnd hLive hB0 (fun _ h => h)
            hle12 hSt2.2.2.2.2.1
          let H2_sub := lkHeapReachPart H2 (rcSupp R_tot0)
          have hSub2 := lkHeapReachPart_strictSub hBbase2
          have hst2 : MsStep cfg.R_env R H H2_sub :=
            kfc_strictSub_msStep hSub hle12
              (fun _ h => by dsimp only [rcSupp, R_tot0] at h ⊢; omega)
              (fun _ h => by dsimp only [rcSupp, R_tot0] at h ⊢; omega)
          have hI2 := akf_repack_sameCs_direct (extInv := extInv) extMono hC0 hmF hAF hFr hmExt
            hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp
            hng hngIdx hle12 hSt2 hSub2 hm3
          dsimp only; rw [ite_eq_left rfl]
          exact dhc_setErr_spec hI2 (by decide) fun m4 hI4 =>
            hQ 0#64 H2_sub m4 (msStep_mask hst2) (by rw [ite_eq_left rfl]; exact hI4)
      · rcases hres2 with ⟨regs2, cap2, hgeom2, hpl0, hal2, hplNs, h16_2, hcapEq2, hnone2, hm2⟩
        have hcapLt2 : cap2 ≤ 2 ^ 64 := by subst hcapEq2; decide
        let eo2 : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap2, pay := .ctor [pred] [] }
        obtain ⟨heo2Wf, heo2Cs, heo2Rc1, heo2RcNe, heo2Tag, heo2Oth⟩ :=
          dhc_ctor_obj_wf_cs (tag := 0) (nObj := 1) (nSc := 0) (cap := cap2) (objs := [pred])
            (sc := []) (by decide) rfl (by decide) rfl (by decide) (by decide) h16_2 hcapLt2
        have hm2Pay : (MultiHeapInv cfg.rt regs2 (live1.insert plit cap2) ⋆
            lkRtMetaMem cfg.rt
              { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
            LeanObjHdr.bytesRep.atPtr plit eo2.hdr ⋆ eo2.pay.atPtr plit cap2 ⋆ R1) m2 := by
          dsimp only [eo2]; rw [dhc_pay_ctor1]; fperm hm2
        obtain ⟨hfresh2, hm2Ext⟩ := hIns1 plit cap2 regs2 m2 eo2.hdr eo2.pay hgeom2 hpl0 hal2
          hplNs heo2RcNe hnone2 heo2Wf rfl hm2Pay
        have hle2 := lkHeapLe_of_alloc (obj := eo2) hfresh2
        have hlit2 : LiveLitIn (H1.insert plit eo2) plit (.natVal (n - 1)) :=
          ⟨pred, ⟨hpl0, hplNs, Or.inl ⟨eo2, by simp [LkHeapMap.insert], heo2Tag, heo2Oth, rfl⟩⟩,
            liveNatIn_mono hle2 hpredL⟩
        have hpredLive : LkLiveObjAtH H1 pred := by
          rcases hpredL with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
          · exact Or.inr (Or.inl (by
              unfold isTaggedScalar lkBox; simp only [bne_iff_ne]
              intro h; have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h; simp at h0))
          · exact Or.inr (Or.inr ⟨_, ho⟩)
          · cases hp'
        have hSt1L : LkAlgHeapInvLe cfg.M H1 (rcAddList R_tot0 [pred]) := by
          simpa [rcAddList] using hSt1
        obtain ⟨_, hSt2⟩ := lkAlgLe_insert_fresh_steal hSt1L hpl0 hplNs
          hfresh2 heo2Rc1 rfl (fun _ _ _ _ _ h => by cases h) heo2Cs
          (fun c hc => by simp at hc; subst hc; exact hpredLive)
          fun e he => False.elim (dhc_liveExprIn_no_emptySc (eo := eo2) rfl e he)
        dsimp only; rw [ite_eq_right hpl0]
        have hAt2 :
            Core.ProofsReplaceUpdaters.lkLitHashAt plit (LkLiteral.natVal (n - 1)).hash m2 :=
          lkTwoZoneExt_liveLit_to_hashAt_le hm2Ext hSt2.2.2.2.2.1 hlit2
        obtain ⟨regs2b, live2b, rm2b, R2b, hmU2b, _, hKeep2b, hIns2b⟩ :=
          lkTwoZoneExt_unpack_mh hm2Ext
        refine ⟨(LkLiteral.natVal (n - 1)).hash, regs2b, live2b, rm2b, R2b, hAt2, hmU2b,
          fun m3 _ hm3 => ?_, fun out m3 hres3 => ?_⟩
        · have hm3Ext := hKeep2b regs2b m3 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm3
          exact lkAlgLe_dec hFrRest hSt2 hm3Ext fun _ H3 m4 hle3 _ hSt3 hm4 => by
            have hfp := UnivTcDefEqDeltaWpBase.liveFootprint_reach hnd hLive
            have hle12 :
                LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real (H1.insert plit eo2) :=
              hle1.to_on.trans (hle2.to_on.anti (heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1.to_on
                (fun _ hq => TwoZoneReach.root hq)))
            have hle13 := hle12.trans (hle3.anti (heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle12
              (fun _ hq => TwoZoneReach.root hq)))
            have hBbase3 := lkHeapMpzBoundWfOnReach_of_leOn hSt3.1 hnd hLive hB0 (fun _ h => h)
              hle13 hSt3.2.2.2.2.1
            let H3_sub := lkHeapReachPart H3 (rcSupp R_tot0)
            have hSub3 := lkHeapReachPart_strictSub hBbase3
            have hst3 : MsStep cfg.R_env R H H3_sub :=
              kfc_strictSub_msStep hSub hle13
                (fun _ h => by dsimp only [rcSupp, R_tot0] at h ⊢; omega)
                (fun _ h => by dsimp only [rcSupp, R_tot0] at h ⊢; omega)
            have hI3 := akf_repack_sameCs_direct (extInv := extInv) extMono hC0 hmF hAF hFr hmExt
              hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp
              hng hngIdx hle13 hSt3 hSub3 hm4
            dsimp only; rw [ite_eq_left rfl]
            exact dhc_setErr_spec hI3 (by decide) fun m5 hI5 =>
              hQ 0#64 H3_sub m5 (msStep_mask hst3) (by rw [ite_eq_left rfl]; exact hI5)
        · rcases hres3 with ⟨regs3, cap3, hgeom3, ho0, hal3, hoNs, h24_3, hcapEq3, hnone3, hm3⟩
          have hcapLt3 : cap3 ≤ 2 ^ 64 := by subst hcapEq3; decide
          let eo3 : LkHeapObj :=
            { hdr := lkMkCtorHdr 9 1 8, cap := cap3,
              pay := .ctor [plit] (scalarToBytes i64 (LkExpr.lit (.natVal (n - 1))).data) }
          obtain ⟨heo3Wf, heo3Cs, heo3Rc1, heo3RcNe, heo3Tag, heo3Oth⟩ :=
            dhc_ctor_obj_wf_cs (tag := 9) (nObj := 1) (nSc := 8) (cap := cap3) (objs := [plit])
              (sc := scalarToBytes i64 (LkExpr.lit (.natVal (n - 1))).data)
              (by decide) rfl (by decide) (scalarToBytes_length i64 _) (by decide) (by decide)
              h24_3 hcapLt3
          have hm3Pay : (MultiHeapInv cfg.rt regs3 (live2b.insert out cap3) ⋆
              lkRtMetaMem cfg.rt
                { rm2b with liveObjs := (BitVec.ofNat 64 rm2b.liveObjs + 1#64).toNat } ⋆
              LeanObjHdr.bytesRep.atPtr out eo3.hdr ⋆ eo3.pay.atPtr out cap3 ⋆ R2b) m3 := by
            dsimp only [eo3]; rw [dhc_pay_ctor1_u64, ← lkExprLitData_eq_data (.natVal (n - 1))]
            fperm hm3
          obtain ⟨hfresh3, hm3Ext⟩ := hIns2b out cap3 regs3 m3 eo3.hdr eo3.pay hgeom3 ho0 hal3
            hoNs heo3RcNe hnone3 heo3Wf rfl hm3Pay
          have hle3 := lkHeapLe_of_alloc (obj := eo3) hfresh3
          have hout3 : LiveExprIn ((H1.insert plit eo2).insert out eo3) out
              (.lit (.natVal (n - 1))) :=
            ⟨plit, ⟨ho0, hoNs, Or.inl ⟨eo3, by simp [LkHeapMap.insert], heo3Tag, heo3Oth, rfl⟩⟩,
              liveLitIn_mono hle3 hlit2⟩
          have hSt2L : LkAlgHeapInvLe cfg.M (H1.insert plit eo2) (rcAddList R_tot0 [plit]) := by
            simpa [rcAddList] using hSt2
          obtain ⟨_, hSt3⟩ := lkAlgLe_insert_fresh_steal hSt2L ho0 hoNs
            hfresh3 heo3Rc1 rfl (fun _ _ _ _ _ h => by cases h) heo3Cs
            (fun c hc => by
              simp at hc; subst hc; exact Or.inr (Or.inr ⟨eo2, by simp [LkHeapMap.insert]⟩))
            fun e he => by
              obtain ⟨l, rfl⟩ := dhc_liveExprIn_tag9 (eo := eo3) heo3Tag e he
              exact ⟨Nat.zero_le _, trivial⟩
          have hfp := UnivTcDefEqDeltaWpBase.liveFootprint_reach hnd hLive
          have hle12 : LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real (H1.insert plit eo2) :=
            hle1.to_on.trans (hle2.to_on.anti (heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle1.to_on
              (fun _ hq => TwoZoneReach.root hq)))
          have hle13 := hle12.trans (hle3.to_on.anti (heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ hle12
            (fun _ hq => TwoZoneReach.root hq)))
          have hBbase3 := lkHeapMpzBoundWfOnReach_of_leOn hSt3.1 hnd hLive hB0 (fun _ h => h)
            hle13 hSt3.2.2.2.2.1
          have hEq := khd_rcAdd1_eq R_loc cfg.R_env R out
          have hBr := liveExprIn_natsBound_mpzOnReach hSt3.1 hSt3.2.2.2.2.1 hout3
            (hSt3.2.2.1 out _ hout3).2 hnSubNb
          have hB3 : LkHeapMpzBoundWfOnReach ((H1.insert plit eo2).insert out eo3)
              (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R out) q)) := by
            rw [← hEq]; exact lkHeapMpzBoundWfOnReach_rcAdd1 hBbase3 hBr
          let H3_sub := lkHeapReachPart ((H1.insert plit eo2).insert out eo3)
            (rcSupp (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R out) q))
          have hSub3 := lkHeapReachPart_strictSub hB3
          have hst3 : MsStep cfg.R_env R H H3_sub :=
            kfc_strictSub_msStep hSub hle13
              (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega)
              (fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega)
          dsimp only; rw [ite_eq_right ho0]
          exact hQ out H3_sub m3 (msStep_mask hst3)
            (by rw [ite_eq_right ho0]
                exact akf_repack_sameCs_direct (extInv := extInv) extMono hC0 hmF hAF hFr hmExt
                  hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch
                  hlp hng hngIdx hle13 (hEq ▸ hSt3) hSub3 hm3Ext)

/-- `lean__tc_is_def_eq_offset(rt, tc, .lit (.natVal n), app3)` (depth `1`) returns `(true, 2#32,
0#32)` preserving `AkfTcInv` (or `(false, 0#32, ec)` on err preserving
    `SfTcMemSafeInvAtMemReachEx`).
-/
theorem akf_offsetUndef_litApp_ok {progNat fuelNat workCap bud env oc lkenv Γext Ψ cfgMs rawBase
    extInv H R A F d kf
    t s n sE m} {Q : Post [.bool, i32, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t (.lit (.natVal n))) (hs : LiveExprIn H s sE)
    (hRs : RcReachMs cfgMs.R_env R H s) (hn3 : 3 ≤ lkExprAppNumArgs sE)
    (hQ : ∀ ok rOff ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' R A F
        d kf m') →
      (ok = true → rOff = 2#32 ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        extInv H' R A F d kf m') →
      Q (ok, rOff, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_is_def_eq_offset" [i64, i64, i64, i64] [.bool, i32, i32]
      (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftP : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnO : lean__tc_is_def_eq_offset ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnO ?_
  change leanTcIsDefEqOffsetSpec (lkTcFullStepPrev Γext 0)
    (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqOffsetSpec]
  have hinv := msReach_to_liveHeapInv (akf_inv_to_ms hm)
  have hBody : leanTcOffsetBody (lkTcFullStepPrev Γext 0) cfgMs.rt cfgMs.tc t s Q m := by
    dsimp only [leanTcOffsetBody]
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext) (by decide)
        (by decide) (dhc_isNatSucc_lit_ok (extInv := extInv) extMono extFramed hm ht
          fun r H1 m1 hMs1 hI1 => ?_)), fun _ _ hp => hp⟩
    dsimp only [mAdoptTcOptRes]
    refine khd_rdErr (akf_inv_to_ms hI1) fun err1 => ?_
    by_cases he1 : err1 ≠ 0#32
    · rw [ite_eq_left he1]
      by_cases hr0 : r = 0#64
      · subst hr0; rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl] at hI1
        exact hQ false 0#32 err1 H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
      · rw [ite_eq_left hr0]; rw [ite_eq_right hr0] at hI1
        exact akf_decObj_ok (extInv := extInv) extMono extFramed
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1
          fun H2 m2 hMs2 hI2 => khd_rdErr (akf_inv_to_ms hI2) fun ec =>
            hQ false 0#32 ec H2 m2
              (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2)
              (fun _ => hI2) (fun h => by cases h)
    · rw [ite_eq_right he1]
      have hs1 : LiveExprIn H1 s sE :=
        liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRs)
          (liveExprIn_mask_iff.mpr hs))
      by_cases hr0 : r = 0#64
      · subst hr0; rw [ite_eq_left rfl] at hI1 ⊢
        have hNsS := hLiftExt (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext)
          (by decide) (by decide)
          (khd_isNatSucc_app3_ok (Q := fun x m' => x.1 = 0#64 ∧ m' = m1) (akf_inv_to_ms hI1) hs1
            hn3 ⟨rfl, rfl⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext) hNsS, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; subst m2
        dsimp only [mAdoptTcOptRes]
        refine khd_rdErr (akf_inv_to_ms hI1) fun err2 => ?_
        by_cases he2 : err2 ≠ 0#32
        · rw [ite_eq_left he2, ite_eq_right (by decide)]
          exact hQ false 0#32 err2 H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
        · rw [ite_eq_right he2, ite_eq_left rfl]
          exact hQ true 2#32 0#32 H1 m1 hMs1 (fun h => by cases h) fun _ => ⟨rfl, hI1⟩
      · rw [ite_eq_right hr0] at hI1 ⊢
        have hNsS := hLiftExt (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext)
          (by decide) (by decide)
          (khd_isNatSucc_app3_ok (Q := fun x m' => x.1 = 0#64 ∧ m' = m1) (akf_inv_to_ms hI1) hs1
            hn3 ⟨rfl, rfl⟩)
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext) hNsS, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; subst m2
        dsimp only [mAdoptTcOptRes]
        refine khd_rdErr (akf_inv_to_ms hI1) fun err2 => ?_
        by_cases he2 : err2 ≠ 0#32
        · rw [ite_eq_left he2, ite_eq_right (by decide)]
          exact akf_decObj_ok (extInv := extInv) extMono extFramed
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1
            fun H2 m2 hMs2 hI2 => hQ false 0#32 err2 H2 m2
              (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2)
              (fun _ => hI2) (fun h => by cases h)
        · rw [ite_eq_right he2, ite_eq_left rfl]
          exact akf_decObj_ok (extInv := extInv) extMono extFramed
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1
            fun H2 m2 hMs2 hI2 => hQ true 2#32 0#32 H2 m2
              (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2)
              (fun h => by cases h) fun _ => ⟨rfl, hI2⟩
  have hNzS : sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_zero" [i64] [i32] (s, ()) m
      (fun (r, ()) m' => r = 0#32 ∧ m' = m) (fun _ _ _ _ => False) := by
    apply sfMpzBoundLe_lift_asm hC.hLower.hNatZ
    dsimp only [TypeChecker.EngineWpState2.lkTcIsNatZeroSpec, TypeChecker.EngineWpState.lkCps]
    cases sE with
    | app f a =>
      refine liveExprIn_lkObjTagSpec hinv hs ?_; dsimp only
      have h5 : BitVec.ofNat 32 (lkExprTag (.app f a)) = 5#32 := rfl
      rw [h5, ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨rfl, rfl⟩
    | _ => simp [lkExprAppNumArgs] at hn3
  have hNzT : sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_zero" [i64] [i32] (t, ()) m
      (fun (r, ()) m' => (r = 0#32 ∨ r = 1#32) ∧ m' = m) (fun _ _ _ _ => False) := by
    apply sfMpzBoundLe_lift_asm hC.hLower.hNatZ
    dsimp only [TypeChecker.EngineWpState2.lkTcIsNatZeroSpec, TypeChecker.EngineWpState.lkCps]
    refine liveExprIn_lkObjTagSpec hinv ht ?_; dsimp only
    have h9 : BitVec.ofNat 32 (lkExprTag (.lit (.natVal n))) = 9#32 := rfl
    rw [h9, ite_eq_left rfl]
    rcases ht with ⟨lp, hcE, hl⟩
    refine liveCtor_ctorGetSpec hinv hcE (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    rcases hl with ⟨np, hcL, _⟩
    obtain ⟨hdrL, _, htagL, _, _, hmL⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcL
    simp only [TypeChecker.EngineWpState.lkCps, lkObjTagSpec]
    rw [ite_eq_right (by rw [hcL.2.1]; decide)]
    have hEq0 : hdrL.tag.setWidth 32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdrL.tag.isLt; omega), htagL]; decide
    refine ⟨hdrL, _, by fperm hmL, ?_⟩; rw [hEq0, ite_eq_left rfl]
    refine liveCtor_ctorGetSpec hinv hcL (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    by_cases h1 : np = 1#64
    · rw [ite_eq_left h1]; exact ⟨Or.inr rfl, trivial⟩
    · rw [ite_eq_right h1]; exact ⟨Or.inl rfl, trivial⟩
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_zero" [i64] [i32]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_tc_is_nat_zero" [i64] [i32]) (by mext) (by decide) (by decide)
      hNzT), ?_⟩
  rintro ⟨rz, ⟨⟩⟩ m0 ⟨_, hm0⟩; subst m0
  by_cases hrz1 : rz ≠ 0#32
  · rw [ite_eq_left hrz1]
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_zero" [i64] [i32]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_tc_is_nat_zero" [i64] [i32]) (by mext) (by decide) (by decide)
        hNzS), ?_⟩
    rintro ⟨_, ⟨⟩⟩ m1 ⟨rfl, hm1⟩; subst m1; rw [ite_eq_right (by decide)]; exact hBody
  · rw [ite_eq_right hrz1]; exact hBody

/-! ## 2. `lk_sf_tc_unfold_app_spine` on `(akfCallExpr progNat fuelNat workCap)` & 5-λ `whnf_core`
    Beta Reduction -/

private theorem dhc_evalNb_pin_defn {progNat fuelNat workCap stubRet : Nat} {lkenv : LkEnv}
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet)) :
    ∃ dv : LkDefinitionVal, lkenv.find? (lkStrName1 "evalNativeBinRc") = some (.defnInfo dv) ∧
      dv.toConstantVal.levelParams = [] ∧ dv.value = kwPinEvalNbVal stubRet := by
  have hp : (kwPinSpecsArb progNat fuelNat workCap stubRet)[10]'(by simp [kwPinSpecsArb]) ∈
    kwPinSpecsArb progNat
    fuelNat workCap stubRet :=
    List.getElem_mem _
  obtain ⟨got, hfind, hmat⟩ := hPins.2 _ hp
  unfold kwPinSpecsArb at hfind hmat; dsimp only at hfind hmat
  unfold lkSfPinMatchesInfo at hmat
  cases got with
  | defnInfo dv =>
    rcases hmat with ⟨_, _, hEq⟩; subst hEq; exact ⟨_, hfind, rfl, rfl⟩
  | _ => exact False.elim hmat

/-- `lk_sf_tc_unfold_app_spine(tc, (akfCallExpr progNat fuelNat workCap))` over `AkfTcInv`
(`minFloor + 4 * stepCost ≤ kB`):
unfolds pinned `evalNativeBinRc` to `out` with `LiveExprIn H' out outE`,
`lkExprGetAppFn outE = kwPinEvalNbVal stubRet`, AND `lkExprAppNumArgs outE = 5`! -/
theorem akf_unfoldAppSpine_evalNb_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 4 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf t m} {Q :
      Post [i64]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t (akfCallExpr progNat fuelNat workCap)) (hRt : RcReachMs cfgMs.R_env R H t)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (r ≠ 0#64 → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1
        R r) A F d kf m' ∧
        ∃ outE, LiveExprIn H' r outE ∧ lkExprGetAppFn outE = kwPinEvalNbVal stubRet ∧
          lkExprAppNumArgs outE = 5) →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semAt Γ1b kB "lk_sf_tc_unfold_app_spine" [i64, i64] [i64] (cfgMs.tc, t, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ' := semAt Γ1b (kB - stepCost)
  have hFnMem : lk_sf_tc_unfold_app_spine ∈ lkSfTcEngineSccMod.fns := List.mem_cons_self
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
      have hInOwn : lk_tc_unfold_definition_core ∈ lkTcEngineOwn_fns := by
        simp only [lkTcEngineOwn_fns, List.mem_append]
        refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
        dsimp only [lkTcState_fns, lkTcStateSrc_fns]; mfn
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨lk_tc_unfold_definition_core, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
    exact api.hbmono _ (minFloor + 3 * stepCost) (kB - stepCost) (by omega) _ _ _ _ _ _
      (fun _ _ _ _ => False)
      (sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b api ro hΨM hΨLe (D := 3)
        (X1 := fun _ _ _ _ => False) (by omega) (by omega) hMem (by decide) (by decide) h)
  have hR0 : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆ R0) m := by
    rcases akf_inv_to_ms hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hmR0⟩ := hR0
  refine api.hstep Γ1b kB lk_sf_tc_unfold_app_spine hFnMem (by omega) (by omega) hkb
    (cfgMs.tc, t, ()) m Q _ (lk_sf_tc_unfold_app_spine_cCall_wp Γ' hmR0 ?_)
  have hGf := hLift (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) (by decide)
    (by decide) (msReach_getAppFn_ok
      (Q := fun (f0, ()) m' => m' = m ∧ LiveExprIn H f0 (.const (lkStrName1 "evalNativeBinRc") []))
      (akf_inv_to_ms hm) ht hRt fun _ _ hfl => ⟨rfl, hfl⟩)
  refine ⟨_, hGf, ?_⟩
  rintro ⟨f0, ⟨⟩⟩ m0 ⟨hm0, hf0L⟩; subst m0
  -- Unfold `evalNativeBinRc` via `lk_tc_unfold_definition_core` (`us = 1#64` fastpath)!
  have hUCore : sfMpzBoundLeCompiledEnv Ψ "lk_tc_unfold_definition_core" [i64, i64] [i64]
      (cfgMs.tc, f0, ()) m
      (fun (f, ()) m1 => ∃ H1,
        MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1
          (if f = 0#64 then R else rcAdd1 R f) A F d kf m1 ∧
        (f ≠ 0#64 → LiveExprIn H1 f (kwPinEvalNbVal stubRet)))
      (fun _ _ _ _ => False) := by
    apply sfMpzBoundLe_lift_extra (by mem_extra_idx_dhc 37)
    dsimp only [UnivMpzBoundLeEnv.sfMsUnfoldCoreLe2Spec,
      UnivTcCicEnvWpMaps.lkTcUnfoldCoreLiveSpec, TypeChecker.EngineWpState.lkCps]
    have hinv := msReach_to_liveHeapInv (akf_inv_to_ms hm)
    refine liveExprIn_lkObjTagSpec hinv hf0L ?_; dsimp only
    have h4 : BitVec.ofNat 32 (lkExprTag (.const (lkStrName1 "evalNativeBinRc") [])) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide)]
    have hptrs : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆
        cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R0) m := by
      rcases akf_inv_to_ms hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
      unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
    obtain ⟨Rp, hptrs⟩ := hptrs
    dsimp only [TypeChecker.EngineWpState2.lkTcIsDeltaSpec, TypeChecker.EngineWpState.lkCps]
    refine UnivTcDefEqDeltaWpBase.liveExprIn_lkExprGetAppFnSpec hinv hf0L fun hdP hhd => ?_
    have hhd' : LiveExprIn H hdP (.const (lkStrName1 "evalNativeBinRc") []) := hhd
    refine liveExprIn_lkObjTagSpec hinv hhd' ?_; dsimp only
    rw [h4, ite_eq_right (by decide)]
    refine ⟨cfgMs.st, cfgMs.envP, _, by fperm hptrs, ?_⟩
    rw [ite_eq_right cfgMs.envPNe]
    refine ⟨cfgMs.rt, cfgMs.pool, _, hptrs, ?_⟩
    refine UnivTcDefEqDeltaWpBase.liveExprIn_const_ctorGet0 hinv hhd' fun nmP hnm => ?_
    dsimp only [TypeChecker.EngineWpState.lkCps, UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
    refine UnivMpzBoundLePart4.msReach_envFindLocal_spec (akf_inv_to_ms hm) ⟨_, by fperm hptrs⟩
      hnm fun ci hci => ?_; dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0, ite_eq_left rfl]
      exact ⟨H, msStep_refl _ _ _, (by rw [ite_eq_left rfl]; exact hm), fun h => absurd rfl h⟩
    · rw [ite_eq_right hci0]
      obtain ⟨ciV, hciL, hRci, _, hfind⟩ := hci hci0
      obtain ⟨dvE, hfindE, hlpE, hvalE⟩ := dhc_evalNb_pin_defn hPins
      rw [hLkenvEq, hfindE] at hfind; injection hfind with hciEq; subst hciEq
      rcases hciL with ⟨dvp, hcCi, hdvL⟩
      obtain ⟨hdrCi, _, hTagCi, _, _, hmCi⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcCi
      have hTag1 : hdrCi.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hTagCi)
      have hTag1_32 : hdrCi.tag.setWidth 32 = 1#32 := by rw [hTag1]; rfl
      dsimp only [Env.Spec.lkCinfoHasValueSpec, lkObjTagSpec]
      rw [ite_eq_right (by simp [hcCi.2.1])]
      refine ⟨hdrCi, _, by fperm hmCi, ?_⟩
      rw [ite_eq_left hTag1_32, ite_eq_right (by decide)]
      refine UnivTcDefEqDeltaWpBase.liveExprIn_const_ctorGet1 hinv hhd' fun usP hus => ?_
      refine ⟨0, UnivTcDefEqDeltaWpBase.liveList_lkListChainAt hinv hus, ?_⟩
      refine UnivTcDefEqDeltaWpBase.liveCInfoIn_lkCinfoNumLParamsSpec hinv (ci := .defnInfo dvE)
        ⟨dvp, hcCi, hdvL⟩ ?_
      simp only [LkConstInfo.toConstantVal, hlpE, List.length_nil]
      rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64), ite_eq_right hci0]
      refine ⟨cfgMs.st, cfgMs.rt, cfgMs.pool, _, by fperm hptrs, ?_⟩
      rcases hf0L with ⟨_, lsp, hcF, _, hls, _⟩
      have hlsp1 : lsp = 1#64 := hls; subst hlsp1
      refine liveCtor_ctorGetSpec hinv hcF (i := 1) (by simp) (by decide) ?_
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ite_eq_right (by decide)]
      rcases hdvL with ⟨_, valp, _, _, hcDv, _, hval, _⟩
      obtain ⟨_, _, _, _, _, hmDv⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcDv
      rw [array64_cons, array64_nil] at hmCi
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dvp + 8#64 + 8 = dvp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmDv
      refine ⟨hcCi.2.1, hdrCi, _, by fperm hmCi, ?_⟩
      rw [ite_eq_left (Or.inl hTag1)]
      refine ⟨dvp, valp, _, _, by fperm hmCi, by fperm hmDv, ?_⟩
      dsimp only [TypeChecker.EngineWpState.lkCps]
      rw [hvalE] at hval
      have hRval : RcReachMs cfgMs.R_env R H valp :=
        UnivTcTotalTermBase.rcReachMs_child_ctor
          (UnivTcTotalTermBase.rcReachMs_child_ctor hRci hcCi (by simp)) hcDv (by simp)
      rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
        nodes, hC0, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
        hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
        hch, hlp, hng, hngIdx, hmem⟩
      let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
      let R_tot0 := fun q => R_loc q + rcFull cfgMs.R_env R q
      have hRc0 : LkAlgHeapInvLe cfgMs.M H_real R_tot0 :=
        ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
      have hxL := liveExprIn_liveObjAtH hval
      have hxR : LkLiveObjAtH H_real valp :=
        hxL.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
          Or.inr (Or.inr ⟨o, hSub.1 _ _ ho⟩)
      have hpayWf := khd_twoZoneExt_payWf hmem
      refine lkAlgLe_inc hRc0 hxR hmem fun m' hle hRc' hm' => ?_
      have hEqR := khd_rcAdd1_eq R_loc cfgMs.R_env R valp
      have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN valp 1)
          (rcSupp (fun q => R_loc q + rcFull cfgMs.R_env (rcAdd1 R valp) q)) :=
        kfc_mpzOnReach_mono_roots (lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hmpzLe hxL)
          fun q hq => by
            by_cases hqx : q = valp
            · exact Or.inr hqx
            · left; rw [← hEqR] at hq; unfold rcSupp rcAdd1 at hq
              simp only [hqx, ↓reduceIte] at hq; exact hq
      let H'_sub := lkHeapReachPart (H_real.incAtN valp 1)
        (rcSupp (fun q => R_loc q + rcFull cfgMs.R_env (rcAdd1 R valp) q))
      have hSub' := lkHeapReachPart_strictSub hB'
      have hst' : MsStep cfgMs.R_env R H H'_sub :=
        kfc_strictSub_msStep hSub hle.to_on
          (fun q hq => by dsimp only [rcSupp, R_tot0] at hq ⊢; omega)
          (fun q hq => by dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega)
      have hv' : LiveExprIn H'_sub valp (kwPinEvalNbVal stubRet) :=
        liveExprIn_of_strictSub hSub' (TwoZoneReach.root (by
          simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
          (liveExprIn_mono hle (liveExprIn_mono (lkHeapStrictSub_le hSub) hval))
      have hI' : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H'_sub
        (rcAdd1 R valp)
          A F d kf m' :=
        akf_repack_sameCs_direct extMono hC0 hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
          hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle.to_on (hEqR ▸ hRc')
          hSub' hm'
      exact ⟨H'_sub, msStep_mask hst',
        (by rw [ite_eq_right (liveExprIn_ne_zero hval)]; exact hI'), fun _ => hv'⟩
  refine ⟨_, hLiftCore hUCore, ?_⟩
  rintro ⟨f, ⟨⟩⟩ m1 ⟨H1, hMs1, hI1, hf1⟩; dsimp only
  by_cases hf0 : f = 0#64
  · subst hf0; rw [ite_eq_left rfl] at hI1 ⊢
    exact hQ 0#64 H1 m1 hMs1 (fun _ => akf_inv_to_ms hI1) (fun h => absurd rfl h)
  · rw [ite_eq_right hf0] at hI1 ⊢
    have hfL1 := hf1 hf0
    have ht1 : LiveExprIn H1 t (akfCallExpr progNat fuelNat workCap) :=
      liveExprIn_mask_iff.mp (liveExprIn_msStep hMs1 (rcReachMs_mask_iff.mpr hRt)
        (liveExprIn_mask_iff.mpr ht))
    have hRt1 : RcReachMs cfgMs.R_env R H1 t := kf_rcReachMs_step (akf_inv_to_ms hm) hMs1 hRt
    have hNum := hLift (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
      (by decide) (by decide)
      (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m1 ∧ n = 5#64) (akf_inv_to_ms hI1)
        ht1 fun n hn _ _ _ => ⟨rfl, BitVec.eq_of_toNat_eq
          (by simpa [akfCallExpr, lkMkAppSpine, lkExprAppNumArgs] using hn)⟩)
    refine ⟨_, hNum, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m1b ⟨hm1b, rfl⟩; subst m1b; rw [ite_eq_right (by decide)]
    refine ⟨_, hLift (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
      (by decide) (by decide)
      (akf_u64VecAlloc_ok hI1 (by decide) fun raw m2 hAl => ?_), fun _ _ hp => hp⟩
    rcases hAl with ⟨rfl, hI2⟩ | ⟨capB, old, hd0, holdL, _, htok, hI2⟩
    · dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨_, hLift (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
        (by decide) (by decide)
        (akf_setErr_ok hI2 (by decide) fun m3 hI3 =>
          ⟨fun () m' => m' = m3,
            hLift (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (by decide) (by decide)
              (sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
                _ _ _ _ (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl])),
            fun () m4 hm4 => hm4 ▸ khds_decObj_inv (extInv := extInv) extMono extFramed hLift
              (akf_inv_to_ms hI3) fun H5 m5 hMs5 hI5 =>
                hQ 0#64 H5 m5 (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs5)
                  (fun _ => hI5) (fun h => absurd rfl h)⟩), fun _ _ hp => hp⟩
    · dsimp only; rw [ite_eq_right hd0]
      refine ⟨_, hLift (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64]) (by mext)
        (by decide) (by decide)
        (akf_u64VecFill_exact_ok (R_src := R) true hI2 ht1 hRt1 hd0 holdL
          (by simp [akfCallExpr, lkMkAppSpine, lkExprAppNumArgs]) (by decide)
          fun hd ptrs m3 hpl hhd _ hptrs1 hI3 => ?_), fun _ _ hp => hp⟩
      have htok' : BufTok A raw capB ptrs := fun h => by
        obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by rw [hpl, ← holdL]; exact h3, h4⟩
      dsimp only; rw [ite_eq_right (liveExprIn_ne_zero hhd)]
      refine ⟨_, hLift (ex := Extern.mk "lk_apply_rev_args" [i64, i64, i64, i64] [i64]) (by mext)
        (by decide) (by decide)
        (akf_applyRevArgs_spine_ok (extInv := extInv) extMono extFramed hI3 hd0
          (by rw [hpl]; decide) hfL1 rfl rfl hptrs1 (by rw [hpl]; exact Nat.le_refl _)
          fun out H4 m4 hMs4 hI4 hout => ?_), fun _ _ hp => hp⟩
      dsimp only
      by_cases ho0 : out = 0#64
      · subst ho0; rw [ite_eq_left rfl] at hI4 ⊢
        exact ⟨_, hLift (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
          (by decide) (by decide)
          (akf_setErr_ok hI4 (by decide) fun m5 hI5 =>
            ⟨_, hLift (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (by decide) (by decide)
              (akf_u64VecFree_ok extFramed htok' hI5 fun m6 hI6 =>
                khds_dec1_inv hLift (hQ 0#64 H4 m6
                  (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs4)
                  (fun _ => akf_inv_to_ms hI6) (fun h => absurd rfl h))), fun _ _ hp => hp⟩),
          fun _ _ hp => hp⟩
      · rw [ite_eq_right ho0] at hI4 ⊢
        exact ⟨_, hLift (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
          (by decide) (by decide)
          (akf_u64VecFree_ok extFramed htok' hI4 fun m5 hI5 =>
            khds_dec1_inv hLift (hQ out H4 m5
              (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs4)
              (fun h => absurd h ho0) fun _ => ⟨hI5, hout ho0⟩)), fun _ _ hp => hp⟩

private theorem dhc_isQuotInit_ms_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ1b : CodeSpecEnv} {kB : Nat}
    {cfg rawBase extInv H R A F d kf m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d kf m)
    (hQ : ∀ qi, Q (qi, ()) m) :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB
      "lk_env_is_quot_init" [i64] [i32] (cfg.envP, ()) m Q (fun _ _ _ _ => False) := by
  have hExtMem : ("lk_env_is_quot_init", [i64], [i32]) ∈
      lkSfTcEngineSccMod.externs.map Extern.sig := List.mem_of_elem_eq_true (by t_kernel_rfl)
  have hNotScc : "lk_env_is_quot_init" ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
    have hchk : (lkSfTcEngineSccMod.fns.map Fn.name).elem "lk_env_is_quot_init" = false :=
      by t_kernel_rfl
    intro hm0; rw [List.elem_eq_true_of_mem hm0] at hchk; cases hchk
  have hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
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
  have hQI : (semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) kB).Has
      "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec :=
    api.has_ext hExtMem hNotScc fun xs m0 Q0 X0 hs =>
      hL1 _ _ _ xs m0 Q0 X0
        (sfCanonΓL1_has_env_is_quot_init ro lkSfRtLiveMod_fns_nodup xs m0 Q0 X0 hs)
  rcases hm with ⟨_, _, mEnv, H_real, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  obtain ⟨Fe, hEqM⟩ : ∃ Fe, (Eq mEnv ⋆ Fe) m := ⟨_, by fperm hmem⟩
  have hCovM : (UnivTcCicUnifiedWpBase.lkEnvLiveMemVerCov H_real cfg.R_env cfg.envP cfg.envVer
      cfg.lkenv ⋆ Fe) m := sep_mono (fun _ h => h ▸ hmEnv.1) hEqM
  have hEnvM : (lkEnvLiveMem H_real cfg.envP cfg.lkenv ⋆ Fe) m :=
    sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM
  exact hQI (cfg.envP, ()) m Q _
    (UnivTcCicEnvWpBase.lkEnvLiveMem_to_sfIsQuotInit (X := fun _ _ _ _ => False) hEnvM
      fun qi _ => hQ qi)

/-- `lk_tc_whnf_core(tc, t, 0#32, cp)` (depth `6`) on ANY live app `t` headed by `.const fnNm us`
(not `Quot.lift`/`Quot.ind`/recursor) over `AkfTcInv`: returns `t` unchanged (preserving `AkfTcInv`
with empty `mWhnf`) or `0#64` on error (`SfTcMemSafeInvAtMemReachEx`)! Works for BOTH `cp = 1#32`
and `cp = 0#32`, and for BOTH `evalNativeBinRc` (`us = []`) and `Eq.{1}` (`us = [.succ .zero]`)! -/
theorem akf_whnfCore_appNonRec_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 3 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    {progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf t tE fnNm us cp m}
      {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfgMs.R_env R H t)
    (hn1 : 1 ≤ lkExprAppNumArgs tE) (hfn : lkExprGetAppFn tE = .const fnNm us)
    (hNotQ : fnNm ≠ lkStrName2 "Quot" "lift" ∧ fnNm ≠ lkStrName2 "Quot" "ind")
    (hNotRec : ∀ cinfo, cfgMs.lkenv.find? fnNm = some cinfo → ∀ rv, cinfo ≠ .recInfo rv)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (r ≠ 0#64 → r = t ∧ ∃ kf', kf' + 2 ≤ kf ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R t) A F d
          kf' m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 6 "lk_tc_whnf_core" [i64, i64, i32, i32] [i64]
      (cfgMs.tc, t, 0#32, cp, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := UnivMpzBoundLePart4.sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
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
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcWhnfCoreSpec (lkTcFullStepPrev Γext 5) (cfgMs.tc, t, 0#32, cp, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcWhnfCoreSpec, cWrapExpE, mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
    (ok = true → r = t ∧ ∃ kf', kf' + 2 ≤ kf ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R t) A F d
        kf' m1)
  refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
      lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcWhnfCoreSpec (lkTcFullStepPrev Γext 4)
      (cfgMs.rt, cfgMs.tc, t, false, decide (cp ≠ 0#32), ()) m Qln (fun _ _ _ _ => False)
    dsimp only [leanTcWhnfCoreSpec]
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnW),
      (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨4, by omega,
        lkTcFullRecEnv_whnfRem_intro hFnW ?_⟩⟩, fun _ _ hp => hp⟩
    change leanTcWhnfCoreCachedSpec (lkTcFullStepPrev Γext 3)
      (cfgMs.rt, cfgMs.tc, t, false, decide (cp ≠ 0#32), true, ()) m Qln (fun _ _ _ _ => False)
    dsimp only [leanTcWhnfCoreCachedSpec]
    refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => akf_tcErrCode_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
        fun _ m2 hI2 => ⟨H, msStep_refl _ _ _, (fun _ => akf_inv_to_ms hI2), fun h => by cases h⟩)
      fun kf1 m1 hkf1 hI1 => ?_
    have hTag5 : BitVec.ofNat 32 (lkExprTag tE) = 5#32 := by obtain ⟨f, a, rfl⟩ := htIsApp; rfl
    have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m1)
          (msReach_to_liveHeapInv (akf_inv_to_ms hI1)) ht ⟨hTag5, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m1b ⟨rfl, hm1b⟩; subst m1b
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [leanTcWhnfCoreAfterEasy]
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1c hm1c; subst m1c
    have hFind := hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_extra (by mem_extra_idx_dhc 32) _ _ _ _
        (akf_mapFind_whnfEmpty_ok hI1 ht
          (Q := fun (hit, ()) m2 => (hit = 0#64 ∨ hit = 2#64) ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf1 m2)
          fun _ _ h02 hI2 => ⟨h02, hI2⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64]) (by mext)
      hFind, ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m2 ⟨h02, hI2⟩
    by_cases h2 : hit = 2#64
    · rw [ite_eq_left h2]
      exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
        fun _ m3 hI3 => akf_recExit_ok hI3 fun m4 hI4 =>
          ⟨H, msStep_refl _ _ _, (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI4)),
            fun h => by cases h⟩
    · have hh0 : hit = 0#64 := h02.resolve_right h2; subst hh0
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only [leanTcWhnfCoreDisp]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      dsimp only [leanTcWhnfCoreApp, whnfCollectAppRevArgs]
      have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
        (by decide) (by decide)
        (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m2 ∧
            n.toNat = lkExprAppNumArgs tE ∧ n ≠ 0#64)
          (akf_inv_to_ms hI2) ht fun _ hn _ _ hne => ⟨rfl, hn, hne.mpr htIsApp⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
      rintro ⟨sz, ⟨⟩⟩ m2b ⟨hm2b, hszEq, hszNe0⟩; subst m2b; rw [ite_eq_right hszNe0]
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
          (by decide) (by decide)
          (akf_u64VecAlloc_ok hI2 hszNe0 fun raw m2c hAl => ?_)), fun _ _ hp => hp⟩
      rcases hAl with ⟨rfl, hI2c⟩ | ⟨capB, old, hd0, holdL, hszLe, htok, hI2c⟩
      · rw [ite_eq_left rfl]; dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
        exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2c
          fun _ m3 hI3 =>
            ⟨fun () m' => m' = m3,
              hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                  (by decide) (by decide) (sfMpzBoundLe_lift_asm
                    (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                    (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))),
              fun () m4 hm4 => hm4 ▸ khds_dec1_inv
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                (khds_recExit_inv (akf_inv_to_ms hI3) fun m5 hI5 =>
                  ⟨H, msStep_refl _ _ _, (fun _ => msReach_fuel_le (by omega) hI5),
                    fun h => by cases h⟩)⟩
      · rw [ite_eq_right hd0]
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
          (by mext) (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
            (by mext) (by decide) (by decide)
            (akf_u64VecFill_exact_ok true hI2c ht hRt hd0 holdL hszEq hszLe
              fun f0 ptrs m3 hpl hf0L hRf0 _ hI3 => ?_)), fun _ _ hp => hp⟩
        rw [hfn] at hf0L
        have htok' : BufTok A raw capB ptrs := fun h => by
          obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by rw [hpl, ← holdL]; exact h3, h4⟩
        dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right (liveExprIn_ne_zero hf0L)]
        -- `lean__tc_whnf_core` on `f0 = .const fnNm us` (tag 4 easy!) at depth 2
        let Qf : Post [.bool, i64, i32] := fun (okF, f, _, ()) m4 => ∃ H4,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) ∧
          (okF = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 R
            (bufA A raw capB) (bufF raw capB ptrs F) d kf1 m4) ∧
          (okF = true → f = f0 ∧ ∃ kf2, kf2 + 1 ≤ kf1 ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H4 (rcAdd1 R f0)
              (bufA A raw capB) (bufF raw capB ptrs F) d kf2 m4)
        refine ⟨Qf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
          (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨2, by omega,
            akf_leanWhnfCoreEasy_ok (extInv := extInv) extMono hLiftExt hI3 hf0L
              (Or.inr (Or.inl rfl))
              fun _ _ _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, fun h => akf_inv_to_ms (hF4 h), hT4⟩⟩⟩, ?_⟩
        rintro ⟨okF, f, _, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
        cases okF
        · simp only [↓reduceIte]
          exact ⟨fun () m5 => SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 R A F d kf1 m5,
            hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (by decide) (by decide) (sfMpzBoundLe_lift_asm
                  (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                  (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok' (hF4 rfl) extFramed
                    fun _ hI5 => hI5))),
            fun () m5 hI5 => khds_dec1_inv
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              (khds_recExit_inv hI5 fun m6 hI6 =>
                ⟨H4, hMs4, (fun _ => msReach_fuel_le (by omega) hI6), fun h => by cases h⟩)⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hEqF, kf2, hkf2, hI4⟩ := hT4 rfl; subst f
          have hf0L4 : LiveExprIn H4 f0 (.const fnNm us) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4 (rcReachMs_mask_iff.mpr hRf0)
              (liveExprIn_mask_iff.mpr hf0L))
          have hTag4 := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
            (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
              (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m4)
                (msReach_to_liveHeapInv (akf_inv_to_ms hI4)) hf0L4 ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag4, ?_⟩
          rintro ⟨_, ⟨⟩⟩ m4b ⟨rfl, hm4b⟩; subst m4b
          rw [ite_eq_right (by decide), ite_eq_left rfl]
          dsimp only [leanTcWhnfSameCont]
          rw [ite_eq_right (by decide), ite_eq_left (by decide)]
          have ht4 : LiveExprIn H4 t tE :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4 (rcReachMs_mask_iff.mpr hRt)
              (liveExprIn_mask_iff.mpr ht))
          have hRt4 : RcReachMs cfgMs.R_env (rcAdd1 R f0) H4 t :=
            heapReach_mono_root (fun q hq => by
              dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega) _
              (kf_rcReachMs_step (akf_inv_to_ms hm) hMs4 hRt)
          -- `lk_tc_reduce_recursor` (depth 3) → `0#64` (`m' = m4`)!
          let Qrec : Post [i64] := fun (rawRr, ()) m5 => rawRr = 0#64 ∧ m5 = m4
          refine ⟨Qrec, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLkR),
            (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨3, by omega,
              lkTcFullRecEnv_core_intro hFnLkR ?_⟩⟩, ?_⟩
          · change lkTcReduceRecursorSpec (lkTcFullStepPrev Γext 2)
              (cfgMs.tc, t, 0#32, if decide (cp ≠ 0#32) then 1#32 else 0#32, ()) m4 Qrec
              (fun _ _ _ _ => False)
            dsimp only [lkTcReduceRecursorSpec, cWrapExpOE, mTcRt]
            obtain ⟨Rr1, Rr2, hmr1, hmr2⟩ := khds_tcStRt (akf_inv_to_ms hI4)
            refine ⟨cfgMs.st, Rr1, hmr1, cfgMs.rt, Rr2, hmr2, ?_⟩
            let QlnR : Post [.bool, .bool, i64, i32] := fun (ok, hasV, _, _, ()) m5 =>
              ok = true ∧ hasV = false ∧ m5 = m4
            refine ⟨QlnR, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLnR),
              (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
                lkTcFullRecEnv_core_intro hFnLnR ?_⟩⟩, ?_⟩
            · change leanTcReduceRecursorSpec (lkTcFullStepPrev Γext 1)
                (cfgMs.rt, cfgMs.tc, t, false, decide ((if decide (cp ≠ 0#32) then 1#32 else 0#32)
                  ≠ 0#32), ()) m4 QlnR (fun _ _ _ _ => False)
              dsimp only [leanTcReduceRecursorSpec]
              have hDoInd : TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 1)
                  "lean__tc_inductive_reduce_rec" [i64, i64, i64, .bool, .bool]
                  [.bool, .bool, i64, i32]
                  (cfgMs.rt, cfgMs.tc, t, false,
                   decide ((if decide (cp ≠ 0#32) then 1#32 else 0#32) ≠ 0#32), ()) QlnR m4 := by
                refine ⟨QlnR, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_recRem hFnIR),
                  (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
                    lkTcFullRecEnv_recRem_intro hFnIR ?_⟩⟩, fun _ _ hp => hp⟩
                change leanTcInductiveReduceRecSpec (lkTcFullStepPrev Γext 0)
                  (cfgMs.rt, cfgMs.tc, t, false,
                   decide ((if decide (cp ≠ 0#32) then 1#32 else 0#32) ≠ 0#32), ()) m4 QlnR
                  (fun _ _ _ _ => False)
                dsimp only [leanTcInductiveReduceRecSpec]
                have hGf := hLiftExt (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
                  (by mext) (by decide) (by decide)
                  (msReach_getAppFn_ok (Q := fun (f, ()) m' => m' = m4 ∧
                      LiveExprIn H4 f (.const fnNm us))
                    (akf_inv_to_ms hI4) ht4 hRt4 fun _ _ hfl => ⟨rfl, hfn ▸ hfl⟩)
                refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
                  (by mext) hGf, ?_⟩
                rintro ⟨recFn, ⟨⟩⟩ m4c ⟨hm4c, hrfL⟩; subst m4c
                have hTg := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
                  (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                    (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m4)
                      (msReach_to_liveHeapInv (akf_inv_to_ms hI4)) hrfL ⟨rfl, rfl⟩))
                refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTg, ?_⟩
                rintro ⟨_, ⟨⟩⟩ m4d ⟨rfl, hm4d⟩; subst m4d; rw [ite_eq_right (by decide)]
                rcases hrfL with ⟨nmp, _, hcRf, hnmRf, _, _⟩
                have hG0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
                  (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                    (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmp ∧ m' = m4)
                      (msReach_to_liveHeapInv (akf_inv_to_ms hI4)) hcRf (i := 0) (by simp)
                      (by decide) ⟨rfl, rfl⟩))
                refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
                  hG0, ?_⟩
                rintro ⟨rNm, ⟨⟩⟩ m4e ⟨rfl, hm4e⟩; subst m4e
                dsimp only [recTcFindCinfo]
                obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4⟩ :=
                  khds_tcStEnv (akf_inv_to_ms hI4)
                refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩
                dsimp only; rw [ite_eq_left cfgMs.envPNe]
                refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
                have hFc := hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64])
                  (by mext) (by decide) (by decide)
                  (khd_envFind_ok (Q := fun (ci, ()) m' => m' = m4 ∧
                    (ci ≠ 0#64 → ∃ cinfo, LiveCInfoIn H4 ci cinfo ∧
                      cfgMs.lkenv.find? fnNm = some cinfo))
                    (akf_inv_to_ms hI4) ⟨Re2, hme2⟩ hnmRf fun _ hci =>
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
                    (hEnvOps.cinfoIsRec_ok ⟨H4, akf_inv_to_ms hI4, rfl⟩
                      (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL)
                      (Q := fun (r, ()) m' => r = 0#32 ∧ m' = m4)
                      fun r hr => ⟨Classical.byContradiction fun hrNe => by
                        obtain ⟨rv, hEq⟩ := hr hrNe; exact hNotRec cinfo hfind rv hEq, rfl⟩)
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32])
                    (by mext) hIsRec, ?_⟩
                  rintro ⟨_, ⟨⟩⟩ m4g ⟨rfl, hm4g⟩; subst m4g; rw [ite_eq_left rfl]
                  exact ⟨rfl, rfl, rfl⟩
              obtain ⟨Re1, Re2, _, _, hme1, hme2, _, _⟩ := khds_tcStEnv (akf_inv_to_ms hI4)
              refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩
              dsimp only; rw [ite_eq_left cfgMs.envPNe]
              have hQI := dhc_isQuotInit_ms_ok api ro (Ψ1b := Ψ1b) (kB := kB) (akf_inv_to_ms hI4)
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
                        LiveExprIn H4 f (.const fnNm us))
                      (akf_inv_to_ms hI4) ht4 hRt4 fun _ _ hfl => ⟨rfl, hfn ▸ hfl⟩)
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64])
                    (by mext) hGf, ?_⟩
                  rintro ⟨qFn, ⟨⟩⟩ m4d ⟨hm4d, hqfL⟩; subst m4d
                  have hTg := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext)
                    (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m4)
                        (msReach_to_liveHeapInv (akf_inv_to_ms hI4)) hqfL ⟨rfl, rfl⟩))
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTg, ?_⟩
                  rintro ⟨_, ⟨⟩⟩ m4e ⟨rfl, hm4e⟩; subst m4e; rw [ite_eq_right (by decide)]
                  rcases hqfL with ⟨nmp, _, hcQf, hnmQf, _, _⟩
                  have hG0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
                    (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmp ∧ m' = m4)
                        (msReach_to_liveHeapInv (akf_inv_to_ms hI4)) hcQf (i := 0) (by simp)
                        (by decide) ⟨rfl, rfl⟩))
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
                    hG0, ?_⟩
                  rintro ⟨qNm, ⟨⟩⟩ m4f ⟨rfl, hm4f⟩; subst m4f
                  have hQN := hLiftExt (ex := Extern.mk "lk_tc_is_quot_name" [i64] [i32])
                    (by mext) (by decide) (by decide)
                    (UnivV2LiveKissatHitDefEqOps.khd_isQuotName_sem_ok (akf_inv_to_ms hI4) hnmQf
                      (Q := fun (qk, ()) m' => qk ≠ 2#32 ∧ qk ≠ 3#32 ∧ m' = m4)
                      fun qk h2 h3 => ⟨fun h => hNotQ.1 (h2.mp h), fun h => hNotQ.2 (h3.mp h), rfl⟩)
                  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_quot_name" [i64] [i32])
                    (by mext) hQN, ?_⟩
                  rintro ⟨qk, ⟨⟩⟩ m4g ⟨hq2, hq3, hm4g⟩; subst m4g
                  rw [ite_eq_left ⟨hq2, hq3⟩]; exact ⟨rfl, rfl, rfl⟩
                · rintro ⟨_, _, _, _, ⟨⟩⟩ m4d ⟨rfl, rfl, hm4d⟩; subst m4d
                  dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; exact hDoInd
              · rw [ite_eq_right hqi0]; exact hDoInd
            · rintro ⟨_, _, _, _, ⟨⟩⟩ m5 ⟨rfl, rfl, hm5⟩; subst m5
              simp only [Bool.true_eq_false, ↓reduceIte]
              exact ⟨rfl, rfl⟩
          · rintro ⟨_, ⟨⟩⟩ m5 ⟨rfl, hm5⟩; subst m5
            dsimp only [mAdoptTcOptRes]
            refine khd_rdErr (akf_inv_to_ms hI4) fun err4 => ?_
            by_cases he4 : err4 ≠ 0#32
            · rw [ite_eq_left he4, ite_eq_right (by decide)]
              exact khds_decObj_inv (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                (akf_inv_to_ms hI4) fun H5 m5 hMs5 hI5 =>
                  ⟨fun () m6 => SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H5 R A F d kf2 m6,
                    hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                      (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                        (by decide) (by decide) (sfMpzBoundLe_lift_asm
                          (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                          (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok' hI5 extFramed
                            fun _ hI6 => hI6))),
                    fun () m6 hI6 => khds_dec1_inv
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      (khds_recExit_inv hI6 fun m7 hI7 =>
                        ⟨H5, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs4 hMs5,
                          (fun _ => msReach_fuel_le (by omega) hI7), fun h => by cases h⟩)⟩
            · rw [ite_eq_right he4, ite_eq_left rfl]
              refine ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
                  (akf_inc_ok (extInv := extInv) extMono hI4 (liveExprIn_liveObjAtH ht4)
                    fun H5 m5 hMs5 hI5 => ?_)),
                fun _ _ hp => hp⟩
              have hSw : rcAdd1 (rcAdd1 R f0) t = rcAdd1 (rcAdd1 R t) f0 := by
                funext q; dsimp only [rcAdd1]; split <;> split <;> omega
              rw [hSw] at hI5
              exact akf_decObj_ok (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI5
                fun H6 m6 hMs6 hI6 =>
                  ⟨fun () m7 => AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
                    extInv H6 (rcAdd1 R t)
                    A F d kf2 m7,
                    hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                      (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                        (by decide) (by decide) (akf_u64VecFree_ok extFramed htok' hI6
                          fun _ hI7 => hI7)),
                    fun () m7 hI7 => kf_dec1_ok
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      (akf_recExit_ok hI7 fun m8 hI8 =>
                        ⟨H6, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs4
                          (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI4) (msStep_weaken_add1 hMs5)
                            (msStep_weaken_add1 hMs6)),
                          (fun h => by cases h),
                          fun _ => ⟨rfl, kf2, by omega, hI8⟩⟩)⟩
  · rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]
      exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
        fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hEqR, kf', hkf', hI1⟩ := hT1 rfl; subst r
      exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        (hQ t H1 m1 hMs1 (fun h => absurd h (liveExprIn_ne_zero ht))
          fun _ => ⟨rfl, kf', hkf', hI1⟩)

/-- **5-λ Beta Reduction in `lk_tc_whnf_core(tc, out, 0#32, 1#32)` at Unrestricted `kf`**
(depth `6`): for ANY live 5-arg app `out` headed by `kwPinEvalNbVal stubRet` (`lkExprGetAppFn outE =
kwPinEvalNbVal stubRet ∧ lkExprAppNumArgs outE = 5`), peels all 5 `.lam`s in ONE
    `leanTcWhnfBetaLoop`,
instantiates `.lit (.natVal stubRet)` → `.lit (.natVal stubRet)`, and returns `r` with `LiveExprIn
    H' r
(.lit (.natVal stubRet))` preserving `AkfTcInv`! -/
theorem akf_whnfCore_evalNbBeta_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB : minFloor + 3 * stepCost ≤ kB) (hkb : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf t tE m} {Q :
      Post [i64]}
    (hM0 : cfgMs.M = 0)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfgMs.R_env R H t)
    (hfn : lkExprGetAppFn tE = kwPinEvalNbVal stubRet) (hn5 : lkExprAppNumArgs tE = 5)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (r ≠ 0#64 → LiveExprIn H' r (.lit (.natVal stubRet)) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 6 "lk_tc_whnf_core" [i64, i64, i32, i32] [i64]
      (cfgMs.tc, t, 0#32, 1#32, ()) m Q (fun _ _ _ _ => False) := by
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
  have hFnLk : lk_tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_whnf_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnW : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by dsimp only [lkTcWhnfRemFns]; mfn
  have htIsApp : ∃ fE aE, tE = .app fE aE := by
    cases tE with | app f a => exact ⟨f, a, rfl⟩ | _ => simp [lkExprAppNumArgs] at hn5
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcWhnfCoreSpec (lkTcFullStepPrev Γext 5) (cfgMs.tc, t, 0#32, 1#32, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [lkTcWhnfCoreSpec, cWrapExpE, mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
    (ok = true → r ≠ 0#64 ∧ LiveExprIn H1 r (.lit (.natVal stubRet)) ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R r) A F d
        kf m1)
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
    refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => akf_tcErrCode_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
        fun _ m2 hI2 => ⟨H, msStep_refl _ _ _, (fun _ => akf_inv_to_ms hI2), fun h => by cases h⟩)
      fun kf1 m1 hkf1 hI1 => ?_
    have hTag5 : BitVec.ofNat 32 (lkExprTag tE) = 5#32 := by obtain ⟨f, a, rfl⟩ := htIsApp; rfl
    have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 5#32 ∧ m' = m1)
          (msReach_to_liveHeapInv (akf_inv_to_ms hI1)) ht ⟨hTag5, rfl⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m1b ⟨rfl, hm1b⟩; subst m1b
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [leanTcWhnfCoreAfterEasy]
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1c hm1c; subst m1c
    have hFind := hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_extra (by mem_extra_idx_dhc 32) _ _ _ _
        (akf_mapFind_whnfEmpty_ok hI1 ht
          (Q := fun (hit, ()) m2 => (hit = 0#64 ∨ hit = 2#64) ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf1 m2)
          fun _ _ h02 hI2 => ⟨h02, hI2⟩))
    refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64]) (by mext)
      hFind, ?_⟩
    rintro ⟨hit, ⟨⟩⟩ m2 ⟨h02, hI2⟩
    by_cases h2 : hit = 2#64
    · rw [ite_eq_left h2]
      exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2
        fun _ m3 hI3 => akf_recExit_ok hI3 fun m4 hI4 =>
          ⟨H, msStep_refl _ _ _, (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI4)),
            fun h => by cases h⟩
    · have hh0 : hit = 0#64 := h02.resolve_right h2; subst hh0
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only [leanTcWhnfCoreDisp]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      dsimp only [leanTcWhnfCoreApp, whnfCollectAppRevArgs]
      have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext)
        (by decide) (by decide)
        (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m2 ∧ n = 5#64)
          (akf_inv_to_ms hI2) ht fun n hn _ _ _ =>
            ⟨rfl, BitVec.eq_of_toNat_eq (by rw [hn, hn5]; rfl)⟩)
      refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2b ⟨hm2b, rfl⟩; subst m2b; rw [ite_eq_right (by decide)]
      refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_alloc" [i64, i64, i64] [i64]) (by mext)
          (by decide) (by decide)
          (akf_u64VecAlloc_ok hI2 (by decide) fun raw m2c hAl => ?_)), fun _ _ hp => hp⟩
      rcases hAl with ⟨rfl, hI2c⟩ | ⟨capB, old, hd0, holdL, _, htok, hI2c⟩
      · rw [ite_eq_left rfl]; dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
        exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI2c
          fun _ m3 hI3 =>
            ⟨fun () m' => m' = m3,
              hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                  (by decide) (by decide) (sfMpzBoundLe_lift_asm
                    (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                    (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))),
              fun () m4 hm4 => hm4 ▸ khds_dec1_inv
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                (khds_recExit_inv (akf_inv_to_ms hI3) fun m5 hI5 =>
                  ⟨H, msStep_refl _ _ _, (fun _ => msReach_fuel_le (by omega) hI5),
                    fun h => by cases h⟩)⟩
      · rw [ite_eq_right hd0]
        refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
          (by mext) (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_fill_rev" [i64, i64, i64] [i64])
            (by mext) (by decide) (by decide)
            (akf_u64VecFill_exact_ok true hI2c ht hRt hd0 holdL (by rw [hn5]; rfl) (by decide)
              fun f0 ptrs m3 hpl hf0L hRf0 hptrs hI3 => ?_)), fun _ _ hp => hp⟩
        rw [hfn] at hf0L
        have htok' : BufTok A raw capB ptrs := fun h => by
          obtain ⟨h1, h2, h3, h4⟩ := htok h; exact ⟨h1, h2, by rw [hpl, ← holdL]; exact h3, h4⟩
        dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right (liveExprIn_ne_zero hf0L)]
        -- `lean__tc_whnf_core` on `f0 = kwPinEvalNbVal stubRet` (tag 6 `.lam`, easy!) at depth 2
        let Qf : Post [.bool, i64, i32] := fun (okF, f, _, ()) m4 => ∃ H4,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) ∧
          (okF = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 R
            (bufA A raw capB) (bufF raw capB ptrs F) d kf1 m4) ∧
          (okF = true → f = f0 ∧ ∃ kf2, kf2 + 1 ≤ kf1 ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H4 (rcAdd1 R f0)
              (bufA A raw capB) (bufF raw capB ptrs F) d kf2 m4)
        refine ⟨Qf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
          (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨2, by omega,
            akf_leanWhnfCoreEasy_ok (extInv := extInv) extMono hLiftExt hI3 hf0L
              (Or.inr (Or.inr (Or.inl rfl)))
              fun _ _ _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, fun h => akf_inv_to_ms (hF4 h), hT4⟩⟩⟩, ?_⟩
        rintro ⟨okF, f, _, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
        cases okF
        · simp only [↓reduceIte]
          exact ⟨fun () m5 => SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4 R A F d kf1 m5,
            hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                (by decide) (by decide) (sfMpzBoundLe_lift_asm
                  (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                  (UnivMpzBoundLePart2.msReach_u64VecFree_spec_pub htok' (hF4 rfl) extFramed
                    fun _ hI5 => hI5))),
            fun () m5 hI5 => khds_dec1_inv
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              (khds_recExit_inv hI5 fun m6 hI6 =>
                ⟨H4, hMs4, (fun _ => msReach_fuel_le (by omega) hI6), fun h => by cases h⟩)⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hEqF, kf2, hkf2, hI4⟩ := hT4 rfl; subst f
          have hf0L4 : LiveExprIn H4 f0 (kwPinEvalNbVal stubRet) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4 (rcReachMs_mask_iff.mpr hRf0)
              (liveExprIn_mask_iff.mpr hf0L))
          have hTag6 := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
            (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
              (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 6#32 ∧ m' = m4)
                (msReach_to_liveHeapInv (akf_inv_to_ms hI4)) hf0L4 ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag6, ?_⟩
          rintro ⟨_, ⟨⟩⟩ m4b ⟨rfl, hm4b⟩; subst m4b; rw [ite_eq_left rfl]
          -- Unpack the 5 nested lambdas of `kwPinEvalNbVal stubRet` down to `.lit (.natVal
          -- stubRet)`!
          rcases hf0L4 with ⟨_, _, b1, hc1, _, _, hb1⟩
          have hb1_keep := hb1
          rcases hb1 with ⟨_, _, b2, hc2, _, _, hb2⟩
          have hb2_keep := hb2
          rcases hb2 with ⟨_, _, b3, hc3, _, _, hb3⟩
          have hb3_keep := hb3
          rcases hb3 with ⟨_, _, b4, hc4, _, _, hb4⟩
          have hb4_keep := hb4
          rcases hb4 with ⟨_, _, b5, hc5, _, _, hb5⟩
          have hinv4 := msReach_to_liveHeapInv (akf_inv_to_ms hI4)
          -- Helper for 1 `leanTcWhnfBetaLoop` step (when body is a `.lam` and `mCnt < 5`)
          have hLamStep : ∀ {p np0 dp0 b : BitVec 64} {sc0 : List UInt8} {n0 d0 b0 bi0},
              LkTwoZoneCtor H4 LkPersistMap.empty p 6 [np0, dp0, b] sc0 →
              LiveExprIn H4 b (.lam n0 d0 b0 bi0) →
              ∀ {mCnt : BitVec 64} {nK : Nat} {K : BitVec 64 → BitVec 64 → Mem 64 → Prop},
                mCnt.ult 5#64 = true →
                leanTcWhnfBetaLoop (lkTcFullStepPrev Γext 3) 5#64 K nK b (mCnt + 1#64) m4 →
                leanTcWhnfBetaLoop (lkTcFullStepPrev Γext 3) 5#64 K (nK + 1) p mCnt m4 := by
            intro p np0 dp0 b sc0 n0 d0 b0 bi0 hcp hb mCnt nK K hlt hnext
            dsimp only [leanTcWhnfBetaLoop]
            have hG := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
              (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
                (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = b ∧ m' = m4) hinv4 hcp (i := 2)
                  (by simp) (by decide) ⟨rfl, rfl⟩))
            refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hG, ?_⟩
            rintro ⟨b', ⟨⟩⟩ m4' ⟨hbEq, hm4'⟩; dsimp only at hbEq; subst b'; subst m4'
            have hT := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
              (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 6#32 ∧ m' = m4) hinv4 hb
                  ⟨rfl, rfl⟩))
            refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hT, ?_⟩
            rintro ⟨_, ⟨⟩⟩ m4'' ⟨rfl, hm4''⟩; subst m4''; rw [ite_eq_left ⟨rfl, hlt⟩]
            refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hG, ?_⟩
            rintro ⟨b'', ⟨⟩⟩ m4''' ⟨hbEq', hm4'''⟩; dsimp only at hbEq'; subst b''; subst m4'''
            exact hnext
          -- 5 loop iterations: `mCnt = 1 → 2 → 3 → 4 → 5`, ending at `curF = b4, mCnt = 5#64`!
          refine ⟨5, hLamStep hc1 hb1_keep (by decide) (hLamStep hc2 hb2_keep (by decide)
            (hLamStep hc3 hb3_keep (by decide) (hLamStep hc4 hb4_keep (by decide) ?_)))⟩
          -- Final loop iteration at `curF = b4, mCnt = 5#64`: `5 < 5` is false → beta cont!
          dsimp only [leanTcWhnfBetaLoop]
          have hG5 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext)
            (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
              (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = b5 ∧ m' = m4) hinv4 hc5 (i := 2)
                (by simp) (by decide) ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hG5, ?_⟩
          rintro ⟨b5', ⟨⟩⟩ m4c ⟨hb5Eq, hm4c⟩; dsimp only at hb5Eq; subst b5'; subst m4c
          have hT9 := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
            (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
              (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 9#32 ∧ m' = m4) hinv4 hb5
                ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hT9, ?_⟩
          rintro ⟨_, ⟨⟩⟩ m4d ⟨rfl, hm4d⟩; subst m4d
          rw [ite_eq_right (by decide)]
          -- `leanTcWhnfBetaCont`: `instantiate(b5, 5, raw)` → `apply_rev_args(inst, raw, 0)` →
          -- `whnf_core_cached(.lit (.natVal stubRet))` → `.lit (.natVal stubRet)`!
          dsimp only [leanTcWhnfBetaCont]
          refine ⟨_, hLiftP (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hG5, ?_⟩
          rintro ⟨b5'', ⟨⟩⟩ m4e ⟨hb5Eq', hm4e⟩; dsimp only at hb5Eq'; subst b5''; subst m4e
          have hSum5 : (1#64 + 1#64 + 1#64 + 1#64 + 1#64 : BitVec 64) = 5#64 := rfl
          have hSub5 : (5#64 : BitVec 64) - 5#64 = 0#64 := rfl
          have hOff0 : raw + 0#64 * 8#64 = raw := by simp
          rw [hSum5, hSub5, hOff0]
          have hPtLive : ∃ argEs, LkExprListLiveBvr H4 argEs ptrs := by
            have hAll : ∀ p ∈ ptrs, ∃ aE, LiveExprIn H4 p aE := fun p hp => by
              obtain ⟨aE, haL, haR⟩ := hptrs p hp
              exact ⟨aE, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                (rcReachMs_mask_iff.mpr haR) (liveExprIn_mask_iff.mpr haL))⟩
            have hmk : ∀ ps : List (BitVec 64), (∀ p ∈ ps, ∃ aE, LiveExprIn H4 p aE) →
                ∃ argEs, LkExprListLiveBvr H4 argEs ps := fun ps => by
              induction ps with
              | nil => intro _; exact ⟨[], trivial⟩
              | cons p ps ih =>
                intro h
                obtain ⟨aE, ha⟩ := h p List.mem_cons_self
                obtain ⟨es, hes⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
                exact ⟨aE :: es, ha, hes⟩
            exact hmk ptrs hAll
          obtain ⟨argEs, hzip⟩ := hPtLive
          refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_instantiate" [i64, i64, i64, i64] [i64])
            (by mext) (hLiftExt (ex := Extern.mk "lk_expr_instantiate" [i64, i64, i64, i64] [i64])
              (by mext) (by decide) (by decide)
              (akf_inst_ok hM0 hI4 extMono extFramed hd0 (by omega) hb5 hzip
                (by simpa using hpl.symm) fun inst H5 m5 hMs45 hI5 hInstL => ?_)),
            fun _ _ hp => hp⟩
          have hMs05 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
            khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs4 (msStep_weaken_add1 hMs45)
          dsimp only [mAdoptExpr]
          by_cases hi0 : inst = 0#64
          · subst hi0; rw [ite_eq_left rfl] at hI5 ⊢
            exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
              hI5 fun _ m6 hI6 => akf_decObj_ok (extInv := extInv) extMono extFramed
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6
                fun H7 m7 hMs67 hI7 =>
                  ⟨fun () m8 => AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
                    extInv H7 R A F d kf2 m8,
                    hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                      (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                        (by decide) (by decide) (akf_u64VecFree_ok extFramed htok' hI7
                          fun _ hI8 => hI8)),
                    fun () m8 hI8 => kf_dec1_ok
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                      (akf_recExit_ok hI8 fun m9 hI9 =>
                        ⟨H7, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs05 hMs67,
                          (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI9)),
                          fun h => by cases h⟩)⟩
          · rw [ite_eq_right hi0] at hI5 ⊢
            have hInstLit : LiveExprIn H5 inst (.lit (.natVal stubRet)) := by
              simpa [LkExpr.instantiatePure] using hInstL hi0
            -- `lk_apply_rev_args(rt, inst, raw, 0#64)` → `inst` (0-step identity)!
            refine ⟨fun (a, ()) m' => a = inst ∧ m' = m5,
              hLiftP (ex := Extern.mk "lk_apply_rev_args" [i64, i64, i64, i64] [i64]) (by mext)
                (hLiftExt (ex := Extern.mk "lk_apply_rev_args" [i64, i64, i64, i64] [i64])
                  (by mext) (by decide) (by decide) (akf_applyRevArgs_zero_ok ⟨rfl, rfl⟩)), ?_⟩
            rintro ⟨appRaw, ⟨⟩⟩ m5a ⟨hEqA, hm5a⟩; subst appRaw; subst m5a
            dsimp only [mAdoptExpr]; rw [ite_eq_right hi0]
            -- `lean__tc_whnf_core_cached(rt, tc, inst, false, true, false)` (depth 1): tag 9 easy!
            let Qwb : Post [.bool, i64, i32] := fun (okB, rB, _, ()) m6 => ∃ H6,
              MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R f0) inst) (lkHeapMaskTwoZone H5)
                (lkHeapMaskTwoZone H6) ∧
              (okB = false → AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
                H6
                (rcAdd1 (rcAdd1 R f0) inst) (bufA A raw capB) (bufF raw capB ptrs F) d kf2 m6) ∧
              (okB = true → rB = inst ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs
                rawBase extInv H6
                (rcAdd1 (rcAdd1 (rcAdd1 R f0) inst) inst)
                (bufA A raw capB) (bufF raw capB ptrs F) d kf2 m6)
            refine ⟨Qwb, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_whnfRem hFnW),
              (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨1, by omega,
                lkTcFullRecEnv_whnfRem_intro hFnW ?_⟩⟩, ?_⟩
            · change leanTcWhnfCoreCachedSpec (lkTcFullStepPrev Γext 0)
                (cfgMs.rt, cfgMs.tc, inst, false, true, false, ()) m5 Qwb (fun _ _ _ _ => False)
              dsimp only [leanTcWhnfCoreCachedSpec]
              refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h =>
                hLiftP hex (hLiftExt hex h1 h2 h)) hI5
                (fun m6 hI6 => akf_tcErrCode_ok (fun {_} hex h1 h2 {_ _ _} h =>
                  hLiftP hex (hLiftExt hex h1 h2 h)) hI6 (by decide) fun _ m7 hI7 =>
                    ⟨H5, msStep_refl _ _ _, fun _ => hI7, fun h => by cases h⟩)
                fun kf3 m6 hkf3 hI6 => ?_
              have hT9i := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
                (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
                  (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 9#32 ∧ m' = m6)
                    (msReach_to_liveHeapInv (akf_inv_to_ms hI6)) hInstLit ⟨rfl, rfl⟩))
              refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hT9i, ?_⟩
              rintro ⟨_, ⟨⟩⟩ m6a ⟨rfl, hm6a⟩; subst m6a; rw [ite_eq_left (by decide)]
              refine ⟨_, hLiftP (ex := Extern.mk "lk_inc" [i64] []) (by mext)
                (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
                  (akf_inc_ok (extInv := extInv) extMono hI6 (liveExprIn_liveObjAtH hInstLit)
                    fun H7 m7 hMs7 hI7 =>
                      akf_recExit_ok hI7 fun m8 hI8 =>
                        ⟨H7, hMs7, (fun h => by cases h),
                          fun _ => ⟨rfl, akf_inv_fuel_le (by omega) hI8⟩⟩)), fun _ _ hp => hp⟩
            · rintro ⟨okB, rB, _, ⟨⟩⟩ m6 ⟨H6, hMs56, hFB, hTB⟩
              cases okB
              · simp only [↓reduceIte]
                exact akf_decObj_ok (extInv := extInv) extMono extFramed
                  (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hFB rfl)
                  fun H7 m7 hMs67 hI7 => kf_dec1_ok
                    (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    (akf_decObj_ok (extInv := extInv) extMono extFramed
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
                      fun H8 m8 hMs78 hI8 =>
                        ⟨fun () m9 => AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs
                          rawBase extInv H8 R A F d kf2
                          m9,
                         hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                           (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                             (by mext) (by decide) (by decide)
                             (akf_u64VecFree_ok extFramed htok' hI8 fun _ hI9 => hI9)),
                         fun () m9 hI9 => kf_dec1_ok
                           (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                           (akf_recExit_ok hI9 fun m10 hI10 =>
                             ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs05
                               (dhc_msStep_mask_trans_sub (akf_inv_to_ms hI5)
                                 (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)
                                 (msStep_weaken_add1 (msStep_weaken_add1 hMs56))
                                 (kf_msStep_trans_add2 (akf_inv_to_ms (hFB rfl))
                                   (msStep_weaken_add1 hMs67) hMs78)),
                               (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI10)),
                               fun h => by cases h⟩)⟩)
              · simp only [Bool.true_eq_false, ↓reduceIte]
                obtain ⟨hEqRB, hI6⟩ := hTB rfl; subst rB
                exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                  (kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                    (akf_decObj_ok (extInv := extInv) extMono extFramed
                      (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI6
                      fun H7 m7 hMs67 hI7 => kf_dec1_ok
                        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
                        (by
                          have hSw : rcAdd1 (rcAdd1 R f0) inst = rcAdd1 (rcAdd1 R inst) f0 := by
                            funext q; dsimp only [rcAdd1]; split <;> split <;> omega
                          rw [hSw] at hI7
                          exact akf_decObj_ok (extInv := extInv) extMono extFramed
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) hI7
                            fun H8 m8 hMs78 hI8 =>
                              ⟨fun () m9 => AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs
                                rawBase extInv H8
                                (rcAdd1 R inst) A F d kf2 m9,
                               hLiftP (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
                                 (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] [])
                                   (by mext) (by decide) (by decide)
                                   (akf_u64VecFree_ok extFramed htok' hI8 fun _ hI9 => hI9)),
                               fun () m9 hI9 => by
                                 dsimp only [leanTcWhnfCoreCacheStore]
                                 rw [ite_eq_right (by decide)]
                                 exact akf_recExit_ok hI9 fun m10 hI10 =>
                                   have hMs58 : MsStep cfgMs.R_env (rcAdd1 R inst)
                                       (lkHeapMaskTwoZone H5) (lkHeapMaskTwoZone H8) := by
                                     have hSw' : rcAdd1 (rcAdd1 R f0) inst =
                                         rcAdd1 (rcAdd1 R inst) f0 := hSw
                                     exact khd_msStep_mask_trans_add1 (hSw' ▸ akf_inv_to_ms hI5)
                                       (msStep_weaken_add1 (hSw' ▸ hMs56))
                                       (dhc_msStep_mask_trans_sub (akf_inv_to_ms hI6)
                                         (fun q hq => by
                                           unfold rcSupp rcFull rcAdd1 at hq ⊢; omega)
                                         (msStep_weaken_add1 (hSw' ▸ hMs67)) hMs78)
                                   ⟨H8, khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs05
                                     (msStep_weaken_add1 hMs58),
                                    (fun h => by cases h),
                                    fun _ => ⟨hi0, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs58
                                      (TwoZoneReach.root (by
                                        simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                                      (liveExprIn_mask_iff.mpr hInstLit)),
                                      akf_inv_fuel_le (by omega) hI10⟩⟩⟩)))
  · rintro ⟨ok, r, _, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]
      exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
        fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hr0, hrL, hI1⟩ := hT1 rfl
      exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP hex (hLiftExt hex h1 h2 h))
        (hQ r H1 m1 hMs1 (fun h => absurd h hr0) fun _ => ⟨hrL, hI1⟩)

end

#assert_std3 akf_inst_ok
#assert_std3 akf_applyRevArgs_zero_ok
#assert_std3 akf_applyRevArgs_spine_ok
#assert_std3 akf_offsetUndef_litApp_ok
#assert_std3 akf_unfoldAppSpine_evalNb_ok
#assert_std3 akf_whnfCore_appNonRec_ok
#assert_std3 akf_whnfCore_evalNbBeta_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksHitCore
