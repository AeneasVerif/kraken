/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatToCicWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3c
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqSteps
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 5:
  `UInt64` Live Unfold & Leaf Inference / `is_prop` / `proof_irrel` / Fallback Helpers
  (`SingleFile/UnivV2ArbCircuitDeclHooksTcCheck`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves the live-hooks `UInt64` unfold and leaf-level TC helpers over `AkfTcInv` + LIVE Kissat
`SfV2KissatSoundExtInv` (`hooks ≠ 0#64`) feeding `TcDefEq` and `TcApps`:
1. **`akf_unfoldDef_u64_ok`**: real compiled `lk_tc_unfold_definition(tc, UInt64)` under LIVE
   Kissat hooks (`lk_tc_accel_dispatch` tag `4#8 ≠ 5#8` fast reject + `lk_tc_unfold_definition_core`
   `us = 1#64` fastpath → `.const "Nat" []`), preserving `AkfTcInv`.
2. **Leaf inference, `is_prop`, & `proof_irrel`**: `akf_inferLeaf_ok`, `akf_lkInferLeaf_ok`,
   `akf_isProp_leaf_ok`, `akf_proofIrrel_leaf_ok`.
3. **DefEq fallback leaf helpers**: `akf_tryUnfoldProjApp_nonProj_ok`, `akf_offsetUndef_nonNat_ok`,
   `akf_etaExp_const_false_ok`, `akf_etaStruct_const_false_ok`, `akf_unitLike_nat_false_ok`, plus
   `akf_updEr_ok`/`akf_wrEr_ok`/`akf_updLp_nil_ok` and
   `akf_adoptErrNe0_zero_ms` / `akf_adoptErrNe0_nz_ms`.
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
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksTcCheck leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcCheck

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.State
  TypeChecker.Engine
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem)
open TypeChecker.EngineWpCore (lkTcInferSpec leanTcInferSpec leanTcInferTypeCoreSpec
  leanTcInferCoreCache leanTcEnsureSortSpec lkTcIsPropSpec leanTcIsPropSpec lkTcWhnfSpec
  leanTcWhnfSpec leanTcIsDefEqOffsetSpec leanTcOffsetBody cWrapExpE cWrapExpB mAdoptExpr mAdoptTcRes
  mAdoptTcOptRes mTcRt scopedRecDepthEnter scopedRecDepthExit)
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns leanTcIsDefEqProofIrrelSpec
  leanTcTryUnfoldProjAppSpec leanTcIsDefEqUnitLikeSpec)
open TypeChecker.EngineWpInfer (inferUpd32 inferWr32)
open TypeChecker.EngineWpDefEq (leanTcTryEtaExpansionCoreSpec leanTcTryEtaExpFallback
  leanTcEtaExpandIotaReduceRecSpec leanTcTryEtaStructCoreSpec)
open TypeChecker.EngineWpDefEq2 (leanTcIsUnitLikeSpec leanTcUnitPiLoop leanTcUnitAfterPi
  leanTcUnitClean)
open TypeChecker.EngineWpDefEq3 (lkTcDefEqExtFns)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecExterns lkTcFullRecEnv
  lkTcFullRecBelow_iff lkTcFullStepPrev lkTcFullRecEnv_core_intro lkTcFullRecEnv_defEqExt_intro
  lkTcFullRecMod_mem_core lkTcFullRecMod_mem_defEqExt)
open TypeChecker.EngineWpState (SpecMono lkTcU64VecFreeSpec)
open Accel.Hook.Spec
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinMulti NativeBinWpCore KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp
open UnivDecodeHelpersWp7 (PinEntryTuple univPinArrayMem)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data lkHeapObjsMem_to_levelMemAt)
open UnivTcCicEnvWpInv (SfCacheSlot)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec
  liveCtor_ctorGetSpec lkExprTag)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_of_heapExt msStep_weaken_add1
  RcReachMs lkExprGetAppFn liveExprIn_msStep liveExprIn_ne_zero)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv
  sfAssemblyCore_whnfRecCompiledSpecs)
open UnivMpzBoundLeBase
open UnivMpzBoundLeCoreOps (lkAlgLe_split_multiHeap_sub)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm sfMpzBoundLe_lift_extra
  sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart3a (msReach_getAppFn_ok msReach_getAppNumArgs_ok)
open UnivTcBudgetStepMemSafeBase (lk_sf_tc_unfold_definition_cCall_wp)
open UnivMetaIndPreserveWitness (vNameUInt64W)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b
  sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b)
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2KissatSoundCb UnivV2KissatSoundCbRecog
open UnivV2ArbCircuitKissatPin (kwPinSpecsArb)
open UnivV2ArbCircuitKissatBase (V2ArbKissatPinnedEnvRecsOk)
open UnivV2LiveKissatHitDefEqBase (khd_extInv_mono khd_msStep_mask_trans khd_msStep_mask_trans_add1
  khd_msReach_live_mask khd_rdErr)
open UnivV2LiveKissatHitDefEqOps (khd_envFind_ok)
open UnivV2LiveKissatHitDefEqInfer
  (khds_tcStPool khds_tcStRt khds_tcErrCode_inv khds_recExit_inv khds_decObj_inv khds_dec1_inv)
open UnivV2LiveKissatFileBase (KfEqEnvOk)
open UnivV2LiveKissatFileCache
open UnivV2LiveKissatFileOps (kfLitTyExpr kf_dec1_ok)
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache
open UnivV2ArbCircuitDeclHooksOps
open UnivV2ArbCircuitDeclHooksTcCore
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

local macro "mem_extra_idx_kfchk" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Helpers: Pin Extraction, Cell Lenses, `normZero`, & Hooks Fast-Reject -/

private theorem kfc_u64_pin_defn {progNat fuelNat workCap stubRet : Nat} {lkenv : LkEnv}
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet)) :
    ∃ dv : LkDefinitionVal, lkenv.find? (lkStrName1 "UInt64") = some (.defnInfo dv) ∧
      dv.toConstantVal.levelParams = [] ∧ dv.value = .const (lkStrName1 "Nat") [] := by
  have hp : (kwPinSpecsArb progNat fuelNat workCap stubRet)[5]'(by simp [kwPinSpecsArb]) ∈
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

public section

theorem akf_nat_pin_induct {progNat fuelNat workCap stubRet : Nat} {lkenv : LkEnv}
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet)) :
    ∃ iv : LkInductiveVal, lkenv.find? (lkStrName1 "Nat") = some (.inductInfo iv) := by
  have hp : (kwPinSpecsArb progNat fuelNat workCap stubRet)[0]'(by simp [kwPinSpecsArb]) ∈
    kwPinSpecsArb progNat
    fuelNat workCap stubRet :=
    List.getElem_mem _
  obtain ⟨got, hfind, hmat⟩ := hPins.2 _ hp
  unfold kwPinSpecsArb at hfind hmat
  unfold lkSfPinMatchesInfo at hmat; dsimp only at hmat
  cases got with
  | inductInfo iv => exact ⟨iv, hfind⟩
  | _ => exact False.elim hmat

theorem akf_nat_u64_defEq {progNat fuelNat workCap stubRet : Nat} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hRecs : V2ArbKissatPinnedEnvRecsOk progNat fuelNat workCap stubRet bud env) :
    IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (.const vNameNat []) (.const vNameUInt64W []) (.sort (.succ .zero)) :=
  .symm (.extra (ls := []) hRecs.2.2.2.1.2.2.2.1 rfl (fun _ h => nomatch h)
    hRecs.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

theorem kf_tr_const_nat {env : Spec.VEnv} {lkenv : LkEnv} :
    TrExprS env lkenv [] .empty (.const (lkStrName1 "Nat") []) (.const vNameNat []) :=
  TrExprS.const rfl

theorem kf_tr_const_u64 {env : Spec.VEnv} {lkenv : LkEnv} :
    TrExprS env lkenv [] .empty (.const (lkStrName1 "UInt64") []) (.const vNameUInt64W []) :=
  TrExprS.const rfl

theorem kf_msStep_trans_add2 {cfg rawBase extInv H0 H1 H2 R x y A F d k m0}
    (hI : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H0 (rcAdd1 (rcAdd1 R y) x) A F d k m0)
    (h1 : MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h2 : MsStep cfg.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  let ⟨hnd, hL⟩ := khd_msReach_live_mask hI
  UnivTcTotalTermBase.msStep_trans hnd
    (fun p hp => hL p (by dsimp only [rcSupp, rcFull, rcAdd1] at hp ⊢; split <;> split <;> omega))
    h1 h2

theorem akf_updEr_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf m}
    {f : BitVec 32 → BitVec 32} {k : BitVec 32 → Mem 64 → Prop}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf m)
    (hk : ∀ old m', AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d
      kf m' → k old m') :
    inferUpd32 (cfg.tc + 36#64) f k m := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  refine ⟨dyn.er, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, fun m' hm' =>
    hk dyn.er m' ⟨mF, mExt, mEnv, H_real, { dyn with er := f dyn.er }, cs, R_pin, R_ext, A_ext,
      ngPfx, ngIdx, pfxNm, nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
      hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1,
      hd2, hd3, hlen, hch, hlp, hng, hngIdx,
      by unfold msTcFixedMem lkTypeCheckerMem; fperm hm'⟩⟩

theorem akf_wrEr_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf v m}
    {k : Mem 64 → Prop}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf m)
    (hk : ∀ m', AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf m'
      → k m') :
    inferWr32 (cfg.tc + 36#64) v k m :=
  akf_updEr_ok hm fun _ m' hI => hk m' hI

theorem kf_wrEr_ms {cfg rawBase extInv H R A F d kf v m} {k : Mem 64 → Prop}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d kf m)
    (hk : ∀ m', SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d kf m' → k m') :
    inferWr32 (cfg.tc + 36#64) v k m := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  refine ⟨dyn.er, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, fun m' hm' =>
    hk m' ⟨mF, mExt, mEnv, H_real, { dyn with er := v }, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx,
      pfxNm, nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, by unfold msTcFixedMem lkTypeCheckerMem; fperm hm'⟩⟩

theorem akf_updLp_nil_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf
    m}
    {k : BitVec 64 → Mem 64 → Prop}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf m)
    (hk : ∀ prevLp m',
      (∀ H' R' m1, MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' R' A F d kf m1 →
        ∀ k1 : Mem 64 → Prop,
          (∀ m2, AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H' R' A F d kf
            m2 → k1 m2) →
          TypeChecker.EngineWpCore.mWr64 (cfg.tc + 40#64) prevLp k1 m1) →
      (∀ H' R' m1, MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R' A F d kf m1 →
        ∀ k1 : Mem 64 → Prop,
          (∀ m2, SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H' R' A F d kf m2 → k1 m2) →
          TypeChecker.EngineWpCore.mWr64 (cfg.tc + 40#64) prevLp k1 m1) →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d kf m' → k
        prevLp m') :
    TypeChecker.EngineWpCore.mUpd64 (cfg.tc + 40#64) (fun _ => 1#64) k m := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  have hLpR : ∀ {H' H_r' : LkHeapMap} {R_t' : BitVec 64 → Nat},
      MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapStrictSub H' H_r' (rcSupp R_t') →
      dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_r' dyn.lpP lps ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_r' (rcSupp cfg.R_env) dyn.lpP)) := by
    intro H' H_r' R_t' hMs hSub'
    rcases hlp with h0 | ⟨lps0, hlpL, h1 | hR0⟩
    · exact Or.inl h0
    · have hNil : lps0 = [] := by
        cases lps0 with
        | nil => rfl
        | cons _ _ =>
          rw [h1] at hlpL; rcases hlpL with ⟨_, _, hc, _, _⟩
          exact absurd hc.2.1 (by decide)
      subst hNil; exact Or.inr ⟨[], by rw [h1]; rfl, Or.inl h1⟩
    · right; refine ⟨lps0, ?_, Or.inr ?_⟩
      · have hleSub : LkHeapLeOn (HeapReach H_real (rcSupp (fun p =>
            (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
              rcFull cfg.R_env R p))) H_real H :=
          fun q o hq ho => ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
        have hR0Tot : HeapReach H_real (rcSupp (fun p =>
            (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
              rcFull cfg.R_env R p)) dyn.lpP :=
          UnivTcWhnfDeepWpBase.heapReach_mono_root
            (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) dyn.lpP hR0
        have hR_H : HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R)) dyn.lpP :=
          heapReach_mask_iff.mpr (UnivTcWhnfDeepWpBase.heapReach_mono_root
            (fun q hq => by dsimp only [rcSupp, rcFull] at hq ⊢; omega) dyn.lpP
            (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hleSub
              (fun q hq => TwoZoneReach.root (by dsimp only [rcSupp, rcFull] at hq ⊢; omega))
              dyn.lpP hR0))
        have hL_H : LiveLpsIn H dyn.lpP lps0 :=
          liveLpsIn_mono_on hleSub (heapClosed_reach H_real _) hR0Tot hlpL
        have hL_H' : LiveLpsIn H' dyn.lpP lps0 :=
          liveLpsIn_mask_iff.mp (UnivTcTotalTermBase.liveLpsIn_msStep hMs hR_H
            (liveLpsIn_mask_iff.mpr hL_H))
        exact liveLpsIn_mono (lkHeapStrictSub_le hSub') hL_H'
      · have hleSub : LkHeapLeOn (HeapReach H_real (rcSupp (fun p =>
            (UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx p + R_ext p) +
              rcFull cfg.R_env R p))) H_real H :=
          fun q o hq ho => ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
        have hR_H : HeapReach (lkHeapMaskTwoZone H) (rcSupp cfg.R_env) dyn.lpP :=
          heapReach_mask_iff.mpr (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hleSub
            (fun q hq => TwoZoneReach.root (by dsimp only [rcSupp, rcFull] at hq ⊢; omega))
            dyn.lpP hR0)
        have hR_H' : HeapReach H' (rcSupp cfg.R_env) dyn.lpP :=
          heapReach_mask_iff.mp (heapReach_mono_leOn_sub
            (heapClosed_reach (lkHeapMaskTwoZone H) _) hMs
            (fun q hq => TwoZoneReach.root (by dsimp only [rcSupp, rcFull] at hq ⊢; omega))
            dyn.lpP hR_H)
        exact heapReach_mono_le_sub (lkHeapStrictSub_le hSub') dyn.lpP hR_H'
  refine ⟨dyn.lpP, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, fun m' hm' =>
    hk dyn.lpP m'
      (fun H' R' m1 hMs hI1 k1 hk1 => by
        rcases hI1 with ⟨mF1, mE1, mEnv1, Hr1, dyn1, cs1, Rp1, Re1, Ae1, np1, ni1, pn1, nd1,
          hC1, hmF1, hAF1, hFr1, hmE1, hmEnv1, hRaw1, hSub1, hd11, hd12, hd13, hd14, hwf1, hnd1,
          hmd1, hmpz1, hmpzLe1, hcsSz1, hrc1, hLive1, hcsWf1, hfl1, herr1, h1d1, h1d2, h1d3,
          hlen1, hch1, _, hng1, hngIdx1, hmem1⟩
        exact ⟨dyn1.lpP, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem1; fperm hmem1,
          fun m2 hm2 => hk1 m2 ⟨mF1, mE1, mEnv1, Hr1, { dyn1 with lpP := dyn.lpP }, cs1, Rp1, Re1,
            Ae1, np1, ni1, pn1, nd1, hC1, hmF1, hAF1, hFr1, hmE1, hmEnv1, hRaw1, hSub1, hd11, hd12,
            hd13, hd14, hwf1, hnd1, hmd1, hmpz1, hmpzLe1, hcsSz1, hrc1, hLive1, hcsWf1, hfl1,
            herr1, h1d1, h1d2, h1d3, hlen1, hch1, hLpR hMs hSub1, hng1, hngIdx1,
            by unfold msTcFixedMem lkTypeCheckerMem; fperm hm2⟩⟩)
      (fun H' R' m1 hMs hI1 k1 hk1 => by
        rcases hI1 with ⟨mF1, mE1, mEnv1, Hr1, dyn1, cs1, Rp1, Re1, Ae1, np1, ni1, pn1, nd1,
          hmF1, hAF1, hFr1, hmE1, hmEnv1, hRaw1, hSub1, hd11, hd12, hd13, hd14, hwf1, hnd1,
          hmd1, hmpz1, hmpzLe1, hcsSz1, hrc1, hLive1, hcsWf1, hfl1, herr1, h1d1, h1d2, h1d3,
          hlen1, hch1, _, hng1, hngIdx1, hmem1⟩
        exact ⟨dyn1.lpP, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem1; fperm hmem1,
          fun m2 hm2 => hk1 m2 ⟨mF1, mE1, mEnv1, Hr1, { dyn1 with lpP := dyn.lpP }, cs1, Rp1, Re1,
            Ae1, np1, ni1, pn1, nd1, hmF1, hAF1, hFr1, hmE1, hmEnv1, hRaw1, hSub1, hd11, hd12,
            hd13, hd14, hwf1, hnd1, hmd1, hmpz1, hmpzLe1, hcsSz1, hrc1, hLive1, hcsWf1, hfl1,
            herr1, h1d1, h1d2, h1d3, hlen1, hch1, hLpR hMs hSub1, hng1, hngIdx1,
            by unfold msTcFixedMem lkTypeCheckerMem; fperm hm2⟩⟩)
      ⟨mF, mExt, mEnv, H_real, { dyn with lpP := 1#64 }, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx,
       pfxNm, nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
       hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
       hlen, hch, Or.inr ⟨[], rfl, Or.inl rfl⟩, hng, hngIdx,
       by unfold msTcFixedMem lkTypeCheckerMem; fperm hm'⟩⟩

end

private theorem kfc_normZero_exact_ok {progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv Ψ
    H R A F d k u uE m}
    {Q : Post [i32]}
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m) (hu :
      LiveLevelIn H u uE)
    (hQ : ∀ r m', (r = (if uE.isAlwaysZero then 1#32 else 0#32) ∨ r = 2#32) →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfg rawBase extInv H R A F d k m' → Q (r,
        ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_normalizes_to_zero" [i64, i64] [i32]
      (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.normZero_has
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  obtain ⟨regs, live, addrsH, mR, Fsub, _, hdomH, _, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSub.1 hSub.2.1 hmem
  exact ⟨LiveNatIn H, uE, regs, live, mR, hmMH,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmSub hu,
    fun res regs' m' _ hm' hres => hQ res m' hres
      ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
       hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
       hch, hlp, hng, hngIdx, hRep regs' m' hm'⟩⟩

private theorem kfc_hooks_lens {ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
    nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook
    H R_ext A_ext mExt}
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt) :
    ∃ (hits misses rej : BitVec 64) (Fh : Mem 64 → Prop),
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆ Fh) mExt ∧
      ∀ (inH' : BitVec 32) (hi' mi' rj' : BitVec 64) (mExt' : Mem 64),
        (lkAccelHooksMem hooks pAccelCb actx inH' 1#32 hi' mi' rj' ⋆ Fh) mExt' →
        SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inH' H R_ext
          A_ext mExt' := by
  rcases hPlug with ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs,
    R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hmE⟩
  refine ⟨hits, misses, rej,
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 singH [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer,
    by fperm hmE, fun inH' hi' mi' rj' mExt' hmE' =>
    ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hi', mi', rj', mvEnv, mvEnvVer, tcCs, R_pin, ngPfx, ngIdx,
      pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      by fperm hmE'⟩⟩

/-! ## 1. Live-Hooks `UInt64` Unfold & Leaf TC Helpers -/

public section

/-- Real compiled `lk_tc_unfold_definition(tc, UInt64)` in `semAt Γ1b kB`
(`minFloor + 4 * stepCost ≤ kB ≤ maxB`) under LIVE Kissat `SfV2KissatSoundExtInv` (`hooks ≠ 0`):
- `lk_tc_accel_dispatch` rejects immediately (`eHdr.tag = 4#8 ≠ 5#8`), bumping `rej := rej + 1`
  with ZERO heap mutation (`H' = H`, same `cs`),
- `lk_tc_unfold_definition_core` hits the `us = 1#64` scalar fastpath on pinned `UInt64`
  returning `val` with `LiveExprIn H' val (.const "Nat" [])` (or `0#64` if `is_delta = 0`),
  preserving `AkfTcInv`! -/
theorem akf_unfoldDef_u64_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB4 : minFloor + 4 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase H R A F d kf u64 m} {Q : Post
      [i64]}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hLkenvEq : cfgMs.lkenv = lkenv) (hHooksNe : cfgMs.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
      (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
        mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
        F_outer 0#32) H R A F d kf m)
    (hu64 : LiveExprIn H u64 (.const (lkStrName1 "UInt64") []))
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        (SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
          F_outer 0#32) H' (if r = 0#64 then R else rcAdd1 R r) A F d kf m' →
      (r ≠ 0#64 → LiveExprIn H' r (.const (lkStrName1 "Nat") [])) →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    semAt Γ1b kB "lk_tc_unfold_definition" [i64, i64] [i64] (cfgMs.tc, u64, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ' := semAt Γ1b (kB - stepCost)
  let extInv := SfV2KissatSoundExtInv ro cfgMs.rt cfgMs.pool cfgMs.hooks pAccelCb actx tcSt hkCfg
    mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfgMs.R_env pes mvM rest rawOuter
    F_outer 0#32
  have hFnMem : { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" } ∈
      lkSfTcEngineSccMod.fns := by
    have hInOwn : TypeChecker.State.lk_tc_unfold_definition ∈ lkTcEngineOwn_fns := by
      simp only [lkTcEngineOwn_fns, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      dsimp only [TypeChecker.State.lkTcState_fns, TypeChecker.State.lkTcStateSrc_fns]; mfn
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨TypeChecker.State.lk_tc_unfold_definition, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
  have hR0 : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆
      cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ R0) m := by
    rcases akf_inv_to_ms hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hmR0⟩ := hR0
  refine api.hstep Γ1b kB
    { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" }
    hFnMem (by omega) (by omega) hkBmax (cfgMs.tc, u64, ()) m Q _
    (lk_sf_tc_unfold_definition_cCall_wp Γ' hmR0 ?_)
  rw [ite_eq_right hHooksNe]
  -- Step 1: `lk_tc_accel_dispatch(tc, u64)` rejects immediately on `eHdr.tag = 4#8 ≠ 5#8`!
  have hDisp : Γ' "lk_tc_accel_dispatch" [i64, i64] [i64] (cfgMs.tc, u64, ()) m
      (fun (ar, ()) m1 => ar = 0#64 ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs
        rawBase extInv H R A F d kf m1)
      (fun _ _ _ _ => False) := by
    have hSpec : TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec Ψ (cfgMs.tc, u64, ()) m
        (fun (ar, ()) m1 =>
          ar = 0#64 ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F
            d kf m1)
        (fun _ _ _ _ => False) := by
      rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
        nodes, hC, hmF, hAF, hFr, hPlug, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
        hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
        hch, hlp, hng, hngIdx, hmem⟩
      let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
      have hinv : LkLiveHeapInv cfgMs.rt H_real m :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hmem) hcsSz
      have huR : LiveExprIn H_real u64 (.const (lkStrName1 "UInt64") []) :=
        liveExprIn_mono (lkHeapStrictSub_le hSub) hu64
      obtain ⟨hits, misses, rej, Fh, hmExtH, hRepackH⟩ := kfc_hooks_lens hPlug
      have hmHook : (lkAccelHooksMem cfgMs.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
          (Fh ⋆ LkTwoZoneExtInv cfgMs.rt H_real LkPersistMap.empty (allocMapUnion A_b A) ⋆
            msTcFixedMem cfgMs dyn ngPfx ngIdx ⋆ cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mF)) m := by
        have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtH) (by fperm hmem :
          (Eq mExt ⋆ _) m)
        fperm h1
      unfold TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec
      refine ⟨cfgMs.hooks, _, by unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
      rw [ite_eq_right hHooksNe]
      refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmHook, ?_⟩
      have hnotDis :
          ¬ (pAccelCb = 0#64 ∨ (1#32 : BitVec 32) = 0#32 ∨ (0#32 : BitVec 32) ≠ 0#32) := by
        rintro (h | h | h); exact hCb0 h; cases h; exact h rfl
      have hP := UnivTcCicRuntimeWpBase.liveExprIn_heap_some huR
      rw [ite_eq_right hnotDis,
        ite_eq_right (fun h => h.elim hP.1 fun hs => by rw [hP.2.1] at hs; cases hs)]
      rcases huR with ⟨_, _, hcU, _, _⟩
      obtain ⟨eHdr, _, htgU, _, _, hmH⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcU
      have hTag4 : eHdr.tag = 4#8 := BitVec.eq_of_toNat_eq (by simpa using htgU)
      refine ⟨eHdr, _, by fperm hmH, ?_⟩
      rw [ite_eq_left (by rw [hTag4]; decide)]
      intro m1 hm1
      obtain ⟨mExt', mR', hu', hd', hmE', hmR'⟩ := sep_iff.mp (by fperm hm1 :
        ((lkAccelHooksMem cfgMs.hooks pAccelCb actx 0#32 1#32 hits misses (rej + 1#64) ⋆ Fh) ⋆ _)
          m1)
      refine ⟨rfl, ⟨mF, mExt', mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
        nodes, hC, hmF, hAF, hFr, hRepackH 0#32 hits misses (rej + 1#64) mExt' hmE', hmEnv, hRaw,
        hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive,
        hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, ?_⟩⟩
      have h1 := sep_iff.mpr ⟨mExt', mR', hu', hd', rfl, hmR'⟩
      fperm h1
    have hMemD : Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64] ∈ lkTcFullRecMod.externs := by
      mext
    exact sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := kB - stepCost)
      (by omega) (by omega) _ hMemD (by decide) (by decide) _ _ _ _ _
      (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _ hSpec)
  refine ⟨_, hDisp, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m1 ⟨rfl, hI1⟩
  obtain ⟨err1, Re1, hmErr1⟩ : ∃ err Re, (cell (t := i32) (cfgMs.tc + 72#64) err ⋆ Re) m1 := by
    rcases akf_inv_to_ms hI1 with ⟨_, _, _, _, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩
    unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hmem1
    exact ⟨dyn1.err, _, by fperm hmem1⟩
  refine ⟨err1, Re1, hmErr1, ?_⟩
  by_cases herr : err1 ≠ 0#32
  · rw [ite_eq_left herr, ite_eq_right (by decide)]
    exact hQ 0#64 H m1 (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hI1)
      (fun h => absurd rfl h)
  · rw [ite_eq_right herr, ite_eq_right (by decide)]
    have hTag4 : Γ' "lk_obj_tag" [i64] [i32] (u64, ()) m1
        (fun x m' => x.1 = 4#32 ∧ m' = m1) (fun _ _ _ _ => False) :=
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe (k := kB - stepCost)
        (by omega) (by omega) (Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
        (by decide) _ _ _ _ _
        (sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.tag_has _ _ _ _
          (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m1)
            (X := fun _ _ _ _ => False) (msReach_to_liveHeapInv (akf_inv_to_ms hI1)) hu64
            ⟨rfl, rfl⟩))
    refine ⟨_, hTag4, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; subst m2
    dsimp only; rw [ite_eq_right (by decide)]
    -- Step 2: `lk_tc_unfold_definition_core(tc, u64)` via `l2Depth_le_semAt_Γ1b`!
    have hMemCore : lk_tc_unfold_definition_core ∈ lkSfTcEngineSccMod.fns := by
      have hInOwn : lk_tc_unfold_definition_core ∈ lkTcEngineOwn_fns := by
        simp only [lkTcEngineOwn_fns, List.mem_append]
        refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
        dsimp only [TypeChecker.State.lkTcState_fns, TypeChecker.State.lkTcStateSrc_fns]; mfn
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨lk_tc_unfold_definition_core, List.mem_filter.mpr ⟨hInOwn, rfl⟩, rfl⟩)
    refine ⟨Q, api.hbmono _ (minFloor + 3 * stepCost) (kB - stepCost) (by omega) _ _ _ _ _ _
      (fun _ _ _ _ => False)
      (sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b api ro hΨM hΨLe (D := 3)
        (X1 := fun _ _ _ _ => False)
        (by omega) (by omega) hMemCore (by decide) (by decide) ?_), fun _ _ hp => hp⟩
    apply sfMpzBoundLe_lift_extra (by mem_extra_idx_kfchk 37)
    dsimp only [UnivMpzBoundLeEnv.sfMsUnfoldCoreLe2Spec,
      UnivTcCicEnvWpMaps.lkTcUnfoldCoreLiveSpec, TypeChecker.EngineWpState.lkCps]
    have hinv1 := msReach_to_liveHeapInv (akf_inv_to_ms hI1)
    refine liveExprIn_lkObjTagSpec hinv1 hu64 ?_; dsimp only
    have h4 : BitVec.ofNat 32 (lkExprTag (.const (lkStrName1 "UInt64") [])) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide)]
    have hptrs : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆
        cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R0) m1 := by
      rcases akf_inv_to_ms hI1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem1⟩
      unfold msTcFixedMem lkTypeCheckerMem at hmem1; exact ⟨_, by fperm hmem1⟩
    obtain ⟨Rp, hptrs⟩ := hptrs
    dsimp only [TypeChecker.EngineWpState2.lkTcIsDeltaSpec, TypeChecker.EngineWpState.lkCps]
    refine UnivTcDefEqDeltaWpBase.liveExprIn_lkExprGetAppFnSpec hinv1 hu64 fun hdP hhd => ?_
    have hhd' : LiveExprIn H hdP (.const (lkStrName1 "UInt64") []) := hhd
    refine liveExprIn_lkObjTagSpec hinv1 hhd' ?_; dsimp only
    rw [h4, ite_eq_right (by decide)]
    refine ⟨cfgMs.st, cfgMs.envP, _, by fperm hptrs, ?_⟩
    rw [ite_eq_right cfgMs.envPNe]
    refine ⟨cfgMs.rt, cfgMs.pool, _, hptrs, ?_⟩
    refine UnivTcDefEqDeltaWpBase.liveExprIn_const_ctorGet0 hinv1 hhd' fun nmP hnm => ?_
    dsimp only [TypeChecker.EngineWpState.lkCps, UnivTcCicEnvWpBase.lkSfEnvFindRtLocalSpec]
    refine UnivMpzBoundLePart4.msReach_envFindLocal_spec (akf_inv_to_ms hI1) ⟨_, by fperm hptrs⟩
      hnm fun ci hci => ?_; dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0, ite_eq_left rfl]
      exact hQ 0#64 H m1 (msStep_refl _ _ _) (by rw [ite_eq_left rfl]; exact hI1)
        (fun h => absurd rfl h)
    · rw [ite_eq_right hci0]
      obtain ⟨ciV, hciL, _, _, hfind⟩ := hci hci0
      obtain ⟨dvU, hfindU, hlpU, hvalU⟩ := kfc_u64_pin_defn hPins
      rw [hLkenvEq, hfindU] at hfind; injection hfind with hciEq; subst hciEq
      rcases hciL with ⟨dvp, hcCi, hdvL⟩
      obtain ⟨hdrCi, _, hTagCi, _, _, hmCi⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv1 hcCi
      have hTag1 : hdrCi.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hTagCi)
      have hTag1_32 : hdrCi.tag.setWidth 32 = 1#32 := by rw [hTag1]; rfl
      dsimp only [Env.Spec.lkCinfoHasValueSpec, lkObjTagSpec]
      rw [ite_eq_right (by simp [hcCi.2.1])]
      refine ⟨hdrCi, _, by fperm hmCi, ?_⟩
      rw [ite_eq_left hTag1_32, ite_eq_right (by decide)]
      refine UnivTcDefEqDeltaWpBase.liveExprIn_const_ctorGet1 hinv1 hhd' fun usP hus => ?_
      refine ⟨0, UnivTcDefEqDeltaWpBase.liveList_lkListChainAt hinv1 hus, ?_⟩
      refine UnivTcDefEqDeltaWpBase.liveCInfoIn_lkCinfoNumLParamsSpec hinv1 (ci := .defnInfo dvU)
        ⟨dvp, hcCi, hdvL⟩ ?_
      simp only [LkConstInfo.toConstantVal, hlpU, List.length_nil]
      rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64), ite_eq_right hci0]
      refine ⟨cfgMs.st, cfgMs.rt, cfgMs.pool, _, by fperm hptrs, ?_⟩
      rcases hu64 with ⟨_, lsp, hcU, _, hls, _⟩
      have hlsp1 : lsp = 1#64 := hls; subst hlsp1
      refine liveCtor_ctorGetSpec hinv1 hcU (i := 1) (by simp) (by decide) ?_
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ite_eq_right (by decide)]
      rcases hdvL with ⟨_, valp, _, _, hcDv, _, hval, _⟩
      obtain ⟨_, _, _, _, _, hmDv⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv1 hcDv
      rw [array64_cons, array64_nil] at hmCi
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dvp + 8#64 + 8 = dvp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmDv
      refine ⟨hcCi.2.1, hdrCi, _, by fperm hmCi, ?_⟩
      rw [ite_eq_left (Or.inl hTag1)]
      refine ⟨dvp, valp, _, _, by fperm hmCi, by fperm hmDv, ?_⟩
      dsimp only [TypeChecker.EngineWpState.lkCps]
      rw [hvalU] at hval
      rcases hI1 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
        nodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
        hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
        hch, hlp, hng, hngIdx, hmem⟩
      let R_loc := fun q => UnivTcTotalTermEnv.msLocRc dyn cs R_pin ngPfx q + R_ext q
      let R_tot0 := fun q => R_loc q + rcFull cfgMs.R_env R q
      have hRc0 : UnivAlgNatRecWpBase.LkAlgHeapInvLe cfgMs.M H_real R_tot0 :=
        ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
      have hxL := liveExprIn_liveObjAtH hval
      have hxR : LkLiveObjAtH H_real valp :=
        hxL.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
          Or.inr (Or.inr ⟨o, hSub.1 _ _ ho⟩)
      have hpayWf := UnivV2LiveKissatHitDefEqBase.khd_twoZoneExt_payWf hmem
      refine UnivMpzBoundLeCoreOps.lkAlgLe_inc hRc0 hxR hmem fun m2 hle hRc' hm2 => ?_
      have hEqR := UnivV2LiveKissatHitDefEqBase.khd_rcAdd1_eq R_loc cfgMs.R_env R valp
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
      have hval' : LiveExprIn H'_sub valp (.const (lkStrName1 "Nat") []) :=
        liveExprIn_mono_on
          (fun p o hr hp => ⟨o, hSub'.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩)
          (heapClosed_reach _ _)
          (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
          (liveExprIn_mono hle (liveExprIn_mono (lkHeapStrictSub_le hSub) hval))
      exact hQ valp H'_sub m2 (msStep_mask hst')
        (by rw [ite_eq_right (liveExprIn_ne_zero hval)]
            exact akf_repack_sameCs_direct (fun hle' h => khd_extInv_mono hle' h) hC hmF hAF hFr
              hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd hLive hcsWf hfl herr0 hlen hch
              hlp hng hngIdx hle.to_on (hEqR ▸ hRc') hSub' hm2)
        fun _ => hval'

/-- `lean__tc_try_unfold_proj_app` (depth `1`) on ANY `eE` whose app-head is NOT `.proj`
(`lkExprTag (lkExprGetAppFn eE) ≠ 11`): immediately returns `(true, false, 0#64, 0#32)` with
`m' = m`! -/
theorem akf_tryUnfoldProjApp_nonProj_ok {Γext Ψ cfgMs rawBase extInv H R A F d kf s sE m}
    {Q : Post [.bool, .bool, i64, i32]}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m)
    (hs : LiveExprIn H s sE) (hRs : RcReachMs cfgMs.R_env R H s)
    (hNotProj : BitVec.ofNat 32 (lkExprTag (lkExprGetAppFn sE)) ≠ 11#32)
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
    (msReach_getAppFn_ok (Q := fun (f, ()) m' => m' = m ∧ LiveExprIn H f (lkExprGetAppFn sE))
      hm hs hRs fun _ _ hf => ⟨rfl, hf⟩)
  refine ⟨_, hLiftP (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) hGf, ?_⟩
  rintro ⟨f, ⟨⟩⟩ m1 ⟨hm1, hfL⟩; subst m1
  have hTg := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec
        (Q := fun x m' => x.1 = BitVec.ofNat 32 (lkExprTag (lkExprGetAppFn sE)) ∧ m' = m)
        (msReach_to_liveHeapInv hm) hfL ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTg, ?_⟩
  rintro ⟨ft, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; subst m2
  rw [ite_eq_left hNotProj]; exact hQ

/-- `lean__tc_is_def_eq_offset` (depth `1`) on ANY `(t, s)` where neither is `Nat.zero`/
`Nat.succ`/`.lit` (specifically `(Nat, UInt64)` or `(Eq ..., Eq ...)`): returns
`(true, 2#32, 0#32)` with `m' = m` (or `(false, 0#32, ec)` if pre-existing `dyn.err ≠ 0`)! -/
theorem akf_offsetUndef_nonNat_ok {Γext Ψ cfgMs rawBase extInv H R A F d kf t s tE sE m}
    {Q : Post [.bool, i32, i32]}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (hs : LiveExprIn H s sE)
    (htNZ : (tE = .const (lkStrName1 "Nat") [] ∨ tE = .const (lkStrName1 "UInt64") []) ∨
      3 ≤ lkExprAppNumArgs tE)
    (hsNS : (sE = .const (lkStrName1 "Nat") [] ∨ sE = .const (lkStrName1 "UInt64") []) ∨
      3 ≤ lkExprAppNumArgs sE)
    (hErr : ∀ ec, Q (false, 0#32, ec, ()) m)
    (hOk : Q (true, 2#32, 0#32, ()) m) :
    lkTcFullRecEnv Γext 1 "lean__tc_is_def_eq_offset" [i64, i64, i64, i64] [.bool, i32, i32]
      (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hinv := msReach_to_liveHeapInv hm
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
    apply sfMpzBoundLe_lift_asm hC.hLower.hNatZ
    dsimp only [TypeChecker.EngineWpState2.lkTcIsNatZeroSpec, TypeChecker.EngineWpState.lkCps]
    rcases htNZ with (rfl | rfl) | hn3
    · refine liveExprIn_lkObjTagSpec hinv ht ?_; dsimp only
      have h4 : BitVec.ofNat 32 (lkExprTag (.const (lkStrName1 "Nat") [])) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide), ite_eq_left rfl]
      rcases ht with ⟨nmP, _, hcN, hnm, _⟩
      refine liveCtor_ctorGetSpec hinv hcN (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      dsimp only [TypeChecker.EngineWpState2.lkNameIsNatOpSpec,
        TypeChecker.EngineWpState2.lkNameIsStr1Spec, TypeChecker.EngineWpState.lkCps]
      rcases hnm with ⟨preP, _, hcNm, hpre, _⟩
      have hEv : (nmP &&& 1#64) = 0#64 := by
        have h := hcNm.2.1; unfold isTaggedScalar at h; simpa using h
      rw [ite_eq_right (by simp [hEv])]
      obtain ⟨hdrN, _, htagN, _, _, hmN⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcNm
      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcNm.2.1]; decide)]
      have hEq1 : hdrN.tag.setWidth 32 = 1#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdrN.tag.isLt; omega), htagN]
        decide
      refine ⟨hdrN, _, by fperm hmN, ?_⟩
      rw [hEq1, ite_eq_right (by decide)]
      refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      have hpre1 : preP = 1#64 := hpre; subst hpre1
      dsimp only [TypeChecker.EngineWpState.lkCps, TypeChecker.EngineWpState2.lkNameIsStr1Spec]
      rw [ite_eq_left (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; exact ⟨trivial, rfl⟩
    · refine liveExprIn_lkObjTagSpec hinv ht ?_; dsimp only
      have h4 : BitVec.ofNat 32 (lkExprTag (.const (lkStrName1 "UInt64") [])) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide), ite_eq_left rfl]
      rcases ht with ⟨nmP, _, hcN, hnm, _⟩
      refine liveCtor_ctorGetSpec hinv hcN (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      dsimp only [TypeChecker.EngineWpState2.lkNameIsNatOpSpec,
        TypeChecker.EngineWpState2.lkNameIsStr1Spec, TypeChecker.EngineWpState.lkCps]
      rcases hnm with ⟨preP, _, hcNm, hpre, _⟩
      have hEv : (nmP &&& 1#64) = 0#64 := by
        have h := hcNm.2.1; unfold isTaggedScalar at h; simpa using h
      rw [ite_eq_right (by simp [hEv])]
      obtain ⟨hdrN, _, htagN, _, _, hmN⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hcNm
      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcNm.2.1]; decide)]
      have hEq1 : hdrN.tag.setWidth 32 = 1#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdrN.tag.isLt; omega), htagN]
        decide
      refine ⟨hdrN, _, by fperm hmN, ?_⟩
      rw [hEq1, ite_eq_right (by decide)]
      refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      have hpre1 : preP = 1#64 := hpre; subst hpre1
      dsimp only [TypeChecker.EngineWpState.lkCps, TypeChecker.EngineWpState2.lkNameIsStr1Spec]
      rw [ite_eq_left (by decide), ite_eq_left rfl, ite_eq_right (by decide)]; exact ⟨trivial, rfl⟩
    · cases tE with
      | app fnA argA =>
        refine liveExprIn_lkObjTagSpec hinv ht ?_; dsimp only
        have h5 : BitVec.ofNat 32 (lkExprTag (.app fnA argA)) = 5#32 := rfl
        rw [h5, ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨rfl, rfl⟩
      | _ => simp [lkExprAppNumArgs] at hn3
  have hNsZero : ∀ {p : BitVec 64} {pE : LkExpr}, LiveExprIn H p pE →
      (pE = .const (lkStrName1 "Nat") [] ∨ pE = .const (lkStrName1 "UInt64") [] ∨
       3 ≤ lkExprAppNumArgs pE) →
      sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfgMs.tc, p, ()) m
        (fun (r, ()) m' => r = 0#64 ∧ m' = m) (fun _ _ _ _ => False) := fun {p pE} hp hcase => by
    have hptrs : ∃ R0, (cell64 cfgMs.tc cfgMs.st ⋆ cell64 cfgMs.st cfgMs.rt ⋆
        cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R0) m := by
      rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
      unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
    rcases hcase with rfl | rfl | hn3
    · apply sfMpzBoundLe_lift_extra (S := UnivMpzBoundLeEnv.sfMsIsNatSuccLeSpec)
        (by mem_extra_idx_kfchk 39)
      obtain ⟨R0, hR0⟩ := hptrs
      refine ⟨cfgMs.st, cfgMs.rt, cfgMs.pool, R0, hR0, ?_⟩
      dsimp only [TypeChecker.EngineWpState.lkCps]
      refine liveExprIn_lkObjTagSpec hinv hp ?_; dsimp only
      have h4 : BitVec.ofNat 32 (lkExprTag (.const (lkStrName1 "Nat") [])) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨rfl, rfl⟩
    · apply sfMpzBoundLe_lift_extra (S := UnivMpzBoundLeEnv.sfMsIsNatSuccLeSpec)
        (by mem_extra_idx_kfchk 39)
      obtain ⟨R0, hR0⟩ := hptrs
      refine ⟨cfgMs.st, cfgMs.rt, cfgMs.pool, R0, hR0, ?_⟩
      dsimp only [TypeChecker.EngineWpState.lkCps]
      refine liveExprIn_lkObjTagSpec hinv hp ?_; dsimp only
      have h4 : BitVec.ofNat 32 (lkExprTag (.const (lkStrName1 "UInt64") [])) = 4#32 := rfl
      rw [h4, ite_eq_right (by decide), ite_eq_right (by decide)]; exact ⟨rfl, rfl⟩
    · exact UnivV2LiveKissatHitDefEqOps.khd_isNatSucc_app3_ok
        (Q := fun x m' => x.1 = 0#64 ∧ m' = m) hm hp hn3 ⟨rfl, rfl⟩
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_zero" [i64] [i32]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_tc_is_nat_zero" [i64] [i32]) (by mext) (by decide) (by decide)
      hNzT), ?_⟩
  rintro ⟨_, ⟨⟩⟩ m0 ⟨rfl, hm0⟩; subst m0
  rw [ite_eq_right (by decide)]; dsimp only [leanTcOffsetBody]
  refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext) (by decide)
      (by decide) (hNsZero ht (htNZ.elim (fun h => h.elim Or.inl (Or.inr ∘ Or.inl))
        (Or.inr ∘ Or.inr)))), ?_⟩
  rintro ⟨_, ⟨⟩⟩ m1 ⟨rfl, hm1⟩; subst m1
  dsimp only [mAdoptTcOptRes]
  refine khd_rdErr hm fun err0 => ?_
  by_cases he0 : err0 ≠ 0#32
  · rw [ite_eq_left he0, ite_eq_right (by decide)]; exact hErr err0
  · rw [ite_eq_right he0, ite_eq_left rfl]
    refine ⟨_, hLiftP (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_tc_is_nat_succ" [i64, i64] [i64]) (by mext) (by decide)
        (by decide) (hNsZero hs (hsNS.elim (fun h => h.elim Or.inl (Or.inr ∘ Or.inl))
          (Or.inr ∘ Or.inr)))), ?_⟩
    rintro ⟨_, ⟨⟩⟩ m2 ⟨rfl, hm2⟩; subst m2
    dsimp only [mAdoptTcOptRes]
    refine khd_rdErr hm fun err1 => ?_
    by_cases he1 : err1 ≠ 0#32
    · rw [ite_eq_left he1, ite_eq_right (by decide)]; exact hErr err1
    · rw [ite_eq_right he1, ite_eq_left rfl]; exact hOk


private theorem kfc_inferCore_depth1_to_2 {Γext rt tc e io m} {Q : Post [.bool, i64, i32]}
    (hS1 : lkTcFullRecEnv Γext 1 "lean__tc_infer_type_core" [i64, i64, i64, .bool]
      [.bool, i64, i32] (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)) :
    lkTcFullRecEnv Γext 2 "lean__tc_infer_type_core" [i64, i64, i64, .bool]
      [.bool, i64, i32] (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have h01 : ∀ {g as bs xs m0 Q0 X0},
      lkTcFullStepPrev Γext 0 g as bs xs m0 Q0 X0 →
      lkTcFullStepPrev Γext 1 g as bs xs m0 Q0 X0 := fun h =>
    h.elim (fun ⟨hm, hb⟩ => Or.inl ⟨hm, Or.inr hb⟩) Or.inr
  have hC0 : ∀ {g as xs k m0},
      TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 0) g as xs k m0 →
      TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 1) g as xs k m0 :=
    fun ⟨P, h, hk⟩ => ⟨P, h01 h, hk⟩
  have hC1 : ∀ {g as r xs k m0},
      TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 0) g as r xs k m0 →
      TypeChecker.EngineWpCore.cCall1 (lkTcFullStepPrev Γext 1) g as r xs k m0 :=
    fun ⟨P, h, hk⟩ => ⟨P, h01 h, hk⟩
  have hCC : ∀ {g as bs xs k m0},
      TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 0) g as bs xs k m0 →
      TypeChecker.EngineWpCore.cCall (lkTcFullStepPrev Γext 1) g as bs xs k m0 :=
    fun ⟨P, h, hk⟩ => ⟨P, h01 h, hk⟩
  have hC0m : ∀ {Γ g as xs k1 k2 m0},
      TypeChecker.EngineWpCore.cCall0 Γ g as xs k1 m0 → (∀ u m', k1 m' → k2 m') →
      TypeChecker.EngineWpCore.cCall0 Γ g as xs k2 m0 :=
    fun ⟨P, h, hk⟩ f => ⟨P, h, fun u m' hp => f u m' (hk u m' hp)⟩
  have hC1m : ∀ {Γ g as r xs k1 k2 m0},
      TypeChecker.EngineWpCore.cCall1 Γ g as r xs k1 m0 → (∀ v m', k1 v m' → k2 v m') →
      TypeChecker.EngineWpCore.cCall1 Γ g as r xs k2 m0 :=
    fun ⟨P, h, hk⟩ f => ⟨P, h, fun x m' hp => f x.1 m' (hk x m' hp)⟩
  have hCCm : ∀ {Γ g as bs xs k1 k2 m0},
      TypeChecker.EngineWpCore.cCall Γ g as bs xs k1 m0 → (∀ v m', k1 v m' → k2 v m') →
      TypeChecker.EngineWpCore.cCall Γ g as bs xs k2 m0 :=
    fun ⟨P, h, hk⟩ f => ⟨P, h, fun x m' hp => f x m' (hk x m' hp)⟩
  have hDec : ∀ {rt' x k m0},
      TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) rt' x k m0 →
      TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 1) rt' x k m0 := fun h => by
    dsimp only [TypeChecker.EngineWpCore.cDec] at h ⊢; exact hCC h
  have hDecM : ∀ {rt' x k1 k2 m0},
      TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) rt' x k1 m0 →
      (∀ m', k1 m' → k2 m') →
      TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 1) rt' x k2 m0 := fun h f => by
    dsimp only [TypeChecker.EngineWpCore.cDec] at h ⊢; exact hCC (hCCm h fun _ => f)
  have hGetM : ∀ {e' idx k1 k2 m0},
      TypeChecker.EngineWpCore.cGet (lkTcFullStepPrev Γext 0) e' idx k1 m0 →
      (∀ v m', k1 v m' → k2 v m') →
      TypeChecker.EngineWpCore.cGet (lkTcFullStepPrev Γext 1) e' idx k2 m0 := fun h f => by
    dsimp only [TypeChecker.EngineWpCore.cGet] at h ⊢; exact hC1 (hC1m h f)
  have hErrC : ∀ {tc' fb k m0},
      TypeChecker.EngineWpCore.mTcErrCode (lkTcFullStepPrev Γext 0) tc' fb k m0 →
      TypeChecker.EngineWpCore.mTcErrCode (lkTcFullStepPrev Γext 1) tc' fb k m0 := by
    intro tc' fb k m0 ⟨v, R0, hm0, h⟩
    refine ⟨v, R0, hm0, ?_⟩; dsimp only at h ⊢
    by_cases hv : v ≠ 0#32
    · rw [ite_eq_left hv] at h ⊢; exact h
    · rw [ite_eq_right hv] at h ⊢; exact hC0 h
  have hS1' : TypeChecker.EngineWpFullRec.lkTcFullStepEnv (lkTcFullStepPrev Γext 0)
      lean__tc_infer_type_core.name lean__tc_infer_type_core.as lean__tc_infer_type_core.rs
      (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := hS1
  have h1Spec : leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext 0) (rt, tc, e, io, ()) m Q
      (fun _ _ _ _ => False) :=
    (TypeChecker.EngineWpFullRec.lkTcFullStepEnv_core hFnCore).mp hS1'
  refine lkTcFullRecEnv_core_intro hFnCore ?_
  change leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext 1) (rt, tc, e, io, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcInferTypeCoreSpec] at h1Spec ⊢
  rcases h1Spec with ⟨P1, hP1, hk1⟩
  refine ⟨P1, h01 hP1, fun ⟨hlb, ⟨⟩⟩ m1 hp1 => ?_⟩
  have h2 := hk1 (hlb, ()) m1 hp1; dsimp only at h2 ⊢
  by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0] at h2 ⊢; exact hC0 h2
  · rw [ite_eq_right hlb0] at h2 ⊢
    dsimp only [scopedRecDepthEnter] at h2 ⊢
    rcases h2 with ⟨err0, Re0, hme0, h2⟩
    refine ⟨err0, Re0, hme0, ?_⟩; dsimp only at h2 ⊢
    by_cases herr0 : err0 ≠ 0#32
    · rw [ite_eq_left herr0] at h2 ⊢; exact hErrC h2
    · rw [ite_eq_right herr0] at h2 ⊢
      rcases h2 with ⟨rd, mrd, fl, R0, hm0, h2⟩
      refine ⟨rd, mrd, fl, R0, hm0, ?_⟩
      by_cases hrd : rd.ult mrd = false
      · rw [ite_eq_left hrd] at h2 ⊢
        exact hC0 (hC0m h2 fun () _ => hErrC)
      rw [ite_eq_right hrd] at h2 ⊢
      by_cases hfl0 : fl = 0#64
      · rw [ite_eq_left hfl0] at h2 ⊢
        exact hC0 (hC0m h2 fun () _ => hErrC)
      rw [ite_eq_right hfl0] at h2 ⊢
      intro m2 hm2
      rcases h2 m2 hm2 with ⟨P2, hP2, hk2⟩
      refine ⟨P2, h01 hP2, fun ⟨⟩ m3 hp2 => ?_⟩
      rcases hk2 () m3 hp2 with ⟨st, R1, hm1, pool, R2, hm2', h3⟩
      refine ⟨st, R1, hm1, pool, R2, hm2', ?_⟩
      dsimp only [leanTcInferCoreCache] at h3 ⊢
      rcases h3 with ⟨P3, hP3, hk3⟩
      refine ⟨P3, h01 hP3, fun ⟨hit, ⟨⟩⟩ m4 hp3 => ?_⟩
      have h4 := hk3 (hit, ()) m4 hp3; dsimp only at h4 ⊢
      by_cases hhit2 : hit = 2#64
      · rw [ite_eq_left hhit2] at h4 ⊢; exact hC0 h4
      · rw [ite_eq_right hhit2] at h4 ⊢
        by_cases hhit0 : hit ≠ 0#64
        · rw [ite_eq_left hhit0] at h4 ⊢; exact hC0 h4
        · rw [ite_eq_right hhit0] at h4 ⊢
          rcases h4 with ⟨P4, hP4, hk4⟩
          refine ⟨P4, h01 hP4, fun ⟨tg, ⟨⟩⟩ m5 hp4 => ?_⟩
          have h5 := hk4 (tg, ()) m5 hp4; dsimp only at h5 ⊢
          let cache := if io = true then st + 64#64 else st + 40#64
          let onErr (ec : BitVec 32) (m' : Mem 64) :=
            scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m'
          let afterR (Γc : Env) (r : BitVec 64) (m6 : Mem 64) :=
            TypeChecker.EngineWpCore.cCall1 Γc "lk_expr_map_insert"
              [i64, i64, i64, i64, i64] i32 (rt, pool, cache, e, r, ()) (fun ins m7 =>
                if ins = 2#32 then
                  TypeChecker.EngineWpCore.mTcFailOom Γc tc
                    (fun ec => TypeChecker.EngineWpCore.cDec Γc rt r (onErr ec)) m7
                else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m7) m6
          have hAfterR : ∀ {r m6}, afterR (lkTcFullStepPrev Γext 0) r m6 →
              afterR (lkTcFullStepPrev Γext 1) r m6 := fun ⟨Pi, hPi, hki⟩ =>
            ⟨Pi, h01 hPi, fun ⟨ins, ⟨⟩⟩ m7 hpi => by
              have hi := hki (ins, ()) m7 hpi; dsimp only at hi ⊢
              by_cases hi2 : ins = 2#32
              · rw [ite_eq_left hi2] at hi ⊢
                exact hC0 (hC0m hi fun () _ ⟨v, Rv, hmv, hv⟩ =>
                  ⟨v, Rv, hmv, by dsimp only at hv ⊢; exact hDec hv⟩)
              · rw [ite_eq_right hi2] at hi ⊢; exact hi⟩
          have hAfterT : ∀ {res : Tup Val TypeChecker.EngineWpCore.tExpE} {m6},
              (if res.1 = false then
                TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) rt 1#64
                  (onErr res.2.2.1) m6
              else TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 0) rt 1#64
                (afterR (lkTcFullStepPrev Γext 0) res.2.1) m6) →
              (if res.1 = false then
                TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 1) rt 1#64
                  (onErr res.2.2.1) m6
              else TypeChecker.EngineWpCore.cDec (lkTcFullStepPrev Γext 1) rt 1#64
                (afterR (lkTcFullStepPrev Γext 1) res.2.1) m6) := by
            intro res m6 ht
            by_cases hrf : res.1 = false
            · rw [ite_eq_left hrf] at ht ⊢; exact hDec ht
            · rw [ite_eq_right hrf] at ht ⊢
              exact hDecM ht fun _ => hAfterR
          by_cases ht9 : tg = 9#32
          · rw [ite_eq_left ht9] at h5 ⊢
            exact hCC (hCCm h5 fun _ _ => hAfterT)
          rw [ite_eq_right ht9] at h5 ⊢
          by_cases ht10 : tg = 10#32
          · rw [ite_eq_left ht10] at h5 ⊢
            exact hGetM h5 fun _ _ h => hCC (hCCm h fun _ _ => hAfterT)
          rw [ite_eq_right ht10] at h5 ⊢
          by_cases ht11 : tg = 11#32
          · rw [ite_eq_left ht11] at h5 ⊢
            exact hCC (hCCm h5 fun _ _ => hAfterT)
          rw [ite_eq_right ht11] at h5 ⊢
          by_cases ht1 : tg = 1#32
          · rw [ite_eq_left ht1] at h5 ⊢
            exact hCC (hCCm h5 fun _ _ => hAfterT)
          rw [ite_eq_right ht1] at h5 ⊢
          by_cases ht20 : tg = 2#32 ∨ tg = 0#32
          · rw [ite_eq_left ht20] at h5 ⊢
            exact hC0 (hC0m h5 fun () _ ⟨v, Rv, hmv, hv⟩ =>
              ⟨v, Rv, hmv, by dsimp only at hv ⊢; exact hDec hv⟩)
          rw [ite_eq_right ht20] at h5 ⊢
          by_cases ht3 : tg = 3#32
          · rw [ite_eq_left ht3] at h5 ⊢
            refine hGetM h5 fun u0 m6 h6 => ?_
            let mkS (Γc : Env) (m7 : Mem 64) :=
              TypeChecker.EngineWpCore.cInc Γc u0
                (TypeChecker.EngineWpCore.cCall1 Γc "lk_level_mk_succ" [i64, i64] i64
                  (rt, u0, ()) (fun su => mAdoptExpr Γc tc su
                    (fun ec => TypeChecker.EngineWpCore.cDec Γc rt 1#64 (onErr ec))
                    (fun suOk => TypeChecker.EngineWpCore.cCall1 Γc "lk_expr_mk_sort"
                      [i64, i64] i64 (rt, suOk, ()) (fun tRaw => mAdoptExpr Γc tc tRaw
                        (fun ec => TypeChecker.EngineWpCore.cDec Γc rt 1#64
                          (TypeChecker.EngineWpCore.cDec Γc rt 1#64 (onErr ec)))
                        (fun tOk => TypeChecker.EngineWpCore.cDec Γc rt 1#64
                          (TypeChecker.EngineWpCore.cDec Γc rt 1#64 (afterR Γc tOk))))))) m7
            have hMkS : ∀ {m7}, mkS (lkTcFullStepPrev Γext 0) m7 →
                mkS (lkTcFullStepPrev Γext 1) m7 := fun hs =>
              hC0 (hC0m hs fun () _ hs1 =>
                hC1 (hC1m hs1 fun su _ hs2 => by
                  dsimp only [mAdoptExpr] at hs2 ⊢
                  by_cases hsu : su = 0#64
                  · rw [ite_eq_left hsu] at hs2 ⊢
                    exact hC0 (hC0m hs2 fun () _ ⟨v, Rv, hmv, hv⟩ =>
                      ⟨v, Rv, hmv, by dsimp only at hv ⊢; exact hDec hv⟩)
                  · rw [ite_eq_right hsu] at hs2 ⊢
                    exact hC1 (hC1m hs2 fun tRaw _ hs3 => by
                      dsimp only [mAdoptExpr] at hs3 ⊢
                      by_cases htr : tRaw = 0#64
                      · rw [ite_eq_left htr] at hs3 ⊢
                        exact hC0 (hC0m hs3 fun () _ ⟨v, Rv, hmv, hv⟩ =>
                          ⟨v, Rv, hmv, by dsimp only at hv ⊢; exact hDecM hv fun _ => hDec⟩)
                      · rw [ite_eq_right htr] at hs3 ⊢
                        exact hDecM hs3 fun _ hs4 =>
                          hDecM hs4 fun _ => hAfterR)))
            by_cases hio : io = false
            · rw [ite_eq_left hio] at h6 ⊢
              refine hC1 (hC1m h6 fun ok _ h7 => ?_)
              by_cases hok0 : ok = 0#32
              · rw [ite_eq_left hok0] at h7 ⊢
                rcases h7 with ⟨v, Rv, hmv, h7⟩; refine ⟨v, Rv, hmv, ?_⟩; try dsimp only at h7 ⊢
                by_cases hv : v ≠ 0#32
                · rw [ite_eq_left hv] at h7 ⊢; exact hDec h7
                · rw [ite_eq_right hv] at h7 ⊢
                  exact hC0 (hC0m h7 fun () _ ⟨v2, Rv2, hmv2, hv2⟩ =>
                    ⟨v2, Rv2, hmv2, by dsimp only at hv2 ⊢; exact hDec hv2⟩)
              · rw [ite_eq_right hok0] at h7 ⊢; exact hMkS h7
            · rw [ite_eq_right hio] at h6 ⊢; exact hMkS h6
          rw [ite_eq_right ht3] at h5 ⊢
          by_cases ht4 : tg = 4#32
          · rw [ite_eq_left ht4] at h5 ⊢
            exact hCC (hCCm h5 fun _ _ => hAfterT)
          rw [ite_eq_right ht4] at h5 ⊢
          by_cases ht6 : tg = 6#32
          · rw [ite_eq_left ht6] at h5 ⊢
            exact hCC (hCCm h5 fun _ _ => hAfterT)
          rw [ite_eq_right ht6] at h5 ⊢
          by_cases ht7 : tg = 7#32
          · rw [ite_eq_left ht7] at h5 ⊢
            exact hCC (hCCm h5 fun _ _ => hAfterT)
          rw [ite_eq_right ht7] at h5 ⊢
          by_cases ht5 : tg = 5#32
          · rw [ite_eq_left ht5] at h5 ⊢
            exact hCC (hCCm h5 fun _ _ => hAfterT)
          rw [ite_eq_right ht5] at h5 ⊢
          by_cases ht8 : tg = 8#32
          · rw [ite_eq_left ht8] at h5 ⊢
            exact hCC (hCCm h5 fun _ _ => hAfterT)
          rw [ite_eq_right ht8] at h5 ⊢
          exact hC0 (hC0m h5 fun () _ ⟨v, Rv, hmv, hv⟩ =>
            ⟨v, Rv, hmv, by dsimp only at hv ⊢; exact hDec hv⟩)

/-- Unified `lean__tc_infer_type_core` (depth `2`) on ANY leaf expression (`lit`, `sort u`, or
`const nm us`) whose `akfExpectedTy` is `some tyE`, for both `io = false` and `io = true`! -/
theorem akf_inferLeaf_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf e eE tyE io
      m}
    {Q : Post [.bool, i64, i32]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfgMs.R_env R H e)
    (hLeaf : (∃ l, eE = .lit l) ∨ (∃ u, eE = .sort u) ∨ (∃ nm us, eE = .const nm us))
    (hExp : akfExpectedTy progNat fuelNat workCap eE = some tyE)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r ≠ 0#64 ∧ LiveExprIn H' r tyE ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (ok, r, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 2 "lean__tc_infer_type_core" [i64, i64, i64, .bool]
      [.bool, i64, i32] (cfgMs.rt, cfgMs.tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP1 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 1 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  rcases hLeaf with ⟨l, rfl⟩ | ⟨u, rfl⟩ | ⟨nm, us, rfl⟩
  · -- `.lit l`
    have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    have hFnLit : lean__tc_infer_lit ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    have hTyEq : tyE = kfLitTyExpr l := by
      cases l <;> (simp [akfExpectedTy] at hExp; exact hExp.symm)
    subst hTyEq
    refine lkTcFullRecEnv_core_intro hFnCore ?_
    change leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext 1) (cfgMs.rt, cfgMs.tc, e, io, ()) m Q
      (fun _ _ _ _ => False)
    dsimp only [leanTcInferTypeCoreSpec]
    have hHlb := hLiftExt (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.hasLooseBvars_has (e, ()) m (fun _ m' => m' = m) _ (by
        obtain ⟨hdr, R0, hda⟩ :=
          lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv (akf_inv_to_ms hm)) he
        exact ⟨hdr, (LkExpr.lit l).data, R0, hda, rfl⟩))
    refine ⟨_, hLiftP1 (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext) hHlb, ?_⟩
    rintro ⟨hlb, ⟨⟩⟩ m0b hm0b; subst m0b
    by_cases hlb0 : hlb ≠ 0#32
    · rw [ite_eq_left hlb0]
      exact akf_fail_ok (extInv := extInv) (fun hle h => extMono hle h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h))
        hm (by decide) (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
    rw [ite_eq_right hlb0]
    refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => akf_tcErrCode_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
        fun ec m2 hI2 => hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => akf_inv_to_ms hI2)
          (fun h => by cases h))
      fun kf' m1 hkf' hI1 => ?_
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
    refine ⟨_, hLiftP1 (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1b hm1b; subst m1b
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    dsimp only [leanTcInferCoreCache]
    let slot : SfCacheSlot := if io = true then .inferOnly else .infer
    have hSlotOk : slot = .infer ∨ slot = .inferOnly := by cases io <;> simp [slot]
    have hAddr : (if io = true then cfgMs.st + 64#64 else cfgMs.st + 40#64) =
        slot.addr cfgMs.st := by cases io <;> rfl
    rw [hAddr]
    refine ⟨_, hLiftP1 (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
        (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_extra (by mem_extra_idx_kfchk 32) _ _ _ _
          (akf_mapFind_infer_ok hSlotOk hI1 he fun hit m2 hI2 hHit => ?_))),
      fun _ _ hp => hp⟩
    dsimp only
    by_cases h2 : hit = 2#64
    · rw [ite_eq_left h2]
      exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hI2
        fun ec m3 hI3 => akf_recExit_ok hI3 fun m4 hI4 =>
          hQ false 0#64 ec H m4 (msStep_refl _ _ _)
            (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI4)) (fun h => by cases h)
    · rw [ite_eq_right h2]
      by_cases h0 : hit ≠ 0#64
      · rw [ite_eq_left h0]
        obtain ⟨vE, hvL, hvExp⟩ := hHit h0 h2
        have hVEq : vE = kfLitTyExpr l := by
          rw [hExp] at hvExp; injection hvExp with h; exact h.symm
        subst hVEq
        exact ⟨_, hLiftP1 (ex := Extern.mk "lk_inc" [i64] []) (by mext)
          (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
            (akf_inc_expr_ok (extInv := extInv) extMono hI2 hvL fun H3 m3 hMs3 hv3 hI3 =>
              akf_recExit_ok hI3 fun m4 hI4 =>
                hQ true hit 0#32 H3 m4 hMs3 (fun h => by cases h) fun _ =>
                  ⟨h0, hv3, akf_inv_fuel_le (by omega) hI4⟩)),
          fun _ _ hp => hp⟩
      · rw [ite_eq_right h0]
        have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
          (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
            (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 9#32 ∧ m' = m2)
              (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) he ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP1 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a; rw [ite_eq_left rfl]
        let Ql : Post [.bool, i64, i32] := fun (ok, r, _, ()) m3 => ∃ H3,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
          (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf' m3) ∧
          (ok = true → r ≠ 0#64 ∧ LiveExprIn H3 r (kfLitTyExpr l) ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 (rcAdd1 R r) A
              F d kf' m3)
        refine ⟨Ql, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLit),
          (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            akf_inferLit_ok (extInv := extInv) extMono extFramed hLiftExt hI2 he
              fun _ _ _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, ?_⟩
        rintro ⟨ok, r, ec, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
        cases ok
        · simp only [↓reduceIte]
          exact khds_dec1_inv
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h))
            (khds_recExit_inv (hF3 rfl) fun m4 hI4 =>
              hQ false 0#64 ec H3 m4 hMs3 (fun _ => msReach_fuel_le (by omega) hI4)
                (fun h => by cases h))
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hr0, hrL, hI3⟩ := hT3 rfl
          have he3 : LiveExprIn H3 e (.lit l) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRe)
              (liveExprIn_mask_iff.mpr he))
          exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h))
            ⟨_, hLiftP1 (ex := Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32])
              (by mext) (hLiftExt (ex := Extern.mk "lk_expr_map_insert"
                [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
                (sfMpzBoundLe_lift_extra (by mem_extra_idx_kfchk 33) _ _ _ _
                  (akf_mapInsert_infer_ok hSlotOk hI3 (fun hle h => extMono hle h)
                    (fun h => extFramed h) he3 hrL hExp fun ins H4 m4 hMs4 hI4 => by
                      have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
                          (lkHeapMaskTwoZone H4) :=
                        khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 (msStep_weaken_add1 hMs4)
                      dsimp only
                      by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2]
                        exact akf_failOom_ok
                          (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hI4
                          fun ec5 m5 hI5 => akf_decObj_ok (extInv := extInv)
                            (fun hle h => extMono hle h) (fun h => extFramed h)
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hI5
                            fun H6 m6 hMs6 hI6 => akf_recExit_ok hI6 fun m7 hI7 =>
                              hQ false 0#64 ec5 H6 m7
                                (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04 hMs6)
                                (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI7))
                                (fun h => by cases h)
                      · rw [ite_eq_right hi2]
                        exact akf_recExit_ok hI4 fun m5 hI5 =>
                          hQ true r 0#32 H4 m5 hMs04 (fun h => by cases h) fun _ =>
                            ⟨hr0, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                                (TwoZoneReach.root (by
                                  simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                                (liveExprIn_mask_iff.mpr hrL)),
                              akf_inv_fuel_le (by omega) hI5⟩))),
              fun _ _ hp => hp⟩
  · -- `.sort u`
    have hTyEq : tyE = .sort u.succ := by
      unfold akfExpectedTy at hExp; dsimp only at hExp; injection hExp with
        h; exact h.symm
    subst hTyEq
    exact kfc_inferCore_depth1_to_2
      (akf_inferSort_ok (extInv := extInv) (io := io) extMono extFramed hLiftExt hm he hRe hQ)
  · -- `.const nm us`
    have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    have hFnCst : lean__tc_infer_constant ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
    refine lkTcFullRecEnv_core_intro hFnCore ?_
    change leanTcInferTypeCoreSpec (lkTcFullStepPrev Γext 1) (cfgMs.rt, cfgMs.tc, e, io, ()) m Q
      (fun _ _ _ _ => False)
    dsimp only [leanTcInferTypeCoreSpec]
    have hHlb := hLiftExt (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hRtCore.hasLooseBvars_has (e, ()) m (fun _ m' => m' = m) _ (by
        obtain ⟨hdr, R0, hda⟩ :=
          lkLiveHeapInv_extract_expr_data (msReach_to_liveHeapInv (akf_inv_to_ms hm)) he
        exact ⟨hdr, (LkExpr.const nm us).data, R0, hda, rfl⟩))
    refine ⟨_, hLiftP1 (ex := Extern.mk "lk_expr_has_loose_bvars" [i64] [i32]) (by mext) hHlb, ?_⟩
    rintro ⟨hlb, ⟨⟩⟩ m0b hm0b; subst m0b
    by_cases hlb0 : hlb ≠ 0#32
    · rw [ite_eq_left hlb0]
      exact akf_fail_ok (extInv := extInv) (fun hle h => extMono hle h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h))
        hm (by decide) (liveExprIn_liveObjAtH he) (Or.inl rfl) (Or.inl rfl)
        fun ec H1 m1 hMs1 hI1 => hQ false 0#64 ec H1 m1 hMs1 (fun _ => hI1) (fun h => by cases h)
    rw [ite_eq_right hlb0]
    refine akf_scopedEnter_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hm
      (fun m1 hI1 => akf_tcErrCode_ok
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hI1 (by decide)
        fun ec m2 hI2 => hQ false 0#64 ec H m2 (msStep_refl _ _ _) (fun _ => akf_inv_to_ms hI2)
          (fun h => by cases h))
      fun kf' m1 hkf' hI1 => ?_
    have hSync := hLiftExt (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
        (msReach_syncEnv_spec (Q := fun () m' => m' = m1) (akf_inv_to_ms hI1) rfl))
    refine ⟨_, hLiftP1 (ex := Extern.mk "lk_tc_sync_env" [i64] []) (by mext) hSync, ?_⟩
    rintro ⟨⟩ m1b hm1b; subst m1b
    obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool (akf_inv_to_ms hI1)
    refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
    dsimp only [leanTcInferCoreCache]
    let slot : SfCacheSlot := if io = true then .inferOnly else .infer
    have hSlotOk : slot = .infer ∨ slot = .inferOnly := by cases io <;> simp [slot]
    have hAddr : (if io = true then cfgMs.st + 64#64 else cfgMs.st + 40#64) =
        slot.addr cfgMs.st := by cases io <;> rfl
    rw [hAddr]
    refine ⟨_, hLiftP1 (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_expr_map_find" [i64, i64, i64, i64] [i64])
        (by mext) (by decide) (by decide)
        (sfMpzBoundLe_lift_extra (by mem_extra_idx_kfchk 32) _ _ _ _
          (akf_mapFind_infer_ok hSlotOk hI1 he fun hit m2 hI2 hHit => ?_))),
      fun _ _ hp => hp⟩
    dsimp only
    by_cases h2 : hit = 2#64
    · rw [ite_eq_left h2]
      exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hI2
        fun ec m3 hI3 => akf_recExit_ok hI3 fun m4 hI4 =>
          hQ false 0#64 ec H m4 (msStep_refl _ _ _)
            (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI4)) (fun h => by cases h)
    · rw [ite_eq_right h2]
      by_cases h0 : hit ≠ 0#64
      · rw [ite_eq_left h0]
        obtain ⟨vE, hvL, hvExp⟩ := hHit h0 h2
        have hVEq : vE = tyE := by rw [hExp] at hvExp; injection hvExp with h; exact h.symm
        subst hVEq
        exact ⟨_, hLiftP1 (ex := Extern.mk "lk_inc" [i64] []) (by mext)
          (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
            (akf_inc_expr_ok (extInv := extInv) extMono hI2 hvL fun H3 m3 hMs3 hv3 hI3 =>
              akf_recExit_ok hI3 fun m4 hI4 =>
                hQ true hit 0#32 H3 m4 hMs3 (fun h => by cases h) fun _ =>
                  ⟨h0, hv3, akf_inv_fuel_le (by omega) hI4⟩)),
          fun _ _ hp => hp⟩
      · rw [ite_eq_right h0]
        have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
          (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
            (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m2)
              (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) he ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP1 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m2a ⟨rfl, hm2a⟩; subst m2a
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl]
        let Qc : Post [.bool, i64, i32] := fun (ok, r, _, ()) m3 => ∃ H3,
          MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) ∧
          (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 R A F d kf' m3) ∧
          (ok = true → r ≠ 0#64 ∧ LiveExprIn H3 r tyE ∧
            AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H3 (rcAdd1 R r) A
              F d kf' m3)
        refine ⟨Qc, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCst),
          (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            akf_inferConst_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq
              extMono extFramed hPins hEqEnv hI2 he hRe hExp
              fun _ _ _ H3 m3 hMs3 hF3 hT3 => ⟨H3, hMs3, hF3, hT3⟩⟩⟩, ?_⟩
        rintro ⟨ok, r, ec, ⟨⟩⟩ m3 ⟨H3, hMs3, hF3, hT3⟩
        cases ok
        · simp only [↓reduceIte]
          exact khds_dec1_inv
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h))
            (khds_recExit_inv (hF3 rfl) fun m4 hI4 =>
              hQ false 0#64 ec H3 m4 hMs3 (fun _ => msReach_fuel_le (by omega) hI4)
                (fun h => by cases h))
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨hr0, hrL, hI3⟩ := hT3 rfl
          have he3 : LiveExprIn H3 e (.const nm us) :=
            liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3 (rcReachMs_mask_iff.mpr hRe)
              (liveExprIn_mask_iff.mpr he))
          exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h))
            ⟨_, hLiftP1 (ex := Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32])
              (by mext) (hLiftExt (ex := Extern.mk "lk_expr_map_insert"
                [i64, i64, i64, i64, i64] [i32]) (by mext) (by decide) (by decide)
                (sfMpzBoundLe_lift_extra (by mem_extra_idx_kfchk 33) _ _ _ _
                  (akf_mapInsert_infer_ok hSlotOk hI3 (fun hle h => extMono hle h)
                    (fun h => extFramed h) he3 hrL hExp fun ins H4 m4 hMs4 hI4 => by
                      have hMs04 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H)
                          (lkHeapMaskTwoZone H4) :=
                        khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs3 (msStep_weaken_add1 hMs4)
                      dsimp only
                      by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2]
                        exact akf_failOom_ok
                          (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hI4
                          fun ec5 m5 hI5 => akf_decObj_ok (extInv := extInv)
                            (fun hle h => extMono hle h) (fun h => extFramed h)
                            (fun {_} hex h1 h2 {_ _ _} h => hLiftP1 hex (hLiftExt hex h1 h2 h)) hI5
                            fun H6 m6 hMs6 hI6 => akf_recExit_ok hI6 fun m7 hI7 =>
                              hQ false 0#64 ec5 H6 m7
                                (khd_msStep_mask_trans (akf_inv_to_ms hI2) hMs04 hMs6)
                                (fun _ => msReach_fuel_le (by omega) (akf_inv_to_ms hI7))
                                (fun h => by cases h)
                      · rw [ite_eq_right hi2]
                        exact akf_recExit_ok hI4 fun m5 hI5 =>
                          hQ true r 0#32 H4 m5 hMs04 (fun h => by cases h) fun _ =>
                            ⟨hr0, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs4
                                (TwoZoneReach.root (by
                                  simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                                (liveExprIn_mask_iff.mpr hrL)),
                              akf_inv_fuel_le (by omega) hI5⟩))),
              fun _ _ hp => hp⟩

/-- `lk_tc_infer` (depth `4`) on ANY leaf expression (`lit`, `sort u`, `const nm us`) in
`akfExpectedTy`. -/
theorem akf_lkInferLeaf_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf e eE tyE m}
      {Q : Post [i64]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfgMs.R_env R H e)
    (hLeaf : (∃ l, eE = .lit l) ∨ (∃ u, eE = .sort u) ∨ (∃ nm us, eE = .const nm us))
    (hExp : akfExpectedTy progNat fuelNat workCap eE = some tyE)
    (hQ : ∀ r H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (r ≠ 0#64 → LiveExprIn H' r tyE ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H' (rcAdd1 R r) A F d
          kf m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 4 "lk_tc_infer" [i64, i64] [i64] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hFnLk : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnCore : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcInferSpec (lkTcFullStepPrev Γext 3) (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False)
  dsimp only [lkTcInferSpec, cWrapExpE, mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let Q1 : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
    (ok = true → r ≠ 0#64 ∧ LiveExprIn H1 r tyE ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R r) A F d
        kf m1)
  refine ⟨Q1, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 4 _ _ _ _ _ _ _).mpr ⟨3, by omega,
      lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcInferSpec (lkTcFullStepPrev Γext 2) (cfgMs.rt, cfgMs.tc, e, ()) m Q1
      (fun _ _ _ _ => False)
    dsimp only [leanTcInferSpec]
    exact ⟨Q1, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnCore),
      (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
        akf_inferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq extMono extFramed
          hPins hEqEnv hm he hRe hLeaf hExp
          fun _ _ _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, fun _ _ hp => hp⟩
  · rintro ⟨ok, r, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]
      exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
        (fun {_} hex h1 h2 {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
        (hF1 rfl) fun m2 hI2 => hQ 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hr0, hrL, hI1⟩ := hT1 rfl
      exact kf_dec1_ok (fun {_} hex h1 h2 {_ _ _} h =>
        Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
        (hQ r H1 m1 hMs1 (fun h => absurd h hr0) fun _ => ⟨hrL, hI1⟩)

theorem akf_adoptErrNe0_zero_ms {Γext Ψ cfgMs rawBase extInv H0 R0 A F d kf m0 onErr onOk}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F d kf m0)
    (hErr : ∀ ec H1 m1, ec ≠ 0#32 →
      MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d kf m1 → onErr ec m1) :
    mAdoptTcRes Γext cfgMs.rt cfgMs.tc 0#64 onErr onOk m0 := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  dsimp only [mAdoptTcRes]
  obtain ⟨err0, Re0, hmE0⟩ : ∃ err0 Re0, (cell (t := i32) (cfgMs.tc + 72#64) err0 ⋆ Re0) m0 := by
    rcases hI0 with ⟨_, _, _, _, dy, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hmem
    exact ⟨dy.err, _, by fperm hmem⟩
  refine ⟨err0, Re0, hmE0, ?_⟩; dsimp only
  by_cases herr : err0 ≠ 0#32
  · rw [ite_eq_left herr, ite_eq_right (by decide)]
    exact hErr err0 H0 m0 herr (msStep_refl _ _ _) hI0
  · rw [ite_eq_right herr, ite_eq_left rfl]
    dsimp only [TypeChecker.EngineWpCore.mTcFailOom, TypeChecker.EngineWpCore.mTcFail]
    refine ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide)
      (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
        (msReach_setErr_spec (extInv := extInv) hI0 extMono (by decide)
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H1 m1 hext hI1 =>
            khd_rdErr hI1 fun ec => hErr (if ec ≠ 0#32 then ec else 15#32) H1 m1
              (by split; assumption; decide) (msStep_mask (msStep_of_heapExt hext)) hI1)),
      fun _ _ hp => hp⟩

/-- `lk_tc_is_prop` (depth `6`) on any non-Prop leaf `eE ∈ {Nat, Sort 0, Sort 1}` whose inferred
type is `.sort u` with `u.isAlwaysZero = false`: returns `0#32` (`false`, preserving `AkfTcInv`) or
`2#32` (`ERR`, preserving `SfTcMemSafeInvAtMemReachEx`)! -/
theorem akf_isProp_leaf_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf e eE u m} {Q
      : Post [i32]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs cfgMs.R_env R H e)
    (hLeaf : (∃ l, eE = .lit l) ∨ (∃ u0, eE = .sort u0) ∨ (∃ nm us, eE = .const nm us))
    (hExp : akfExpectedTy progNat fuelNat workCap eE = some (.sort u)) (huNZ : u.isAlwaysZero =
      false)
    (hQ : ∀ res H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (res = 2#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (res ≠ 2#32 → res = 0#32 ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase
        extInv H' R A F d kf m') →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 6 "lk_tc_is_prop" [i64, i64] [i32] (cfgMs.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hFnLk : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnLn : lean__tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnInf : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnES : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnESC : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnLk ?_
  change lkTcIsPropSpec (lkTcFullStepPrev Γext 5) (cfgMs.tc, e, ()) m Q (fun _ _ _ _ => False)
  dsimp only [lkTcIsPropSpec, cWrapExpB, mTcRt]
  obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt (akf_inv_to_ms hm)
  refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
  let Qln : Post [.bool, .bool, i32] := fun (ok, b, _, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
    (ok = true → b = false ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
      H1 R A F d kf m1)
  refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnLn),
    (lkTcFullRecBelow_iff Γext 6 _ _ _ _ _ _ _).mpr ⟨5, by omega,
      lkTcFullRecEnv_core_intro hFnLn ?_⟩⟩, ?_⟩
  · change leanTcIsPropSpec (lkTcFullStepPrev Γext 4) (cfgMs.rt, cfgMs.tc, e, ()) m Qln
      (fun _ _ _ _ => False)
    dsimp only [leanTcIsPropSpec]
    have hLiftP4 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
        ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        lkTcFullStepPrev Γext 4 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
      fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
    let Qinf : Post [i64] := fun (raw, ()) m1 => ∃ H1,
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
      (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
      (raw ≠ 0#64 → LiveExprIn H1 raw (.sort u) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R raw) A F
          d kf m1)
    refine ⟨Qinf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInf),
      (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨4, by omega,
        akf_lkInferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq extMono extFramed
          hPins hEqEnv hm he hRe hLeaf hExp fun _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, ?_⟩
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    by_cases hr0 : raw = 0#64
    · subst hr0
      exact akf_adoptErrNe0_zero_ms (extInv := extInv) (fun hle h => extMono hle h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
        fun _ H2 m2 _ hMs2 hI2 => ⟨H2, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2,
          fun _ => hI2, fun h => by cases h⟩
    · obtain ⟨htyL, hI1⟩ := hT1 hr0
      refine akf_adoptErrNe0_nz (extInv := extInv) (fun hle h => extMono hle h)
        (fun h => extFramed h) (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h))
        hr0 hI1
        (fun _ H2 m2 _ hMs2 hI2 => ⟨H2, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2,
          fun _ => akf_inv_to_ms hI2, fun h => by cases h⟩) ?_
      let Qes : Post [.bool, i64, i32] := fun (okS, s, _, ()) m2 => ∃ H2,
        MsStep cfgMs.R_env (rcAdd1 R raw) (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
        okS = true ∧ s = raw ∧ LiveExprIn H2 raw (.sort u) ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H2 (rcAdd1 (rcAdd1 R
          raw) raw) A F d kf m2
      refine ⟨Qes, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnES),
        (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨2, by omega,
          lkTcFullRecEnv_core_intro hFnES ?_⟩⟩, ?_⟩
      · change leanTcEnsureSortSpec (lkTcFullStepPrev Γext 1)
          (cfgMs.rt, cfgMs.tc, raw, raw, ()) m1 Qes (fun _ _ _ _ => False)
        dsimp only [leanTcEnsureSortSpec]
        exact ⟨Qes, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnESC),
          (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
            akf_ensureSortCore_sort_ok (extInv := extInv) extMono hLiftExt hI1 htyL
              fun H2 m2 hMs2 hI2 => ⟨H2, hMs2, rfl, rfl,
                liveExprIn_mask_iff.mp (liveExprIn_msStep hMs2
                  (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
                  (liveExprIn_mask_iff.mpr htyL)), hI2⟩⟩⟩, fun _ _ hp => hp⟩
      · rintro ⟨okS, s, errS, ⟨⟩⟩ m2 ⟨H2, hMs2, rfl, rfl, hty2, hI2⟩
        simp only [Bool.true_eq_false, ↓reduceIte]
        have hMs02 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) :=
          khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 (msStep_weaken_add1 hMs2)
        rcases hty2 with ⟨up, hcS, huL⟩
        have hGetU := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64])
          (by mext) (by decide) (by decide)
          (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
            (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = up ∧ m' = m2)
              (msReach_to_liveHeapInv (akf_inv_to_ms hI2)) hcS (i := 0) (by simp) (by decide)
              ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP4 (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGetU, ?_⟩
        rintro ⟨up', ⟨⟩⟩ m2a ⟨hupEq, hm2a⟩; dsimp only at hupEq; subst up'; subst m2a
        refine ⟨_, hLiftP4 (ex := Extern.mk "lk_level_normalizes_to_zero" [i64, i64] [i32])
          (by mext) (hLiftExt (ex := Extern.mk "lk_level_normalizes_to_zero" [i64, i64] [i32])
            (by mext) (by decide) (by decide)
            (kfc_normZero_exact_ok hI2 huL.1 fun z m3 hz hI3 => ?_)),
          fun _ _ hp => hp⟩
        rw [huNZ] at hz; dsimp only at hz ⊢
        by_cases hz2 : z = 2#32
        · rw [ite_eq_left hz2]
          exact akf_failOom_ok (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h))
            hI3 fun ec m4 hI4 => akf_decObj_ok (extInv := extInv) (fun hle h => extMono hle h)
              (fun h => extFramed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI4
              fun H5 m5 hMs5 hI5 => akf_decObj_ok (extInv := extInv) (fun hle h => extMono hle h)
                (fun h => extFramed h)
                (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI5
                fun H6 m6 hMs6 hI6 =>
                  ⟨H6, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs02
                    (kf_msStep_trans_add2 (akf_inv_to_ms hI4) (msStep_weaken_add1 hMs5) hMs6),
                    fun _ => akf_inv_to_ms hI6, fun h => by cases h⟩
        · rw [ite_eq_right hz2]
          have hz0 : z = 0#32 := hz.resolve_right hz2; subst hz0
          exact akf_decObj_ok (extInv := extInv) (fun hle h => extMono hle h) (fun h => extFramed h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI3
            fun H5 m5 hMs5 hI5 => akf_decObj_ok (extInv := extInv) (fun hle h => extMono hle h)
              (fun h => extFramed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI5
              fun H6 m6 hMs6 hI6 =>
                ⟨H6, khd_msStep_mask_trans (akf_inv_to_ms hm) hMs02
                  (kf_msStep_trans_add2 (akf_inv_to_ms hI3) (msStep_weaken_add1 hMs5) hMs6),
                  (fun h => by cases h), fun _ => ⟨rfl, hI6⟩⟩
  · rintro ⟨ok, b, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
    cases ok
    · simp only [↓reduceIte]
      exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
        (fun {_} hex h1 h2 {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
        (hF1 rfl) fun m2 hI2 => hQ 2#32 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨rfl, hI1⟩ := hT1 rfl
      exact hQ 0#32 H1 m1 hMs1 (fun h => by cases h) fun _ => ⟨rfl, hI1⟩

/-- `lean__tc_is_def_eq_proof_irrel` (depth `7`) when `t` is a leaf whose inferred type is a
non-Prop leaf (`Nat` → `Sort 1`, or `.lit _` → `Nat`): ALWAYS returns `(true, 2#32, 0#32)`
preserving `AkfTcInv` (or `(false, 0#32, ec)` preserving `SfTcMemSafeInvAtMemReachEx`)! -/
theorem akf_proofIrrel_leaf_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F d kf t s tE tyE u
      m}
    {Q : Post [.bool, i32, i32]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F d kf m)
    (ht : LiveExprIn H t tE) (hRt : RcReachMs cfgMs.R_env R H t)
    (hLeafT : (∃ l, tE = .lit l) ∨ (∃ u0, tE = .sort u0) ∨ (∃ nm us, tE = .const nm us))
    (hExpT : akfExpectedTy progNat fuelNat workCap tE = some tyE)
    (hLeafTy : (∃ l, tyE = .lit l) ∨ (∃ u0, tyE = .sort u0) ∨ (∃ nm us, tyE = .const nm us))
    (hExpTy : akfExpectedTy progNat fuelNat workCap tyE = some (.sort u)) (huNZ : u.isAlwaysZero =
      false)
    (hQ : ∀ ok r ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m') →
      (ok = true → r = 2#32 ∧ AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv
        H' R A F d kf m') →
      Q (ok, r, ec, ()) m') :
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
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP6 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 6 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnPI : lean__tc_is_def_eq_proof_irrel ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mfn
  have hFnInf : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnIP : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  refine lkTcFullRecEnv_core_intro hFnPI ?_
  change leanTcIsDefEqProofIrrelSpec (lkTcFullStepPrev Γext 6) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqProofIrrelSpec]
  let Qinf : Post [i64] := fun (rawT, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (rawT = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1) ∧
    (rawT ≠ 0#64 → LiveExprIn H1 rawT tyE ∧
      AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H1 (rcAdd1 R rawT) A F
        d kf m1)
  refine ⟨Qinf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInf),
    (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨4, by omega,
      akf_lkInferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq extMono extFramed
        hPins hEqEnv hm ht hRt hLeafT hExpT fun _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, hT1⟩⟩⟩, ?_⟩
  rintro ⟨rawT, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
  by_cases hr0 : rawT = 0#64
  · subst hr0
    exact akf_adoptErrNe0_zero_ms (extInv := extInv) (fun hle h => extMono hle h)
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP6 hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
      fun ec H2 m2 _ hMs2 hI2 => hQ false 0#32 ec H2 m2
        (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2) (fun _ => hI2) (fun h => by cases h)
  · obtain ⟨htyL, hI1⟩ := hT1 hr0
    refine akf_adoptErrNe0_nz (extInv := extInv) (fun hle h => extMono hle h)
      (fun h => extFramed h) (fun {_} hex h1 h2 {_ _ _} h => hLiftP6 hex (hLiftExt hex h1 h2 h))
      hr0 hI1
      (fun ec H2 m2 _ hMs2 hI2 => hQ false 0#32 ec H2 m2
        (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2)
        (fun _ => akf_inv_to_ms hI2) (fun h => by cases h)) ?_
    have hRty : RcReachMs cfgMs.R_env (rcAdd1 R rawT) H1 rawT :=
      TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
    let Qip : Post [i32] := fun (p, ()) m2 => ∃ H2,
      MsStep cfgMs.R_env (rcAdd1 R rawT) (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
      (p = 2#32 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 (rcAdd1 R rawT) A F d kf m2) ∧
      (p ≠ 2#32 → p = 0#32 ∧
        AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H2 (rcAdd1 R rawT) A
          F d kf m2)
    refine ⟨Qip, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnIP),
      (lkTcFullRecBelow_iff Γext 7 _ _ _ _ _ _ _).mpr ⟨6, by omega,
        akf_isProp_leaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq extMono extFramed
          hPins hEqEnv hI1 htyL hRty hLeafTy hExpTy huNZ
          fun _ H2 m2 hMs2 hF2 hT2 => ⟨H2, hMs2, hF2, hT2⟩⟩⟩, ?_⟩
    rintro ⟨p, ⟨⟩⟩ m2 ⟨H2, hMs2, hF2, hT2⟩
    by_cases hp2 : p = 2#32
    · rw [ite_eq_left hp2]
      exact khds_tcErrCode_inv (fun {_} hex h1 h2 {_ _ _} h => hLiftP6 hex (hLiftExt hex h1 h2 h))
        (hF2 hp2) (by decide) fun ec m3 hI3 => khds_decObj_inv (extInv := extInv)
          (fun hle h => extMono hle h) (fun h => extFramed h)
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP6 hex (hLiftExt hex h1 h2 h)) hI3
          fun H4 m4 hMs4 hI4 => hQ false 0#32 ec H4 m4
            (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1
              (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI1) (msStep_weaken_add1 hMs2) hMs4))
            (fun _ => hI4) (fun h => by cases h)
    · rw [ite_eq_right hp2]
      obtain ⟨rfl, hI2⟩ := hT2 hp2
      rw [ite_eq_left (by decide)]
      exact akf_decObj_ok (extInv := extInv) (fun hle h => extMono hle h) (fun h => extFramed h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP6 hex (hLiftExt hex h1 h2 h)) hI2
        fun H3 m3 hMs3 hI3 => hQ true 2#32 0#32 H3 m3
          (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1
            (khd_msStep_mask_trans_add1 (akf_inv_to_ms hI1) (msStep_weaken_add1 hMs2) hMs3))
          (fun h => by cases h) fun _ => ⟨rfl, hI3⟩

theorem akf_etaExp_const_false_ok
    {Γext Ψ cfgMs rawBase extInv H R A F d kf t s sNm m} {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m)
    {tNm : LkName} (ht : LiveExprIn H t (.const tNm [])) (hs : LiveExprIn H s (.const sNm []))
    (hNotRec : ∀ cinfo, cfgMs.lkenv.find? sNm = some cinfo → ∀ rv, cinfo ≠ .recInfo rv)
    (hQ : ∀ ok eq ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m' →
      (ok = true → eq = false) → Q (ok, eq, ec, ()) m') :
    lkTcFullRecEnv Γext 2 "lean__tc_try_eta_expansion_core" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := UnivMpzBoundLePart4.sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
  have hLiftP1 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 1 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hLiftP0 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnEta : lean__tc_try_eta_expansion_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  have hFnIota : lean__tc_eta_expand_iota_reduce_recursor ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  refine lkTcFullRecEnv_defEqExt_intro hFnEta ?_
  change leanTcTryEtaExpansionCoreSpec (lkTcFullStepPrev Γext 1) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcTryEtaExpansionCoreSpec]
  have hTagT := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32])
    (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m)
        (msReach_to_liveHeapInv hm) ht ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP1 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagT, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m0 ⟨rfl, hm0⟩; subst m0
  rw [ite_eq_right (by decide)]; dsimp only [leanTcTryEtaExpFallback]
  let Qi : Post [.bool, .bool, i64, i32] := fun (ok, hv, _, ec, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F d kf m1 ∧ (ok = true → hv = false)
  refine ⟨Qi, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnIota),
    (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
      lkTcFullRecEnv_defEqExt_intro hFnIota ?_⟩⟩, ?_⟩
  · change leanTcEtaExpandIotaReduceRecSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, s, ()) m
      Qi (fun _ _ _ _ => False)
    dsimp only [leanTcEtaExpandIotaReduceRecSpec]
    obtain ⟨Rst, _, hmSt, _⟩ := khds_tcStPool hm
    refine ⟨cfgMs.st, Rst, hmSt, ?_⟩
    dsimp only [TypeChecker.EngineWpCore.collectAppArgsSpec]
    have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
      (by mext) (by decide) (by decide)
      (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m ∧ n = 0#64) hm hs
        fun n hn _ _ _ => ⟨rfl, BitVec.eq_of_toNat_eq (by simpa [lkExprAppNumArgs] using hn)⟩)
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64]) (by mext) hNum, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m1 ⟨hm1, rfl⟩; subst m1; rw [ite_eq_left rfl]
    have hFree0 : ∀ {m1 res}, Qi res m1 →
        TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 0) "lk_tc_u64_vec_free" [i64, i64]
          (cfgMs.rt, 0#64, ()) (fun m' => Qi res m') m1 := fun {m1 res} hq =>
      ⟨fun () m' => m' = m1, hLiftP0 (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
        (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext) (by decide)
          (by decide) (sfMpzBoundLe_lift_asm (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree
            _ _ _ _ (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))),
        fun () m' hm' => hm' ▸ hq⟩
    rw [ite_eq_right (liveExprIn_ne_zero hs)]
    have hTagS := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
        (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m)
          (msReach_to_liveHeapInv hm) hs ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTagS, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m1a ⟨rfl, hm1a⟩; subst m1a; rw [ite_eq_right (by decide)]
    have hsLiveObj := liveExprIn_liveObjAtH hs
    rcases hs with ⟨nmP, _, hcS, hnm, _⟩
    have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) (by decide)
      (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
        (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmP ∧ m' = m)
          (msReach_to_liveHeapInv hm) hcS (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
    rintro ⟨nmP', ⟨⟩⟩ m1b ⟨hnmEq, hm1b⟩; dsimp only at hnmEq; subst nmP'; subst m1b
    have hEnvCells : ∃ R1 R2 R3 R4, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧
        (cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R2) m ∧ (cell64 cfgMs.st cfgMs.rt ⋆ R3) m ∧
        (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R4) m ∧ cfgMs.envP ≠ 0#64 := by
      rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
      unfold msTcFixedMem lkTypeCheckerMem at hmem
      exact ⟨_, _, _, _, by fperm hmem, by fperm hmem, by fperm hmem, by fperm hmem, hmEnv.1.1.1⟩
    obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4, henvNe0⟩ := hEnvCells
    refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩; dsimp only; rw [ite_eq_right henvNe0]
    refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext)
      (hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext) (by decide)
        (by decide) (khd_envFind_ok hm ⟨Re2, hme2⟩ hnm fun ci hci => ?_)), fun _ _ hp => hp⟩
    dsimp only
    by_cases hci0 : ci = 0#64
    · rw [ite_eq_left hci0]
      have hFail : TypeChecker.EngineWpCore.mTcFail (lkTcFullStepPrev Γext 0) cfgMs.tc 1#32 s 0#64
          nmP (fun ec => TypeChecker.EngineWpCore.cCall0 (lkTcFullStepPrev Γext 0)
            "lk_tc_u64_vec_free" [i64, i64] (cfgMs.rt, 0#64, ())
            (fun m' => Qi (false, false, 0#64, ec, ()) m')) m := by
        dsimp only [TypeChecker.EngineWpCore.mTcFail]
        refine ⟨_, hLiftP0 (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
          (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
            (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
              (msReach_setErr_spec (extInv := extInv) hm (fun hle h => extMono hle h) (by decide)
                hsLiveObj (Or.inl rfl)
                (by cases sNm with
                    | anonymous => exact Or.inr (Or.inl (by rw [hnm]; decide))
                    | str _ _ =>
                      rcases hnm with ⟨_, _, hc, _⟩
                      exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                        (fun ⟨_, hp, _⟩ => nomatch hp)
                    | num _ _ =>
                      rcases hnm with ⟨_, _, hc, _⟩
                      exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                        (fun ⟨_, hp, _⟩ => nomatch hp))
                fun H1 m1 hext hI1 => khd_rdErr hI1 fun ec =>
                  hFree0 (res := (false, false, 0#64, if ec ≠ 0#32 then ec else 1#32, ()))
                    ⟨H1, msStep_mask (msStep_of_heapExt hext), hI1,
                      fun h => by cases h⟩))),
          fun _ _ hp => hp⟩
      exact hFail
    · rw [ite_eq_right hci0]
      obtain ⟨cinfo, hciL, _, _, hfind⟩ := hci hci0
      have hIsR := hLiftExt (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32]) (by mext) (by decide)
        (by decide) (hEnvOps.cinfoIsRec_ok ⟨H, hm, rfl⟩
          (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL)
          (Q := fun (isr, ()) m' => m' = m ∧ isr = 0#32) fun isr hisr =>
            ⟨rfl, Classical.byContradiction fun hne => by
              have h := hisr hne; cases cinfo with
              | recInfo rv => exact hNotRec (.recInfo rv) hfind rv rfl
              | _ => simp at h⟩)
      refine ⟨_, hLiftP0 (ex := Extern.mk "lk_cinfo_is_rec" [i64] [i32]) (by mext) hIsR, ?_⟩
      rintro ⟨_, ⟨⟩⟩ m2 ⟨hm2, rfl⟩; subst m2; rw [ite_eq_left rfl]
      exact hFree0 (res := (true, false, 0#64, 0#32, ())) ⟨H, msStep_refl _ _ _, hm, fun _ => rfl⟩
  · rintro ⟨ok, hv, _, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hI1, hhv⟩
    cases ok
    · simp only [↓reduceIte]; exact hQ false false ec H1 m1 hMs1 hI1 (fun h => by cases h)
    · simp only [Bool.true_eq_false, ↓reduceIte]; rw [hhv rfl, ite_eq_right (by decide)]
      exact hQ true false 0#32 H1 m1 hMs1 hI1 fun _ => rfl

theorem akf_etaStruct_const_false_ok
    {Γext Ψ cfgMs rawBase extInv H R A F d kf t s sNm m} {Q : Post [.bool, .bool, i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False))
    (hm : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H R A F d kf m)
    (hs : LiveExprIn H s (.const sNm [])) (hRs : RcReachMs cfgMs.R_env R H s)
    (hNotCtor : ∀ cinfo, cfgMs.lkenv.find? sNm = some cinfo → ∀ cv, cinfo ≠ .ctorInfo cv)
    (hQ : ∀ ok eq ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F d kf m' →
      (ok = true → eq = false) → Q (ok, eq, ec, ()) m') :
    lkTcFullRecEnv Γext 1 "lean__tc_try_eta_struct_core" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hEnvOps := UnivMpzBoundLePart4.sfMpzBoundLe_envOps_compiled_rawExt cfgMs rawBase extInv Ψ
  have hLiftP0 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnES : lean__tc_try_eta_struct_core ∈ lkTcDefEqExtFns := by
    dsimp only [lkTcDefEqExtFns]; mfn
  refine lkTcFullRecEnv_defEqExt_intro hFnES ?_
  change leanTcTryEtaStructCoreSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcTryEtaStructCoreSpec]
  have hGf := hLiftExt (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) (by decide)
    (by decide) (msReach_getAppFn_ok
      (Q := fun (f, ()) m' => m' = m ∧ LiveExprIn H f (.const sNm []))
      hm hs hRs fun _ _ hf => ⟨rfl, hf⟩)
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_expr_get_app_fn" [i64] [i64]) (by mext) hGf, ?_⟩
  rintro ⟨sf, ⟨⟩⟩ m0 ⟨hm0, hsfL⟩; subst m0
  have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide) (by decide)
    (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
      (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 4#32 ∧ m' = m)
        (msReach_to_liveHeapInv hm) hsfL ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
  rintro ⟨_, ⟨⟩⟩ m0a ⟨rfl, hm0a⟩; subst m0a; rw [ite_eq_right (by decide)]
  obtain ⟨Rst, _, hmSt, _⟩ := khds_tcStPool hm
  refine ⟨cfgMs.st, Rst, hmSt, ?_⟩
  rcases hsfL with ⟨nmP, _, hcS, hnm, _⟩
  have hGet0 := hLiftExt (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) (by decide)
    (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _
      (liveCtor_ctorGetSpec (Q := fun x m' => x.1 = nmP ∧ m' = m)
        (msReach_to_liveHeapInv hm) hcS (i := 0) (by simp) (by decide) ⟨rfl, rfl⟩))
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_ctor_get" [i64, i32] [i64]) (by mext) hGet0, ?_⟩
  rintro ⟨nmP', ⟨⟩⟩ m0b ⟨hnmEq, hm0b⟩; dsimp only at hnmEq; subst nmP'; subst m0b
  have hEnvCells : ∃ R1 R2 R3 R4, (cell64 cfgMs.tc cfgMs.st ⋆ R1) m ∧
      (cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆ R2) m ∧ (cell64 cfgMs.st cfgMs.rt ⋆ R3) m ∧
      (cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆ R4) m ∧ cfgMs.envP ≠ 0#64 := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmEnv, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem
    exact ⟨_, _, _, _, by fperm hmem, by fperm hmem, by fperm hmem, by fperm hmem, hmEnv.1.1.1⟩
  obtain ⟨Re1, Re2, Re3, Re4, hme1, hme2, hme3, hme4, henvNe0⟩ := hEnvCells
  refine ⟨cfgMs.st, Re1, hme1, cfgMs.envP, Re2, hme2, ?_⟩; dsimp only; rw [ite_eq_right henvNe0]
  refine ⟨cfgMs.rt, Re3, hme3, cfgMs.pool, Re4, hme4, ?_⟩
  refine ⟨_, hLiftP0 (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext)
    (hLiftExt (ex := Extern.mk "lk_env_find_rt" [i64, i64, i64, i64] [i64]) (by mext) (by decide)
      (by decide) (khd_envFind_ok hm ⟨Re2, hme2⟩ hnm fun ci hci => ?_)), fun _ _ hp => hp⟩
  dsimp only
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    dsimp only [TypeChecker.EngineWpCore.mTcFail]
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
      (hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] []) (by mext)
        (by decide) (by decide)
        (sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
          (msReach_setErr_spec (extInv := extInv) hm (fun hle h => extMono hle h) (by decide)
            (liveExprIn_liveObjAtH hs) (Or.inl rfl)
            (by cases sNm with
                | anonymous => exact Or.inr (Or.inl (by rw [hnm]; decide))
                | str _ _ =>
                  rcases hnm with ⟨_, _, hc, _⟩
                  exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                    (fun ⟨_, hp, _⟩ => nomatch hp)
                | num _ _ =>
                  rcases hnm with ⟨_, _, hc, _⟩
                  exact hc.2.2.elim (fun ⟨o, ho, _⟩ => Or.inr (Or.inr ⟨o, ho⟩))
                    (fun ⟨_, hp, _⟩ => nomatch hp))
            fun H1 m1 hext hI1 => khd_rdErr hI1 fun ec =>
              hQ false false (if ec ≠ 0#32 then ec else 1#32) H1 m1
                (msStep_mask (msStep_of_heapExt hext)) hI1 (fun h => by cases h)))),
      fun _ _ hp => hp⟩
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hciL, _, _, hfind⟩ := hci hci0
    have hIsC := hLiftExt (ex := Extern.mk "lk_cinfo_is_ctor" [i64] [i32]) (by mext) (by decide)
      (by decide) (hEnvOps.cinfoIsCtor_ok ⟨H, hm, rfl⟩
        (UnivMpzBoundLePart4.liveCInfoIn_mask_iff.mpr hciL)
        (Q := fun (isc, ()) m' => m' = m ∧ isc = 0#32) fun isc hisc =>
          ⟨rfl, Classical.byContradiction fun hne => by
            have h := hisc hne; cases cinfo with
            | ctorInfo cv => exact hNotCtor (.ctorInfo cv) hfind cv rfl
            | _ => simp at h⟩)
    refine ⟨_, hLiftP0 (ex := Extern.mk "lk_cinfo_is_ctor" [i64] [i32]) (by mext) hIsC, ?_⟩
    rintro ⟨_, ⟨⟩⟩ m2 ⟨hm2, rfl⟩; subst m2; rw [ite_eq_left rfl]
    exact hQ true false 0#32 H m (msStep_refl _ _ _) hm fun _ => rfl

theorem akf_adoptErrNe0_nz_ms {Γext Ψ cfgMs rawBase extInv H0 R0 A F d kf raw m0 onErr onOk}
    (extMono : ∀ {H1 H2 R1 A1 m1}, LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
      extInv H1 R1 A1 m1 → extInv H2 R1 A1 m1)
    (extFramed : ∀ {H1 R1 A1 m1}, extInv H1 R1 A1 m1 → LkExtFramed A1 (Eq m1))
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hraw : raw ≠ 0#64)
    (hI0 : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 (rcAdd1 R0 raw) A F d kf m0)
    (hErr : ∀ ec H1 m1,
      MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F d kf m1 → onErr ec m1)
    (hOk : onOk raw m0) :
    mAdoptTcRes Γext cfgMs.rt cfgMs.tc raw onErr onOk m0 := by
  dsimp only [mAdoptTcRes]
  refine khd_rdErr hI0 fun err0 => ?_
  by_cases herr : err0 ≠ 0#32
  · rw [ite_eq_left herr, ite_eq_left hraw]
    exact khds_decObj_inv (extInv := extInv) extMono extFramed hLiftExt hI0 fun H1 m1 hMs1 hI1 =>
      khd_rdErr hI1 fun err1 => hErr err1 H1 m1 hMs1 hI1
  · rw [ite_eq_right herr, ite_eq_right hraw]; exact hOk

theorem akf_unitLike_nat_false_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv} {kB : Nat}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hkB3 : minFloor + 3 * stepCost ≤ kB) (hkBmax : kB ≤ maxB)
    {progNat fuelNat workCap stubRet bud env oc lkenv cfgMs rawBase extInv H R A F kf t s m}
    {nm : LkName} {Q : Post [.bool, .bool, i32]}
    (hLkenvEq : cfgMs.lkenv = lkenv)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb progNat fuelNat workCap stubRet))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hm : AkfTcInv progNat fuelNat workCap bud env oc lkenv cfgMs rawBase extInv H R A F 0 kf m)
    (ht : LiveExprIn H t (.const nm []))
    (hExpT : akfExpectedTy progNat fuelNat workCap (.const nm []) = some (.sort (.succ .zero)))
    (hRt : RcReachMs cfgMs.R_env R H t)
    (hQ : ∀ ok eq ec H' m',
      MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H' R A F 0 kf m' →
      (ok = true → eq = false) → Q (ok, eq, ec, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    lkTcFullRecEnv (semAt Γ1b kB) 5 "lean__tc_is_def_eq_unit_like" [i64, i64, i64, i64]
      [.bool, .bool, i32] (cfgMs.rt, cfgMs.tc, t, s, ()) m Q (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γext := semAt Γ1b kB
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m0 Q0}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex h1 h2 {xs m0 Q0} h =>
      sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM hΨLe hkB3 hkBmax ex hex h1 h2 xs m0 Q0 _ _ h
  have hLiftP4 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
      lkTcFullStepPrev Γext 4 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
    fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
  have hFnUL : lean__tc_is_def_eq_unit_like ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnInf : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnWh : lk_tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnWhLn : lean__tc_whnf ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mfn
  have hFnIul : lean__tc_is_unit_like ∈ lkTcDefEqExtFns := by dsimp only [lkTcDefEqExtFns]; mfn
  have hWhSort : ∀ {H0 R0 m0 p},
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H0 R0 A F 0 kf m0 →
      LiveExprIn H0 p (.sort (.succ .zero)) → RcReachMs cfgMs.R_env R0 H0 p →
      ∀ {Qw : Post [i64]},
        (∀ raw H1 m1, MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) →
          (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F 0 kf m1) →
          (raw ≠ 0#64 → raw = p ∧ LiveExprIn H1 p (.sort (.succ .zero)) ∧
            SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 (rcAdd1 R0 p) A F 0 kf m1) →
          Qw (raw, ()) m1) →
        lkTcFullRecEnv Γext 2 "lk_tc_whnf" [i64, i64] [i64] (cfgMs.tc, p, ()) m0 Qw
          (fun _ _ _ _ => False) := by
    intro H0 R0 m0 p hI0 hp hRp Qw hQw
    refine lkTcFullRecEnv_core_intro hFnWh ?_
    change lkTcWhnfSpec (lkTcFullStepPrev Γext 1) (cfgMs.tc, p, ()) m0 Qw (fun _ _ _ _ => False)
    dsimp only [lkTcWhnfSpec, cWrapExpE, mTcRt]
    obtain ⟨R1, R2, hm1, hm2⟩ := khds_tcStRt hI0
    refine ⟨cfgMs.st, R1, hm1, cfgMs.rt, R2, hm2, ?_⟩
    let Qln : Post [.bool, i64, i32] := fun (ok, r, _, ()) m1 => ∃ H1,
      MsStep cfgMs.R_env R0 (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1) ∧
      (ok = false → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R0 A F 0 kf m1) ∧
      (ok = true → r = p ∧ LiveExprIn H1 p (.sort (.succ .zero)) ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 (rcAdd1 R0 p) A F 0 kf m1)
    refine ⟨Qln, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWhLn),
      (lkTcFullRecBelow_iff Γext 2 _ _ _ _ _ _ _).mpr ⟨1, by omega,
        lkTcFullRecEnv_core_intro hFnWhLn ?_⟩⟩, ?_⟩
    · change leanTcWhnfSpec (lkTcFullStepPrev Γext 0) (cfgMs.rt, cfgMs.tc, p, ()) m0 Qln
        (fun _ _ _ _ => False)
      dsimp only [leanTcWhnfSpec]
      refine khd_rdErr hI0 fun err0 => ?_
      by_cases he0 : err0 ≠ 0#32
      · rw [ite_eq_left he0]; exact ⟨H0, msStep_refl _ _ _, fun _ => hI0, fun h => by cases h⟩
      · rw [ite_eq_right he0]
        have hLiftP0 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
            ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
            lkTcFullStepPrev Γext 0 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
          fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
        have hTag := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
          (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
            (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 3#32 ∧ m' = m0)
              (msReach_to_liveHeapInv hI0) hp ⟨rfl, rfl⟩))
        refine ⟨_, hLiftP0 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag, ?_⟩
        rintro ⟨_, ⟨⟩⟩ m0a ⟨rfl, hm0a⟩; subst m0a
        rw [ite_eq_left (by decide)]
        refine ⟨_, hLiftP0 (ex := Extern.mk "lk_inc" [i64] []) (by mext)
          (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has _ _ _ _
              (msReach_lk_inc_spec hI0 (fun hle h => extMono hle h) (liveExprIn_liveObjAtH hp)
                fun H1 m1 hMs1 hI1 => ⟨H1, msStep_mask (msStep_of_heapExt hMs1),
                  (fun h => by cases h),
                  fun _ => ⟨rfl, liveExprIn_mask_iff.mp (liveExprIn_msStep
                    (msStep_mask (msStep_of_heapExt hMs1))
                    (rcReachMs_mask_iff.mpr hRp) (liveExprIn_mask_iff.mpr hp)), hI1⟩⟩))),
          fun _ _ hp => hp⟩
    · rintro ⟨ok, r, ec, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
      cases ok
      · simp only [↓reduceIte]
        exact UnivV2LiveKissatHitDefEqInfer.khds_ensureErr_inv
          (fun {_} hex h1 h2 {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
          (hF1 rfl) fun m2 hI2 => hQw 0#64 H1 m2 hMs1 (fun _ => hI2) (fun h => absurd rfl h)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨hrEq, hp1, hI1⟩ := hT1 rfl; subst r
        exact khds_dec1_inv (fun {_} hex h1 h2 {_ _ _} h =>
          Or.inr ⟨List.mem_map_of_mem hex, hLiftExt hex h1 h2 h⟩)
          (hQw p H1 m1 hMs1 (fun h => absurd h (liveExprIn_ne_zero hp1)) fun _ => ⟨rfl, hp1, hI1⟩)
  refine lkTcFullRecEnv_core_intro hFnUL ?_
  change leanTcIsDefEqUnitLikeSpec (lkTcFullStepPrev Γext 4) (cfgMs.rt, cfgMs.tc, t, s, ()) m Q
    (fun _ _ _ _ => False)
  dsimp only [leanTcIsDefEqUnitLikeSpec]
  let Qinf : Post [i64] := fun (raw, ()) m1 => ∃ H1,
    MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) ∧
    (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 R A F 0 kf m1) ∧
    (raw ≠ 0#64 → LiveExprIn H1 raw (.sort (.succ .zero)) ∧
      SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H1 (rcAdd1 R raw) A F 0 kf m1)
  refine ⟨Qinf, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnInf),
    (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨4, by omega,
      akf_lkInferLeaf_ok (extInv := extInv) api ro hΨM hΨLe hkB3 hkBmax hLkenvEq extMono extFramed
        hPins hEqEnv hm ht hRt (Or.inr (Or.inr ⟨_, _, rfl⟩)) hExpT
        fun _ H1 m1 hMs1 hF1 hT1 => ⟨H1, hMs1, hF1, fun h =>
          let ⟨hL, hI⟩ := hT1 h; ⟨hL, akf_inv_to_ms hI⟩⟩⟩⟩, ?_⟩
  rintro ⟨tt0, ⟨⟩⟩ m1 ⟨H1, hMs1, hF1, hT1⟩
  by_cases htt0 : tt0 = 0#64
  · subst htt0
    exact akf_adoptErrNe0_zero_ms (extInv := extInv) (fun hle h => extMono hle h)
      (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) (hF1 rfl)
      fun ec H2 m2 _ hMs2 hI2 => hQ false false ec H2 m2
        (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2) hI2 (fun h => by cases h)
  · obtain ⟨httL, hI1⟩ := hT1 htt0
    refine akf_adoptErrNe0_nz_ms (extInv := extInv) (fun hle h => extMono hle h)
      (fun h => extFramed h) (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h))
      htt0 hI1
      (fun ec H2 m2 hMs2 hI2 => hQ false false ec H2 m2
        (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 hMs2) hI2 (fun h => by cases h)) ?_
    have hRtt0 : RcReachMs cfgMs.R_env (rcAdd1 R tt0) H1 tt0 :=
      TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
    let Qw1 : Post [i64] := fun (raw, ()) m2 => ∃ H2,
      MsStep cfgMs.R_env (rcAdd1 R tt0) (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2) ∧
      (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 (rcAdd1 R tt0) A F 0 kf m2) ∧
      (raw ≠ 0#64 → raw = tt0 ∧ LiveExprIn H2 tt0 (.sort (.succ .zero)) ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H2 (rcAdd1 (rcAdd1 R tt0) tt0) A F 0 kf m2)
    refine ⟨Qw1, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWh),
      (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨2, by omega,
        hWhSort hI1 httL hRtt0 fun _ H2 m2 hMs2 hF2 hT2 => ⟨H2, hMs2, hF2, hT2⟩⟩⟩, ?_⟩
    rintro ⟨tTy, ⟨⟩⟩ m2 ⟨H2, hMs2, hF2, hT2⟩
    by_cases ht20 : tTy = 0#64
    · subst ht20
      exact akf_adoptErrNe0_zero_ms (extInv := extInv) (fun hle h => extMono hle h)
        (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) (hF2 rfl)
        fun ec H3 m3 _ hMs3 hI3 => khds_decObj_inv (extInv := extInv)
          (fun hle h => extMono hle h) (fun h => extFramed h)
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI3
          fun H4 m4 hMs4 hI4 => hQ false false ec H4 m4
            (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1
              (khd_msStep_mask_trans_add1 hI1
                (msStep_weaken_add1 (khd_msStep_mask_trans hI1 hMs2 hMs3)) hMs4))
            hI4 (fun h => by cases h)
    · obtain ⟨ht2Eq, htt2, hI2⟩ := hT2 ht20; subst tTy
      have hMs02 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) :=
        khd_msStep_mask_trans (akf_inv_to_ms hm) hMs1 (msStep_weaken_add1 hMs2)
      refine akf_adoptErrNe0_nz_ms (extInv := extInv) (fun hle h => extMono hle h)
        (fun h => extFramed h) (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h))
        ht20 hI2
        (fun ec H3 m3 hMs3 hI3 => khds_decObj_inv (extInv := extInv)
          (fun hle h => extMono hle h) (fun h => extFramed h)
          (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI3
          fun H4 m4 hMs4 hI4 => hQ false false ec H4 m4
            (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs02
              (kf_msStep_trans_add2 hI2 (msStep_weaken_add1 hMs3) hMs4))
            hI4 (fun h => by cases h)) ?_
      -- Step 3: `lean__tc_is_unit_like(rt, tc, tt0)` (depth 3) → `false`!
      let Qul : Post [.bool, .bool, i32] := fun (okU, ul, ecU, ()) m3 => ∃ H3,
        MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R tt0) tt0)
          (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) ∧
        SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H3 (rcAdd1 (rcAdd1 R tt0) tt0) A F 0 kf m3 ∧
        (okU = true → ul = false)
      refine ⟨Qul, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_defEqExt hFnIul),
        (lkTcFullRecBelow_iff Γext 5 _ _ _ _ _ _ _).mpr ⟨3, by omega,
          lkTcFullRecEnv_defEqExt_intro hFnIul ?_⟩⟩, ?_⟩
      · change leanTcIsUnitLikeSpec (lkTcFullStepPrev Γext 2) (cfgMs.rt, cfgMs.tc, tt0, ()) m2 Qul
          (fun _ _ _ _ => False)
        dsimp only [leanTcIsUnitLikeSpec]
        have hLiftP2 : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
            ∀ {xs m0 Q0}, Γext ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) →
            lkTcFullStepPrev Γext 2 ex.name ex.as ex.rs xs m0 Q0 (fun _ _ _ _ => False) :=
          fun {ex} hex {_ _ _} h => Or.inr ⟨List.mem_map_of_mem hex, h⟩
        obtain ⟨Rp1, Rp2, hmp1, hmp2⟩ := khds_tcStPool hI2
        refine ⟨cfgMs.st, Rp1, hmp1, cfgMs.pool, Rp2, hmp2, ?_⟩
        dsimp only [TypeChecker.EngineWpDefEq.mScopedLctxEnter]
        obtain ⟨num0, Rlc, hml⟩ : ∃ num0 R1,
            (cell64 (cfgMs.tc + 8#64) 1#64 ⋆ cell64 (cfgMs.tc + 16#64) num0 ⋆ R1) m2 := by
          rcases hI2 with ⟨_, _, _, Hr, dy, _, _, _, _, _, _, _, nd, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, hch, _, _, _, hmem⟩
          cases nd with
          | nil =>
            have hdyH : dy.head = 1#64 :=
              ((fun {x : BitVec 64} (h : UnivTcTotalTermBase.LiveLctxChainMemSafe Hr [] x) =>
                match h with | .nil => rfl) :
                ∀ {x : BitVec 64}, UnivTcTotalTermBase.LiveLctxChainMemSafe Hr [] x → x = 1#64)
                hch
            unfold msTcFixedMem lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem at hmem
            rw [hdyH, show cfgMs.tc + 8#64 + 8#64 = cfgMs.tc + 16#64 by rw [BitVec.add_assoc]; rfl]
              at hmem
            exact ⟨dy.numIdx, _, by fperm hmem⟩
          | cons _ _ => cases hlen
        refine ⟨1#64, num0, Rlc, hml, ?_⟩
        refine ⟨_, hLiftP2 (ex := Extern.mk "lk_inc" [i64] []) (by mext)
          (hLiftExt (ex := Extern.mk "lk_inc" [i64] []) (by mext) (by decide) (by decide)
            (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has _ _ _ _
              (msReach_lk_inc_spec hI2 (fun hle h => extMono hle h) (Or.inr (Or.inl (by decide)))
                fun H3 m3 hMs3 hI3 => ?_))),
          fun _ _ hp => hp⟩
        have hMs3m : MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R tt0) tt0)
            (lkHeapMaskTwoZone H2) (lkHeapMaskTwoZone H3) :=
          msStep_mask (msStep_of_heapExt hMs3)
        have htt3 : LiveExprIn H3 tt0 (.sort (.succ .zero)) :=
          liveExprIn_mask_iff.mp (liveExprIn_msStep hMs3m
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            (liveExprIn_mask_iff.mpr htt2))
        have hRtt3 : RcReachMs cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) H3 tt0 :=
          TwoZoneReach.root (by
            simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
        have hLctxExit : ∀ {H' m' res},
            MsStep cfgMs.R_env (rcAdd1 (rcAdd1 R tt0) tt0) (lkHeapMaskTwoZone H2)
              (lkHeapMaskTwoZone H') →
            SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
              (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) A F 0 kf m' →
            (res.1 = true → res.2.1 = false) →
            TypeChecker.EngineWpDefEq.mScopedLctxExit (lkTcFullStepPrev Γext 2) cfgMs.rt cfgMs.tc
              1#64 num0 (fun m'' => Qul res m'') m' := by
          intro H' m' res hMs' hI' hres
          dsimp only [TypeChecker.EngineWpDefEq.mScopedLctxExit]
          rcases hI' with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hmF, hAF, hFr,
            hmE, hmEnv, hRaw, hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc,
            hLive, hcsWf, hfl, herr0, h1d, h2d, h3d, hlen, hch, hlp, hng, hngIdx, hmem⟩
          cases nd with
          | cons _ _ => cases hlen
          | nil =>
            have hdyH : dy.head = 1#64 :=
              ((fun {x : BitVec 64} (h : UnivTcTotalTermBase.LiveLctxChainMemSafe Hr [] x) =>
                match h with | .nil => rfl) :
                ∀ {x : BitVec 64}, UnivTcTotalTermBase.LiveLctxChainMemSafe Hr [] x → x = 1#64)
                hch
            let dy' := { dy with head := 1#64, numIdx := num0 }
            let Rlc' : Mem 64 → Prop :=
              LkTwoZoneExtInv cfgMs.rt Hr LkPersistMap.empty
                (allocMapUnion (allocMapUnion rawBase (allocMapUnion Ae cs.bufLive)) A) ⋆
              cell64 cfgMs.tc cfgMs.st ⋆ cell64 (cfgMs.tc + 8#64 + 16#64) cfgMs.pool ⋆
              cell (t := i32) (cfgMs.tc + 32#64) cfgMs.defSafety ⋆
              cell (t := i32) (cfgMs.tc + 36#64) dy.er ⋆
              cell64 (cfgMs.tc + 40#64) dy.lpP ⋆ cell64 (cfgMs.tc + 48#64) dy.recD ⋆
              cell64 (cfgMs.tc + 56#64) dy.maxRecD ⋆ cell64 (cfgMs.tc + 64#64) dy.fl ⋆
              TypeChecker.EngineProofs.lkKernelDiagMem (cfgMs.tc + 72#64) dy.err dy.pad dy.d1
                dy.d2 dy.dn ⋆
              cell64 (cfgMs.tc + 104#64) cfgMs.hooks ⋆ cell64 (cfgMs.tc + 112#64) cfgMs.natMax ⋆
              cell64 cfgMs.st cfgMs.rt ⋆ cell64 (cfgMs.st + 8#64) cfgMs.pool ⋆
              cell64 (cfgMs.st + 16#64) cfgMs.envP ⋆
              TypeChecker.LocalCtxProofs.lkNameGenMem (cfgMs.st + 24#64) np ni ⋆
              cell64 (cfgMs.st + 208#64)
                (TypeChecker.EngineWpState.lkTcEnvVerTag cfgMs.envP cfgMs.envVer) ⋆
              cs.mem cfgMs.st ⋆ Eq mEnv ⋆ Eq mE ⋆ Eq mF
            have hml' : (cell64 (cfgMs.tc + 8#64) 1#64 ⋆
                cell64 (cfgMs.tc + 16#64) dy.numIdx ⋆ Rlc') m' := by
              unfold msTcFixedMem lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem at hmem
              rw [hdyH, show cfgMs.tc + 8#64 + 8#64 = cfgMs.tc + 16#64 by
                rw [BitVec.add_assoc]; rfl] at hmem
              dsimp only [Rlc']; fperm hmem
            refine ⟨1#64, dy.numIdx, Rlc', hml', fun m'' hm'' => ?_⟩
            have hLocEq : UnivTcTotalTermEnv.msLocRc dy' cs Rp np =
                UnivTcTotalTermEnv.msLocRc dy cs Rp np := by
              funext q
              simp only [UnivTcTotalTermEnv.msLocRc, UnivTcTotalTermBase.diagRc, dy', hdyH]
            have hI'' : SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H'
                (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) A F 0 kf m'' :=
              ⟨mF, mE, mEnv, Hr, dy', cs, Rp, Re, Ae, np, ni, pn, [], hmF, hAF, hFr, hmE, hmEnv,
               hRaw, by rw [hLocEq]; exact hSub, hd1, hd2, hd3, hd4, hwf, hnd, hmd, hmpz, hmpzLe,
               hcsSz, by rw [hLocEq]; exact hrc, by rw [hLocEq]; exact hLive, hcsWf, hfl, herr0,
               h1d, h2d, h3d, rfl, .nil, hlp, hng, hngIdx, by
                 unfold msTcFixedMem lkTypeCheckerMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
                 dsimp only [dy', Rlc'] at hm'' ⊢
                 rw [show cfgMs.tc + 8#64 + 8#64 = cfgMs.tc + 16#64 by
                   rw [BitVec.add_assoc]; rfl]
                 fperm hm''⟩
            exact khds_decObj_inv (extInv := extInv) (fun hle h => extMono hle h)
              (fun h => extFramed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP2 hex (hLiftExt hex h1 h2 h)) hI''
              fun H4 m4 hMs4 hI4 => ⟨H4, khd_msStep_mask_trans hI2 hMs' hMs4, hI4, hres⟩
        let Qw2 : Post [i64] := fun (raw, ()) m4 => ∃ H4,
          MsStep cfgMs.R_env (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) (lkHeapMaskTwoZone H3)
            (lkHeapMaskTwoZone H4) ∧
          (raw = 0#64 → SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4
            (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) A F 0 kf m4) ∧
          (raw ≠ 0#64 → raw = tt0 ∧ LiveExprIn H4 tt0 (.sort (.succ .zero)) ∧
            SfTcMemSafeInvAtMemReachEx cfgMs rawBase extInv H4
              (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R tt0) tt0) 1#64) tt0) A F 0 kf m4)
        refine ⟨Qw2, Or.inl ⟨List.mem_map_of_mem (lkTcFullRecMod_mem_core hFnWh),
          (lkTcFullRecBelow_iff Γext 3 _ _ _ _ _ _ _).mpr ⟨2, by omega,
            hWhSort hI3 htt3 hRtt3 fun _ H4 m4 hMs4 hF4 hT4 => ⟨H4, hMs4, hF4, hT4⟩⟩⟩, ?_⟩
        rintro ⟨ind0, ⟨⟩⟩ m4 ⟨H4, hMs4, hF4, hT4⟩
        by_cases hi0 : ind0 = 0#64
        · subst hi0
          exact akf_adoptErrNe0_zero_ms (extInv := extInv) (fun hle h => extMono hle h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP2 hex (hLiftExt hex h1 h2 h)) (hF4 rfl)
            fun ec H5 m5 _ hMs5 hI5 => hLctxExit (res := (false, false, ec, ()))
              (khd_msStep_mask_trans hI2 hMs3m
                (msStep_weaken_add1 (khd_msStep_mask_trans hI3 hMs4 hMs5))) hI5
              (fun h => by cases h)
        · obtain ⟨hiEq, htt4, hI4⟩ := hT4 hi0; subst ind0
          refine akf_adoptErrNe0_nz_ms (extInv := extInv) (fun hle h => extMono hle h)
            (fun h => extFramed h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP2 hex (hLiftExt hex h1 h2 h))
            hi0 hI4
            (fun ec H5 m5 hMs5 hI5 => hLctxExit (res := (false, false, ec, ()))
              (khd_msStep_mask_trans hI2 hMs3m
                (msStep_weaken_add1 (khd_msStep_mask_trans hI3 hMs4 hMs5))) hI5
              (fun h => by cases h)) ?_
          refine ⟨1, ?_⟩; dsimp only [leanTcUnitPiLoop]
          have hTag3 := hLiftExt (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) (by decide)
            (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has _ _ _ _
              (liveExprIn_lkObjTagSpec (Q := fun x m' => x.1 = 3#32 ∧ m' = m4)
                (msReach_to_liveHeapInv hI4) htt4 ⟨rfl, rfl⟩))
          refine ⟨_, hLiftP2 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag3, ?_⟩
          rintro ⟨_, ⟨⟩⟩ m4a ⟨rfl, hm4a⟩; subst m4a; rw [ite_eq_right (by decide)]
          dsimp only [leanTcUnitAfterPi, TypeChecker.EngineWpCore.collectAppArgsSpec]
          have hNum := hLiftExt (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
            (by mext) (by decide) (by decide)
            (msReach_getAppNumArgs_ok (Q := fun (n, ()) m' => m' = m4 ∧ n = 0#64) hI4 htt4
              fun n hn _ _ _ => ⟨rfl, BitVec.eq_of_toNat_eq (by simpa [lkExprAppNumArgs] using hn)⟩)
          refine ⟨_, hLiftP2 (ex := Extern.mk "lk_expr_get_app_num_args" [i64] [i64])
            (by mext) hNum, ?_⟩
          rintro ⟨_, ⟨⟩⟩ m4b ⟨hm4b, rfl⟩; subst m4b; rw [ite_eq_left rfl, ite_eq_right hi0]
          refine ⟨_, hLiftP2 (ex := Extern.mk "lk_obj_tag" [i64] [i32]) (by mext) hTag3, ?_⟩
          rintro ⟨_, ⟨⟩⟩ m4c ⟨rfl, hm4c⟩; subst m4c; rw [ite_eq_left (by decide)]
          dsimp only [leanTcUnitClean]
          refine ⟨fun () m' => m' = m4,
            hLiftP2 (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext)
              (hLiftExt (ex := Extern.mk "lk_tc_u64_vec_free" [i64, i64] []) (by mext) (by decide)
                (by decide) (sfMpzBoundLe_lift_asm
                  (sfAssemblyCore_whnfRecCompiledSpecs Ψ).has_u64VecFree _ _ _ _
                  (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl]))), ?_⟩
          rintro ⟨⟩ m4d hm4d; subst m4d
          exact khds_decObj_inv (extInv := extInv) (fun hle h => extMono hle h)
            (fun h => extFramed h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP2 hex (hLiftExt hex h1 h2 h)) hI4
            fun H5 m5 hMs5 hI5 => hLctxExit (res := (true, false, 0#32, ()))
              (khd_msStep_mask_trans hI2 hMs3m
                (msStep_weaken_add1 (khd_msStep_mask_trans hI3 hMs4 hMs5))) hI5 fun _ => rfl
      · rintro ⟨okU, ul, ecU, ⟨⟩⟩ m3 ⟨H3, hMs3, hI3, hul⟩
        have hMs03 : MsStep cfgMs.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H3) :=
          khd_msStep_mask_trans (akf_inv_to_ms hm) hMs02
            (msStep_weaken_add1 (msStep_weaken_add1 hMs3))
        cases okU
        · simp only [↓reduceIte]
          exact khds_decObj_inv (extInv := extInv) (fun hle h => extMono hle h)
            (fun h => extFramed h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI3
            fun H4 m4 hMs4 hI4 => khds_decObj_inv (extInv := extInv) (fun hle h => extMono hle h)
              (fun h => extFramed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI4
              fun H5 m5 hMs5 hI5 => hQ false false ecU H5 m5
                (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs03
                  (kf_msStep_trans_add2 hI3 (msStep_weaken_add1 hMs4) hMs5)) hI5
                (fun h => by cases h)
        · simp only [Bool.true_eq_false, ↓reduceIte]; rw [hul rfl, ite_eq_left rfl]
          exact khds_decObj_inv (extInv := extInv) (fun hle h => extMono hle h)
            (fun h => extFramed h)
            (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI3
            fun H4 m4 hMs4 hI4 => khds_decObj_inv (extInv := extInv) (fun hle h => extMono hle h)
              (fun h => extFramed h)
              (fun {_} hex h1 h2 {_ _ _} h => hLiftP4 hex (hLiftExt hex h1 h2 h)) hI4
              fun H5 m5 hMs5 hI5 => hQ true false 0#32 H5 m5
                (khd_msStep_mask_trans (akf_inv_to_ms hm) hMs03
                  (kf_msStep_trans_add2 hI3 (msStep_weaken_add1 hMs4) hMs5)) hI5 fun _ => rfl

end

#assert_std3 akf_nat_pin_induct
#assert_std3 akf_nat_u64_defEq
#assert_std3 kf_tr_const_nat
#assert_std3 kf_tr_const_u64
#assert_std3 kf_msStep_trans_add2
#assert_std3 akf_updEr_ok
#assert_std3 akf_wrEr_ok
#assert_std3 kf_wrEr_ms
#assert_std3 akf_updLp_nil_ok
#assert_std3 akf_unfoldDef_u64_ok
#assert_std3 akf_tryUnfoldProjApp_nonProj_ok
#assert_std3 akf_offsetUndef_nonNat_ok
#assert_std3 akf_inferLeaf_ok
#assert_std3 akf_lkInferLeaf_ok
#assert_std3 akf_isProp_leaf_ok
#assert_std3 akf_proofIrrel_leaf_ok
#assert_std3 akf_etaExp_const_false_ok
#assert_std3 akf_etaStruct_const_false_ok
#assert_std3 akf_adoptErrNe0_zero_ms
#assert_std3 akf_adoptErrNe0_nz_ms
#assert_std3 akf_unitLike_nat_false_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksTcCheck
