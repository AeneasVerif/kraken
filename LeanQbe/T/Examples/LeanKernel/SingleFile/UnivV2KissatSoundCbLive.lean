/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDecl
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Kissat Real Live-Hook (`hooks ≠ 0#64`) Dispatch & Top-Level Master Soundness
(`SingleFile/UnivV2KissatSoundCbLive`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Wires REAL LIVE `hooks ≠ 0#64` (`lk_sf_v2_accel_cb` → `lk_sf_v2_native_bin5_cb` → LIVE
`bv_solve_bytes_buf` + `lk_sf_verify_env_pinned` → `V2KissatLiveNb5Hit` → `V2DynHitSoundB8` →
`IsDefEqCastB`) all the way through `lk_cpp0_try_reduce_accel_gated`, `lk_tc_accel_dispatch`,
all 7 TC entries, all 4 V2 TC adapters, `UnivM4ArbCircuitSound`, and non-inductive
`lk_env_add_decl` (**ZERO `hooks = 0#64` shortcut, ZERO `hCb`, ZERO `hJitExec`, ZERO global pin
assumptions, ZERO zeta-dead hypotheses**):

1. **`SfV2KissatLiveTcStateAt`**: pure `def` bundling live Mode-V `SfV2KissatSoundExtInv`
   (`hooks ≠ 0#64`) + `lkEnvCovPinsCacheSound` + `LkTwoZoneExtInv` + `lkTypeCheckerMem` +
   `lkNameGenMem` + `SfTcCaches` + `lkEnvLiveMemVerCov`.
2. **`sfV2Kissat_tryReduceAccelGated_live_sound`**: proves `lkCpp0TryReduceAccelGatedSpec Ψ`
   with **REAL LIVE `cfg.base.hooks ≠ 0#64`** by executing real compiled `lk_sf_v2_accel_cb` via
   `lkSfV2AccelCb_kissat_live_sound`, proving groundness of `lkV2Nb5OutExpr rc` on hit, and
   delivering `V2KissatLiveNb5Hit ∧ V2DynHitSoundB8` + `IsDefEqCastB`!
3. **`sfV2Kissat_tcAccelDispatch_live_sound`**: executes REAL compiled `lk_tc_accel_dispatch`
   with **REAL LIVE `cfg.base.hooks ≠ 0#64`** in BOTH `sfFullCompiledTcEnv Ψ` AND `725`-fn
   `sfMasterTcCbClosedEnv ro Ψ`, calling `sfV2Kissat_tryReduceAccelGated_live_sound`!
4. **`sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128`**: zero-`hCb`, zero-`hJitExec`, live-hook
   (`cfg.base.hooks ≠ 0#64`) master soundness combining live `lk_cpp0_try_reduce_accel_gated`,
   live `lk_tc_accel_dispatch`, unconditional `bvSolveVerifiedBin` `ModuleOk`, `sfTcAll7CicIn`,
   ALL `4/4` compiled `lk_sf_v2_ad_*` adapters, AND dynamic `PinPass →
   m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound`!
5. **`sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound`**: zero-`hCb`, zero-`hJitExec`, live-hook
   (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) non-inductive `lk_env_add_decl` soundness paired with
   live `mv_kissat_cic` 12-pin `lk_cpp0_try_reduce_accel_gated` + `lk_tc_accel_dispatch`
   soundness!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbLive

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsWhnf Env.AddDecl Env.AddDeclProofs
open Env.DeclCicBridge Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase (upCell64_det)
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.LocalCtx
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
  (lkTcInitSpec lkTypeCheckerMem lkKernelDiagMem lkTcSetErrSpec)
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Qbe3WpKernelSound Accel.Hook.Spec Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 WpDecode FullWpCanon FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData)
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpZone (sfOpsDenEnvFramedZone sfOpsLkHeapDenFramedZone)
open UnivArenaSnapWpZoneOps (sfEnvAddDecl0Spec)
open UnivNativeBinSlabIndepBitblast (bvSolve_universal_alignedSlabIndep)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (SfFVarStore liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg sfRcReach rcUnit lkEnvLiveMemVerCov sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion lkExtFramed_union)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv sfAssemblyCore_lift_full)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv sfMasterBotRemEnv sfFullCompiledTcEnv_sub_master)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivTcBudgetStepSoundBase UnivTcBudgetStepSoundLift UnivTcBudgetStepSoundTop
open UnivMpzBoundLeBase UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2AccelSoundBase (lkV2Nb5OutExpr V2Nb5EnvPinnedFaithfulB8)
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2AccelSoundTop (SfV2AdOpsRoMatch sfV2Ad4SpecsAt sfV2CanonΓAd sfV2AdCode
  sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2PinRoDecode UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynTop UnivV2PinDynKissat
open UnivV2PinFullLink UnivM4ArbCircuitSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2DriverBodyCloseSound (v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128)
open UnivV2SoundStepLeafCloseAddDecl (sfV2Leaf_addDecl_nonInd_sound)
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatSoundCbLive leaked arch imports: {arch.toList}"

/-! ## 1. Internal Helpers: Groundness of `lkV2Nb5OutExpr`, Hooks Lens, & `AllocMap` Algebra -/

private theorem ksl_extInv_hooks_lens {ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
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
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 singH [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer,
    by fperm hmE, fun inH' hi' mi' rj' mExt' hmE' =>
    ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hi', mi', rj', mvEnv, mvEnvVer, tcCs, R_pin, ngPfx, ngIdx,
      pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      by fperm hmE'⟩⟩

private theorem ksl_extInv_framed {ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
    nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook
    H R_ext A_ext mExt}
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt) :
    LkExtFramed A_ext (Eq mExt) :=
  UnivV2LoopInvAlignKissatCb.sfV2KissatPlugExtInv_framed (sfV2KissatSoundExtInv_to_plug hPlug)

private theorem ksl_allocMapUnion_insert_left {A B : AllocMap} {p : BitVec 64} {n : Nat} :
    (allocMapUnion A B).insert p n = allocMapUnion (A.insert p n) B := by
  funext q
  unfold allocMapUnion AllocMap.insert
  by_cases hq : q = p
  · subst hq; simp
  · simp [hq]

private theorem ksl_allocMapUnion_erase_left {A B : AllocMap} {p : BitVec 64}
    (hB : B p = none) :
    (allocMapUnion A B).erase p = allocMapUnion (A.erase p) B := by
  funext q
  unfold allocMapUnion AllocMap.erase
  by_cases hq : q = p
  · subst hq; simp [hB]
  · simp [hq]

private theorem ksl_allocMap_erase_insert {A : AllocMap} {p : BitVec 64} {n : Nat}
    (hA : A p = none) :
    (A.insert p n).erase p = A := by
  funext q
  unfold AllocMap.erase AllocMap.insert
  by_cases hq : q = p
  · subst hq; simp [hA]
  · simp [hq]

private theorem ksl_allocMapUnion_none_iff {A B : AllocMap} {p : BitVec 64} :
    allocMapUnion A B p = none ↔ A p = none ∧ B p = none := by
  unfold allocMapUnion
  cases hA : A p <;> simp

private theorem ksl_setErr_mem {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {dyn : SfTcDyn} {c : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆ R) m)
    (hQ : ∀ err' m',
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl err' dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆ R) m' →
      Q () m') :
    lkTcSetErrSpec (cfg.base.tc, c, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkTcSetErrSpec]
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
  by_cases he0 : dyn.err ≠ 0#32
  · rw [ite_eq_left he0]; exact hQ dyn.err m hm
  · rw [ite_eq_right he0]; intro m1 hm1
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ c m1 (by unfold lkTypeCheckerMem; fperm hm1)

private theorem ksl_liveExpr_ptr_props {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 ∧ isTaggedScalar p = false :=
  ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1,
   (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.1⟩

private theorem ksl_liveExpr_app_arg {rt : BitVec 64} {H : LkHeapMap} {e : BitVec 64}
    {eE : LkExpr} {eHdr : LeanObjHdr} {Re : Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE)
    (hmED : (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m) (htag5 : eHdr.tag = 5#8) :
    ∃ (ap : BitVec 64) (a : LkExpr) (Ra : Mem 64 → Prop),
      (cell64 (e + 16#64) ap ⋆ Ra) m ∧ LiveExprIn H ap a := by
  have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
    intro t objs sc ht hc
    obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
    have h1 := hmH'; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h1
    have h2 := hmED; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at h2
    have hwEq : hdr'.toWord = eHdr.toWord :=
      Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    have hEq : hdr' = eHdr := by
      rw [← LeanObjHdr.fromWord_toWord hdr', hwEq, LeanObjHdr.fromWord_toWord eHdr]
    rw [hEq, htag5] at htg'; exact ht htg'.symm
  cases eE with
  | app f a =>
    rcases he with ⟨fp, ap, hc, _, ha⟩
    obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact ⟨ap, a, Ra, hmAp, ha⟩
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | const _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)

private theorem ksl_liveHeapInv_of_alg {rt : BitVec 64} {H : LkHeapMap}
    {A : AllocMap} {R : BitVec 64 → Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hAlg : LkAlgHeapInvLe 0 H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A ⋆ F) m) :
    LkLiveHeapInv rt H m :=
  lkTwoZoneExt_to_liveHeapInv hm hAlg.2.2.2.2.2.1

private theorem ksl_dynHit_to_defEqCastB {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {lps : List LkName} {Δ : VLCtx} {PinPass : Prop}
    {H' : LkHeapMap} {e r : BitVec 64} {eE : LkExpr} {e' Aty : VExpr}
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hcoh : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE)
    (htr : TrExprS env lkenv lps Δ eE e')
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hDyn : V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
      (lps := lps) (Δ := Δ) PinPass H' eE r) :
    ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ r r' ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty := by
  obtain ⟨_, outE, eV, outV, outTy, hDefCast, hrLive, hlcR, hcohR, htrR, htrApp⟩ := hDyn
  have heEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' eV Aty :=
    hmE.metaCast.tr_defeq (p := e) trivial (VLCtxDefEqCastB.refl Δ) htr htrApp
      (hcoh.top _ _ htr htrApp) heT
  have hcastAty := hmE.metaCast.defeq_cast hDefCast (IsDefEqCastB.refl_r heEq)
  exact ⟨outV, ⟨outE, hrLive, hlcR, hcohR, htrR⟩, .trans heEq hcastAty⟩

private theorem ksl_cell64_split_eq {p v : BitVec 64} {m0 : Mem 64}
    (h : ∃ R, (cell64 p v ⋆ R) m0) :
    ∃ mR : Mem 64,
      (∀ m, Eq m0 m ↔ (cell64 p v ⋆ Eq mR) m) := by
  obtain ⟨R, hm⟩ := h
  obtain ⟨mC, mR, hu, hd, hC, _⟩ := sep_iff.mp hm
  refine ⟨mR, fun m => ⟨fun heq => ?_, fun hsep => ?_⟩⟩
  · subst heq; exact sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩
  · obtain ⟨mC', mR', hu', _, hC', hR'⟩ := sep_iff.mp hsep
    subst hR'
    have hEqC : mC' = mC := hC'.symm.trans hC
    subst hEqC
    exact (hu'.symm.trans hu).symm

private theorem ksl_whnfCtx_mem_base {raw envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr uc pi cpi : BitVec 32} {m : Mem 64}
    (h : TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP wcE wcC wcL dcE dcC dcL fuel0 werr uc pi
      cpi cenv cver m) : raw ∈ m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h
  exact sep_mem_of_left (by fperm h : (cell64 raw envP ⋆ _) m) (fun _ => cell64_mem_base)

/-! ## 2. Live-Hook (`hooks ≠ 0#64`) `lk_cpp0_try_reduce_accel_gated` & `lk_tc_accel_dispatch` -/

public section

/-- **Live-Hook (`cfg.base.hooks ≠ 0#64`) Kissat TypeChecker State (`SfV2KissatLiveTcStateAt`):**
pure `@[expose] def` (`0` new structures!) bundling live Mode-V `SfV2KissatSoundExtInv` (at
`inHook = 0#32`) + `lkEnvCovPinsCacheSound` + `LkAlgHeapInvLe 0` + `LkHeapMpzBoundWfOnReach` +
`LkTwoZoneExtInv` + `lkTypeCheckerMem` + `lkNameGenMem` + `SfTcCaches` + `lkEnvLiveMemVerCov`! -/
@[expose] def SfV2KissatLiveTcStateAt {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop}
    (ro : RoState) (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (rest : Bag) (rawOuter : AllocMap) (F_outer : Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F_call : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin R_ext : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (A_ext : AllocMap) (mEnv mExt : Mem 64),
    let R_loc0 : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    let R_tot : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q
    (∀ p, cs.bufLive p = none ∨ A_ext p = none) ∧
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    (∀ p, A_ext p = none ∨ A p = none) ∧
    LkExtFramed cs.bufLive (cs.mem cfg.base.st) ∧
    (∀ q c, A q = some c → q ∈ mEnv ∨ ∀ mF, F_call mF → q ∈ mF) ∧
    LkAlgHeapInvLe 0 H R_tot ∧
    LkHeapMpzBoundWfOnReach H (rcSupp R_tot) ∧
    SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
      mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
      rawOuter F_outer 0#32 H R_ext A_ext mExt ∧
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv mEnv ∧
    lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
       (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     Eq mEnv ⋆ Eq mExt ⋆ F_call) m

/-- **REAL LIVE-HOOK (`cfg.base.hooks ≠ 0#64`) `lk_cpp0_try_reduce_accel_gated` Soundness
(`sfV2Kissat_tryReduceAccelGated_live_sound`):**
discharges `lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ())` with
**REAL LIVE `cfg.base.hooks ≠ 0#64`** (NO `hooks = 0#64` shortcut!), calling REAL compiled
`lk_sf_v2_accel_cb` (`lkSfV2AccelCb_kissat_live_sound` → Tier-1 null miss → LIVE Tier-2
`bv_solve_bytes_buf` + `lk_sf_verify_env_pinned` → Tier-3 null miss), verifying groundness of
`lkV2Nb5OutExpr rc` on hit, and delivering `V2KissatLiveNb5Hit ∧ V2DynHitSoundB8` + `IsDefEqCastB`
(**ZERO `hJitExec`, ZERO global pin assumptions, ZERO zeta-dead hypotheses**)! -/
theorem sfV2Kissat_tryReduceAccelGated_live_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_in Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec raw e fuel0 : BitVec 64}
    {R_loc0 R_ext R : BitVec 64 → Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {lps : List LkName} {Δ : VLCtx}
    {mEnv mExt m : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hHooksNe : cfg.base.hooks ≠ 0#64)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hrt0 : cfg.base.rt ≠ 0#64) (hraw0 : raw ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hHitToDyn : ∀ H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    (hPlug : SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt
      hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
      rawOuter F_outer 0#32 H R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
        fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H
      (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q)))
    (hE : LiveExprIn H e eE)
    (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e)
    (hm : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
        fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
      Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull cfg.R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro cfg.base.rt cfg.base.pool cfg.base.hooks pAccelCb actx tcSt hkCfg
        mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec cfg.R_env pes mvM rest
        rawOuter F_outer 0#32 H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv cfg.base.envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (werr' = 0#32 → res ≠ 0#64 →
        V2KissatLiveNb5Hit lkenv mvM H' eE res ∧
        V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
          (lps := lps) (Δ := Δ) PinPass H' eE res ∧
        ∀ {e' Aty : VExpr},
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ eE →
          TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ res r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
          fuel0 werr' 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
        Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv : LkLiveHeapInv cfg.base.rt H m := ksl_liveHeapInv_of_alg hAlg (by fperm hm)
  obtain ⟨hits, misses, rej, Fh, hmExtH, hRepackH⟩ := ksl_extInv_hooks_lens hPlug
  let Fbody : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
      fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
    Eq mEnv ⋆ F_rest
  have hmExtBody : (Eq mExt ⋆ Fbody) m := by dsimp only [Fbody]; fperm hm
  have hmH : (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
      (Fh ⋆ Fbody)) m := by
    have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtH) hmExtBody
    fperm h1
  have hRej : ∀ m',
      (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses (rej + 1#64) ⋆
        (Fh ⋆ Fbody)) m' → Q (0#64, ()) m' := fun m' hm' => by
    have h1 : ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses (rej + 1#64) ⋆
        Fh) ⋆ Fbody) m' := by fperm hm'
    obtain ⟨mExt', mB', hu', hd', hmE', hmB'⟩ := sep_iff.mp h1
    exact hOut 0#64 0#32 H R_ext A_ext mEnv mExt' m' (LkHeapLeOn.refl _ _)
      (by rw [ite_eq_left rfl]; exact hAlg) (by rw [ite_eq_left rfl]; exact hMpzR)
      (hRepackH 0#32 hits misses (rej + 1#64) mExt' hmE') hmEnv hCache (fun _ _ _ hq => hq)
      hDisjBE hDisjEA (fun _ => rfl) (fun _ h => absurd rfl h)
      (by have h2 : (Eq mExt' ⋆ Fbody) m' := sep_iff.mpr ⟨mExt', mB', hu', hd', rfl, hmB'⟩
          dsimp only [Fbody] at h2; fperm h2)
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_right hHooksNe]
  refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, Fh ⋆ Fbody, hmH, ?_⟩
  have hnotDis : ¬ (pAccelCb = 0#64 ∨ (1#32 : BitVec 32) = 0#32 ∨ (0#32 : BitVec 32) ≠ 0#32) := by
    rintro (h | h | h); exact hCb0 h; cases h; exact h rfl
  have heP := ksl_liveExpr_ptr_props hE
  have hnotBadE : ¬ (e = 0#64 ∨ isTaggedScalar e = true) := by
    rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h
  rw [ite_eq_right hnotDis, ite_eq_right hnotBadE]
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv hE
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; exact hRej
  rw [ite_eq_right htag5]
  refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
  by_cases hgrE : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgrE]; exact hRej
  rw [ite_eq_right hgrE]
  obtain ⟨ap, a, Ra, hmAp, ha⟩ :=
    ksl_liveExpr_app_arg hinv hE (by fperm hmED) (Decidable.of_not_not htag5)
  refine ⟨ap, Ra, hmAp, ?_⟩
  have haP := ksl_liveExpr_ptr_props ha
  have hnotBadA : ¬ (ap = 0#64 ∨ isTaggedScalar ap = true) := by
    rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h
  rw [ite_eq_right hnotBadA]
  obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
  refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
  by_cases hgrA : lkDataIsGround a.data = false
  · rw [ite_eq_left hgrA]; exact hRej
  rw [ite_eq_right hgrA]; intro m1 hm1
  have hm1Split : ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 1#32 1#32 hits misses rej ⋆ Fh) ⋆
      Fbody) m1 := by fperm hm1
  obtain ⟨mExt1, mB1, hu1, hd1, hmE1, hmB1⟩ := sep_iff.mp hm1Split
  have hPlug1 := hRepackH 1#32 hits misses rej mExt1 hmE1
  have hm1Live : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
      fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
    Eq mEnv ⋆ Eq mExt1 ⋆ F_rest) m1 := by
    have h1 : (Eq mExt1 ⋆ Fbody) m1 := sep_iff.mpr ⟨mExt1, mB1, hu1, hd1, rfl, hmB1⟩
    dsimp only [Fbody] at h1; fperm h1
  refine hCbBind _ _ _ _ (lkSfV2AccelCb_kissat_live_sound api ro Ψ_in Γbase hxb hΨinM hΓ₀ hΨNb
    hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hInc hDec hNat hNil hApp hMc hMkLit hB hrt0 hraw0 heP.1 hRecAr hPlug1 hmEnv hCache
    hDisjBE hDisjBA hDisjEA hFrRest hAlg hMpzR hE hRE hm1Live
    fun rawR werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hAlg2 hMpz2 hPlug2 hmEnv2 hCache2 hDom02
      hDBE2 hDEA2 hWerr2 hHit2 hm2 => ?_)
  dsimp only
  obtain ⟨hi2, mi2, rj2, Fh2, hmExt2H, hRepack2⟩ := ksl_extInv_hooks_lens hPlug2
  let Fbody2 : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext2 A)) ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
      fuel0 werr2 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
    Eq mEnv2 ⋆ F_rest
  have hm2H : (lkAccelHooksMem cfg.base.hooks pAccelCb actx 1#32 1#32 hi2 mi2 rj2 ⋆
      (Fh2 ⋆ Fbody2)) m2 := by
    have h1 := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmExt2H)
      (by dsimp only [Fbody2]; fperm hm2 : (Eq mExt2 ⋆ Fbody2) m2)
    fperm h1
  refine ⟨pAccelCb, actx, 1#32, 1#32, hi2, mi2, rj2, Fh2 ⋆ Fbody2, hm2H, ?_⟩
  by_cases hr0 : rawR = 0#64
  · subst hr0
    rw [ite_eq_left rfl, ite_eq_right hraw0]
    refine ⟨werr2, _, by
      unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2; fperm hm2, ?_⟩
    by_cases hw0 : werr2 = 0#32
    · subst hw0
      rw [ite_eq_left rfl]; intro m3 hm3
      obtain ⟨mExt3, mB3, hu3, hd3, hmE3, hmB3⟩ := sep_iff.mp
        (by fperm hm3 : ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hi2 (mi2 + 1#64)
          rj2 ⋆ Fh2) ⋆ Fbody2) m3)
      exact hOut 0#64 0#32 H2 R_ext2 A_ext2 mEnv2 mExt3 m3 hle02 hAlg2 hMpz2
        (hRepack2 0#32 hi2 (mi2 + 1#64) rj2 mExt3 hmE3) hmEnv2 hCache2 hDom02 hDBE2 hDEA2
        (fun _ => rfl) (fun _ h => absurd rfl h)
        (by have h3 : (Eq mExt3 ⋆ Fbody2) m3 := sep_iff.mpr ⟨mExt3, mB3, hu3, hd3, rfl, hmB3⟩
            dsimp only [Fbody2] at h3; fperm h3)
    · rw [ite_eq_right hw0]; intro m3 hm3
      obtain ⟨mExt3, mB3, hu3, hd3, hmE3, hmB3⟩ := sep_iff.mp
        (by fperm hm3 : ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hi2 mi2
          rj2 ⋆ Fh2) ⋆ Fbody2) m3)
      exact hOut 0#64 werr2 H2 R_ext2 A_ext2 mEnv2 mExt3 m3 hle02 hAlg2 hMpz2
        (hRepack2 0#32 hi2 mi2 rj2 mExt3 hmE3) hmEnv2 hCache2 hDom02 hDBE2 hDEA2
        (fun _ => rfl) (fun h => absurd h hw0)
        (by have h3 : (Eq mExt3 ⋆ Fbody2) m3 := sep_iff.mpr ⟨mExt3, mB3, hu3, hd3, rfl, hmB3⟩
            dsimp only [Fbody2] at h3; fperm h3)
  · rw [ite_eq_right hr0]
    have hw2Eq : werr2 = 0#32 := Decidable.of_not_not fun h => hr0 (hWerr2 h)
    subst hw2Eq
    have hLiveHit := hHit2 hr0
    have ⟨_, _, _, _, _, _, _, hwp, _, _, _, _, _, _, hrLive, _, hGrOut, _, _, _, _⟩ := hLiveHit
    have hrP := ksl_liveExpr_ptr_props hrLive
    rw [hrP.2, ite_eq_right (by decide)]
    have hinv2 : LkLiveHeapInv cfg.base.rt H2 m2 := ksl_liveHeapInv_of_alg hAlg2 (by fperm hm2)
    obtain ⟨rHdr, RrD, hmRD⟩ := lkLiveHeapInv_extract_expr_data hinv2 hrLive
    refine ⟨rHdr, (lkV2Nb5OutExpr
      (evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" _ _ _ hwp)).data, ⟨RrD, hmRD⟩, ?_⟩
    rw [hGrOut, ite_eq_right (by decide)]
    intro m3 hm3
    obtain ⟨mExt3, mB3, hu3, hd3, hmE3, hmB3⟩ := sep_iff.mp
      (by fperm hm3 : ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 (hi2 + 1#64) mi2
        rj2 ⋆ Fh2) ⋆ Fbody2) m3)
    have hDyn := hHitToDyn H2 rawR hLiveHit
    exact hOut rawR 0#32 H2 R_ext2 A_ext2 mEnv2 mExt3 m3 hle02 hAlg2 hMpz2
      (hRepack2 0#32 (hi2 + 1#64) mi2 rj2 mExt3 hmE3) hmEnv2 hCache2 hDom02 hDBE2 hDEA2
      (fun h => absurd rfl h)
      (fun _ _ => ⟨hLiveHit, hDyn, fun hcoh htr heT =>
        ksl_dynHit_to_defEqCastB (e := e) hmE hcoh htr heT hDyn⟩)
      (by have h3 : (Eq mExt3 ⋆ Fbody2) m3 := sep_iff.mpr ⟨mExt3, mB3, hu3, hd3, rfl, hmB3⟩
          dsimp only [Fbody2] at h3; fperm h3)

/-- **REAL LIVE-HOOK (`cfg.base.hooks ≠ 0#64`) Compiled `lk_tc_accel_dispatch` Soundness
(`sfV2Kissat_tcAccelDispatch_live_sound`):**
executes REAL compiled `lk_tc_accel_dispatch` in BOTH `sfFullCompiledTcEnv Ψ` AND `725`-fn
`sfMasterTcCbClosedEnv ro Ψ` with **REAL LIVE `cfg.base.hooks ≠ 0#64`**, allocating `raw` (96 B),
invoking `sfV2Kissat_tryReduceAccelGated_live_sound`, freeing `raw`, and delivering
`V2KissatLiveNb5Hit ∧ V2DynHitSoundB8` + `IsDefEqCastB` on every hit! -/
theorem sfV2Kissat_tcAccelDispatch_live_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_in Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec e : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
    {m : Mem 64} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hHooksNe : cfg.base.hooks ≠ 0#64)
    (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hrt0 : cfg.base.rt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hHitToDyn : ∀ eE H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
      V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
        (lps := lps) (Δ := Δ) PinPass H' eE res)
    (hState : SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R A F_call m)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e')
    (hRE : HeapReach H (rcSupp (rcFull cfg.R_env R)) e)
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m',
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
        H' (if ar = 0#64 then R else rcAdd1 R ar) A F_call m' →
      (ar ≠ 0#64 →
        (∃ eE, LiveExprIn H e eE ∧
          V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE ar) ∧
        ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (ar, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hSpec : lkTcAccelDispatchSpec Ψ (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
    obtain ⟨eE, hE, _, hcohE, htrE⟩ := hd
    rcases hState with ⟨dyn, cs, R_pin, R_ext, ngPfx, ngIdx, A_ext, mEnv, mExt,
      hDisjBE, hDisjBA, hDisjEA, hFrCs, hFrA, hAlg, hMpzR, hPlug, hmEnv, hCache, hm⟩
    let R_loc0 : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
    have hinv : LkLiveHeapInv cfg.base.rt H m := ksl_liveHeapInv_of_alg hAlg (by fperm hm)
    obtain ⟨hits, misses, rej, Fh, hmExtH, hRepackH⟩ := ksl_extInv_hooks_lens hPlug
    let FtcRest : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      Eq mEnv ⋆ F_call
    have hmExtFull : (Eq mExt ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆ FtcRest)) m := by
      dsimp only [FtcRest]; fperm hm
    have hmHook : (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
        (Fh ⋆ LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆ FtcRest)) m := by
      have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtH) hmExtFull
      fperm h1
    have mkRej : ∀ m',
        (lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses (rej + 1#64) ⋆
          (Fh ⋆ LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆ FtcRest)) m' →
        Q (0#64, ()) m' := fun m' hm' => by
      obtain ⟨mExt', mR', hu', hd', hmE', hmR'⟩ := sep_iff.mp
        (by fperm hm' : ((lkAccelHooksMem cfg.base.hooks pAccelCb actx 0#32 1#32 hits misses
          (rej + 1#64) ⋆ Fh) ⋆ _) m')
      exact hQ 0#64 H m' (LkHeapLeOn.refl _ _)
        (by rw [ite_eq_left rfl]
            exact ⟨dyn, cs, R_pin, R_ext, ngPfx, ngIdx, A_ext, mEnv, mExt',
              hDisjBE, hDisjBA, hDisjEA, hFrCs, hFrA, hAlg, hMpzR,
              hRepackH 0#32 hits misses (rej + 1#64) mExt' hmE', hmEnv, hCache,
              by have h1 := sep_iff.mpr ⟨mExt', mR', hu', hd', rfl, hmR'⟩
                 dsimp only [FtcRest] at h1; fperm h1⟩)
        (fun h => absurd rfl h)
    dsimp only [lkTcAccelDispatchSpec]
    refine ⟨cfg.base.hooks, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
    rw [ite_eq_right hHooksNe]
    refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmHook, ?_⟩
    have hnotDis : ¬ (pAccelCb = 0#64 ∨ (1#32 : BitVec 32) = 0#32 ∨ (0#32 : BitVec 32) ≠ 0#32) := by
      rintro (h | h | h); exact hCb0 h; cases h; exact h rfl
    have heP := ksl_liveExpr_ptr_props hE
    rw [ite_eq_right hnotDis,
      ite_eq_right (fun h => h.elim heP.1 fun hs => by rw [heP.2] at hs; cases hs)]
    obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv hE
    refine ⟨eHdr, _, by fperm hmED, ?_⟩
    by_cases htag5 : eHdr.tag ≠ 5#8
    · rw [ite_eq_left htag5]; exact mkRej
    rw [ite_eq_right htag5]
    refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
    by_cases hgrE : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgrE]; exact mkRej
    rw [ite_eq_right hgrE]
    refine ⟨cfg.base.st, cfg.base.rt, _, by unfold lkTypeCheckerMem at hm; fperm hm, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by dsimp only [FtcRest]; fperm hm :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
         (allocMapUnion cs.bufLive (allocMapUnion A_ext A)) ⋆ (Eq mExt ⋆ FtcRest)) m)
      fun raw m1 hres => ?_
    dsimp only
    rcases hres with ⟨rfl, hm1⟩ |
      ⟨capRaw, hrawNe, _, h96le, _, _, _, _, hrawNone, _, hm1⟩
    · rw [ite_eq_left rfl]
      refine ksl_setErr_mem (by dsimp only [FtcRest] at hm1; fperm hm1) fun err' m2 hm2 => ?_
      exact hQ 0#64 H m2 (LkHeapLeOn.refl _ _)
        (by rw [ite_eq_left rfl]
            exact ⟨{ dyn with err := err' }, cs, R_pin, R_ext, ngPfx, ngIdx, A_ext, mEnv, mExt,
              hDisjBE, hDisjBA, hDisjEA, hFrCs, hFrA, hAlg, hMpzR, hPlug, hmEnv, hCache,
              by fperm hm2⟩)
        (fun h => absurd rfl h)
    · rw [ite_eq_right hrawNe]
      have h96 : (96#64 : BitVec 64).toNat = 96 := rfl; rw [h96] at h96le
      have hspRaw := region_split_r (p := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
        (by omega) (by omega)
        (by fperm hm1 :
          (region raw capRaw ⋆
           (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              ((allocMapUnion cs.bufLive (allocMapUnion A_ext A)).insert raw capRaw) ⋆
            Eq mExt ⋆ FtcRest)) m1)
      have hrawParts := ksl_allocMapUnion_none_iff.mp hrawNone
      have hrawParts2 := ksl_allocMapUnion_none_iff.mp hrawParts.2
      have hInsEq : (allocMapUnion cs.bufLive (allocMapUnion A_ext A)).insert raw capRaw =
          allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A) :=
        ksl_allocMapUnion_insert_left
      rw [hInsEq] at hspRaw
      have henvNe : cfg.base.envP ≠ 0#64 := hmEnv.1.1
      have hUpVer := hmEnv.2.1
      obtain ⟨mEnvR, hmEnvIff⟩ := ksl_cell64_split_eq hUpVer
      have hspRawV : (cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR ⋆
          region raw 96 ⋆ region (raw + 96#64) (capRaw - 96) ⋆
          LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
          lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
            cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
            dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
          cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
          lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
          cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
          Eq mExt ⋆ F_call) m1 := by
        have h1 := sep_mono (P := Eq mEnv)
          (P' := cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR)
          (fun _ hx => (hmEnvIff _).mp hx)
          (by dsimp only [FtcRest] at hspRaw; fperm hspRaw : (Eq mEnv ⋆ _) m1)
        fperm h1
      let FdispRest : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
          dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        region (raw + 96#64) (capRaw - 96) ⋆ F_call
      let R1 : Mem 64 → Prop :=
        lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
        cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
        cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
        cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
        cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
        lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
        cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        Eq mEnvR ⋆ region (raw + 96#64) (capRaw - 96) ⋆
        LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
        Eq mExt ⋆ F_call
      refine ⟨cfg.base.envP, dyn.fl, R1, ?_⟩; rw [ite_eq_right henvNe]
      refine ⟨cfg.base.envVer, by
        dsimp only [R1]; unfold lkTypeCheckerMem at hspRawV; fperm hspRawV, fun m2 hm2 => ?_⟩
      have hm2Env : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
          dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
        Eq mEnv ⋆ Eq mExt ⋆ FdispRest) m2 := by
        have h1 : ((cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆ Eq mEnvR) ⋆
            (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
              (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext A)) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
               dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
             Eq mExt ⋆ FdispRest)) m2 := by
          dsimp only [R1] at hm2; dsimp only [FdispRest]; unfold lkTypeCheckerMem; fperm hm2
        have h2 := sep_mono (P' := Eq mEnv) (fun _ hx => (hmEnvIff _).mpr hx) h1
        fperm h2
      have hDisjBE' : ∀ p, (cs.bufLive.insert raw capRaw) p = none ∨ A_ext p = none := by
        intro p; by_cases hp : p = raw
        · subst hp; exact Or.inr hrawParts2.1
        · rw [AllocMap.insert_ne _ hp]; exact hDisjBE p
      have hDisjBA' : ∀ p, (cs.bufLive.insert raw capRaw) p = none ∨ A p = none := by
        intro p; by_cases hp : p = raw
        · subst hp; exact Or.inr hrawParts2.2
        · rw [AllocMap.insert_ne _ hp]; exact hDisjBA p
      have hFrRest' : LkExtFramed (allocMapUnion (cs.bufLive.insert raw capRaw) A)
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
            dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ Eq mEnv ⋆ FdispRest) := by
        intro q c hqc mF hmF
        unfold allocMapUnion at hqc
        cases h1 : (cs.bufLive.insert raw capRaw) q with
        | some v1 =>
          by_cases hqr : q = raw
          · subst hqr
            exact sep_mem_of_left
              (by fperm hmF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem q cfg.base.envP 0#64 0#64
                0#64 0#64 0#64 0#64 dyn.fl 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆ _)
                mF)
              (fun _ => ksl_whnfCtx_mem_base)
          · rw [AllocMap.insert_ne _ hqr] at h1
            exact sep_mem_of_left
              (by dsimp only [FdispRest] at hmF; fperm hmF : (cs.mem cfg.base.st ⋆ _) mF)
              (hFrCs q v1 h1)
        | none =>
          rw [h1] at hqc
          rcases hFrA q c hqc with hInE | hInF
          · exact sep_mem_of_left (by fperm hmF : (Eq mEnv ⋆ _) mF) (fun _ hx => hx ▸ hInE)
          · exact sep_mem_of_left
              (by dsimp only [FdispRest] at hmF; fperm hmF : (F_call ⋆ _) mF) hInF
      have hRE' : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e :=
        heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_loc0]; omega) e hRE
      refine sfV2Kissat_tryReduceAccelGated_live_sound api ro Ψ_in Ψ Γbase hxb hΨinM hΓ₀ hΨNb
        hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
        hInc hDec hNat hNil hApp hMc hMkLit cfg hmE hB hHooksNe hCb0 hCbBind hrt0 hrawNe hRecAr
        (hHitToDyn eE) hPlug hmEnv hCache hDisjBE' hDisjBA' hDisjEA hFrRest' hAlg hMpzR hE hRE'
        hm2Env
        fun ar werr' H' R_ext' A_ext' mEnv' mExt' m3 hle03 hAlg3 hMpz3 hPlug3 hmEnv3 hCache3
          hDom03 hDBE3 hDEA3 hWerr3 hHit3 hm3 => ?_
      have hAextRaw : A_ext' raw = none := by
        rcases hDBE3 raw with h | h
        · rw [AllocMap.insert_self] at h; cases h
        · exact h
      let R3 : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
          (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆
        cell64 cfg.base.tc cfg.base.st ⋆
        lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
        cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
        cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
        cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
        cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
        lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
        cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
        cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        region (raw + 96#64) (capRaw - 96) ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_call
      refine ⟨dyn.fl, dyn.fl, werr', cfg.base.envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
        cfg.base.envP, cfg.base.envVer, 0#32, 1#32, 1#32, R3,
        by dsimp only [FdispRest, R3] at hm3 ⊢; unfold lkTypeCheckerMem at hm3; fperm hm3,
        fun m4 hm4 => ?_⟩
      let FrM4 : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
          dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        Eq mEnv' ⋆ Eq mExt' ⋆ F_call
      have hm4Mrg : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
          (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆
        region raw capRaw ⋆ FrM4) m4 := by
        have hsp4 : ((region raw 96 ⋆ region (raw + 96#64) (capRaw - 96)) ⋆
            (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
              (allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext' A)) ⋆ FrM4)) m4 :=
          by dsimp only [FrM4, R3] at hm4 ⊢; unfold lkTypeCheckerMem; fperm hm4
        rw [region_merge_eq (a := raw) (n1 := 96) (n2 := capRaw - 96) (n := capRaw)
          (by omega) (by omega)] at hsp4
        fperm hsp4
      have hEraseEq : (allocMapUnion (cs.bufLive.insert raw capRaw)
            (allocMapUnion A_ext' A)).erase raw =
          allocMapUnion cs.bufLive (allocMapUnion A_ext' A) := by
        rw [ksl_allocMapUnion_erase_left (ksl_allocMapUnion_none_iff.mpr ⟨hAextRaw, hrawParts2.2⟩),
          ksl_allocMap_erase_insert hrawParts.1]
      have hDisjBE3 : ∀ p, cs.bufLive p = none ∨ A_ext' p = none := by
        intro p; by_cases hp : p = raw
        · subst hp; exact Or.inl hrawParts.1
        · simpa [AllocMap.insert_ne _ hp] using hDBE3 p
      have hFrA' : ∀ q c, A q = some c → q ∈ mEnv' ∨ ∀ mF, F_call mF → q ∈ mF := by
        intro q c hqc
        rcases hFrA q c hqc with hInE | hInF
        · left
          have hInU : allocMapUnion (cs.bufLive.insert raw capRaw) A q = some c := by
            unfold allocMapUnion
            rcases hDisjBA' q with hNone | hNone
            · rw [hNone]; exact hqc
            · rw [hNone] at hqc; cases hqc
          exact hDom03 q c hInU hInE
        · exact Or.inr hInF
      have hFrM4 : LkExtFramed (allocMapUnion cs.bufLive (allocMapUnion A_ext' A)) FrM4 := by
        intro q c hqc mF hmF
        unfold allocMapUnion at hqc
        cases h1 : cs.bufLive q with
        | some v1 =>
          exact sep_mem_of_left
            (by dsimp only [FrM4] at hmF; fperm hmF : (cs.mem cfg.base.st ⋆ _) mF)
            (hFrCs q v1 h1)
        | none =>
          rw [h1] at hqc
          cases h2 : A_ext' q with
          | some v2 =>
            exact sep_mem_of_left
              (by dsimp only [FrM4] at hmF; fperm hmF : (Eq mExt' ⋆ _) mF)
              (ksl_extInv_framed hPlug3 q v2 h2)
          | none =>
            rw [h2] at hqc
            rcases hFrA' q c hqc with hInE | hInF
            · exact sep_mem_of_left
                (by dsimp only [FrM4] at hmF; fperm hmF : (Eq mEnv' ⋆ _) mF)
                (fun _ hx => hx ▸ hInE)
            · exact sep_mem_of_left
                (by dsimp only [FrM4] at hmF; fperm hmF : (F_call ⋆ _) mF) hInF
      have hRawSome : allocMapUnion (cs.bufLive.insert raw capRaw) (allocMapUnion A_ext' A) raw =
          some capRaw := by
        unfold allocMapUnion; rw [AllocMap.insert_self]
      refine lkTwoZoneExt_free_buf hrawNe (by omega) hRawSome (by rw [hEraseEq]; exact hFrM4)
        hm4Mrg fun m5 hm5 => ?_
      rw [hEraseEq] at hm5
      have hleRc : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') :=
        hle03.anti (heapReach_mono_root (fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_loc0]; omega))
      dsimp only
      by_cases hw0 : werr' ≠ 0#32
      · have har0 : ar = 0#64 := hWerr3 hw0
        subst har0
        rw [ite_eq_left hw0, ite_eq_right (by decide)]
        refine ksl_setErr_mem (by dsimp only [FrM4] at hm5; fperm hm5) fun err' m6 hm6 => ?_
        exact hQ 0#64 H' m6 hleRc
          (by rw [ite_eq_left rfl]
              exact ⟨{ dyn with err := err' }, cs, R_pin, R_ext', ngPfx, ngIdx, A_ext', mEnv',
                mExt', hDisjBE3, hDisjBA, hDEA3, hFrCs, hFrA', hAlg3, hMpz3, hPlug3, hmEnv3,
                hCache3, by fperm hm6⟩)
          (fun h => absurd rfl h)
      · rw [ite_eq_right hw0]
        have hwEq : werr' = 0#32 := Decidable.of_not_not hw0
        exact hQ ar H' m5 hleRc
          ⟨dyn, cs, R_pin, R_ext', ngPfx, ngIdx, A_ext', mEnv', mExt',
            hDisjBE3, hDisjBA, hDEA3, hFrCs, hFrA', hAlg3, hMpz3, hPlug3, hmEnv3, hCache3,
            by dsimp only [FrM4] at hm5; fperm hm5⟩
          (fun harNe =>
            let ⟨hL, hD, hCast⟩ := hHit3 hwEq harNe
            ⟨⟨eE, hE, hL, hD⟩, hCast hcohE htrE heT⟩)
  exact ⟨sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _ hSpec,
    sfFullCompiledTcEnv_sub_master ro Ψ hΨM sfMasterBotRemEnv _ _ _ _ _ _ _
      (sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel _ _ _ _ hSpec)⟩

/-! ## 3. Live-Hook (`hooks ≠ 0#64`) Top-Level Master & Non-Inductive `lk_env_add_decl` Soundness -/

/-- **REAL LIVE-HOOK (`cfg.base.hooks ≠ 0#64`), Zero-`hCb`, Zero-`hJitExec`, Zero-Global-Pin Master
Soundness + Simultaneous M4 UNSAT & SAT Arbitrary-Circuit Soundness
(`sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128`):**
wires REAL LIVE `cfg.base.hooks ≠ 0#64` (`sfV2Kissat_tryReduceAccelGated_live_sound` +
`sfV2Kissat_tcAccelDispatch_live_sound`) TOGETHER with ALL `7` TC entries (`sfTcAll7CicIn`),
ALL `4/4` compiled `lk_sf_v2_ad_*` adapters, unconditional `bvSolveVerifiedBin` `ModuleOk`, AND
dynamic `PinPass → m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound` (19-rule conservativity,
5-part `EnvModel boundedHierarchy8`, `False`-consistency, AND simultaneous UNSAT `rcu = 20 →
eu.Unsat ∧ rcu ≠ rcs` + SAT `rcs ≠ 20` across ALL fitting circuits)! -/
theorem sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (Ψexec Ψ_in : CodeSpecEnv) (ro : RoState) (Γbase : Env) {Γ₀ : Env}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hHooksNe : cfg.base.hooks ≠ 0#64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hxb : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pAccelCb : BitVec 64} (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : cfg.base.rt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwfCast : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hPinToNb45 : PinPass →
      VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] bud env ∧
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    let R : VDefEq → Prop := fun df =>
      m4ArbNb4WhnfRules nsQ C [bvSolveVerifiedBin] bud env lkenv df ∨
      m4ArbNb5WhnfRules evalWpName wpHeadName C [bvSolveVerifiedBin] bud env lkenv df
    -- 1. REAL LIVE-HOOK (`cfg.base.hooks ≠ 0#64`) `lk_tc_accel_dispatch` in BOTH
    --    `sfFullCompiledTcEnv Ψ` AND `725`-fn `sfMasterTcCbClosedEnv ro Ψ`:
    (∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec e : BitVec 64}
      {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
      {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
      {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
      {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
      {m : Mem 64} {Q : Post [i64]},
      (∀ eE H' res, V2KissatLiveNb5Hit lkenv mvM H' eE res →
        V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
          (lps := lps) (Δ := Δ) PinPass H' eE res) →
      SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R_c A F_call m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m',
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
          H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call m' →
        (ar ≠ 0#64 →
          (∃ eE, LiveExprIn H e eE ∧
            V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
            V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
              (lps := lps) (Δ := Δ) PinPass H' eE ar) ∧
          ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    -- 2. Unconditional `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`:
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    -- 3. All `7` compiled TC entries (`sfTcAll7CicIn`, `M = 0, fl = 128`):
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    -- 4. All `4/4` compiled V2 TC adapters (`lk_sf_v2_ad_*`):
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
    -- 5. Dynamic `PinPass → m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound`:
    (PinPass →
      ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc R ∧
      (∀ U v0 Γ e1 e2 A,
        IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc U v0 Γ
          e1 e2 A →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v0 Γ e1 e2 A) ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
        HasAllStdHooks boundedHierarchy8 (env.addDefEqs R) M ∧
        DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M ∧
        OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud R) (env.addDefEqs R) M oc) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R) (env.addDefEqs R) oc
        0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (∀ (b0u b1u b0s b1s : ByteArray) (wu ws : Nat) (eu es : BVLogicalExpr),
        b0u.size + b1u.size + wu ≤ qbe3MaxBytes →
        b0s.size + b1s.size + ws ≤ qbe3MaxBytes →
        BVProg.parse b0u.data.toList = some eu →
        BVProg.parse b0s.data.toList = some es →
        ¬ es.Unsat →
        ∃ (hwpu : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0u b1u
            (zeroByteArray wu))
          (hwps : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0s b1s
            (zeroByteArray ws)),
          let rcu := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0u b1u
            wu hwpu
          let rcs := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0s b1s
            ws hwps
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0u b1u wu rcu ∧
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0s b1s ws rcs ∧
          (rcu = 20 → eu.Unsat ∧ rcu ≠ rcs) ∧
          rcs ≠ 20)) := by
  have ⟨h7, h4⟩ := sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro
    hL1Le hΨM hΨLe hB hmE hs hdI hdE hAd
  refine ⟨fun hHitToDyn hState hd hRE heT hQ =>
      sfV2Kissat_tcAccelDispatch_live_sound api ro Ψ_in Ψ Γbase hxb hΨinM hΨM hΓ₀ hΨNb
        hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
        hInc hDec hNat hNil hApp hMc hMkLit cfg hmE hB_cb hHooksNe hCb0 hCbBind hrt0 hRecAr
        hHitToDyn hState hd hRE heT hQ,
    fun _ hmem =>
      nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
        bvSolve_universal_alignedSlabIndep hmem,
    h7, h4, fun hPin => ?_⟩
  obtain ⟨hF4, hPF5⟩ := hPinToNb45 hPin
  exact m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound hwfCast hFalse hF4 hPF5

/-- **REAL LIVE-HOOK (`cfg.base.hooks = blk + 400#64 ≠ 0#64`), Zero-`hCb`, Zero-`hJitExec`
Non-Inductive `lk_env_add_decl` Soundness (`sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound`):**
proves BOTH:
1. Full non-inductive `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` soundness
   over the live Mode-V `SfDeclStepExtFrame ... (blk + 400#64)` (**ZERO `hCb`, ZERO `hHooks0`**!),
2. Live-hook (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) dynamic 12-pin `mv_kissat_cic`
   `lk_tc_accel_dispatch` soundness (in `sfFullCompiledTcEnv Ψ_tc` & `sfMasterTcCbClosedEnv ro
   Ψ_tc`) executing REAL compiled `lk_sf_v2_accel_cb` → `lk_sf_verify_env_pinned` →
   `lkEnvBlobPinsMatch_kwPinBlob_to_passesPins` → `v2MvKissatCicHitB8_to_dynHitSound` →
   `bv_solve_bytes_buf` = `20`! -/
theorem sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψexec Ψ_in : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ0 Γ₀ : Env}
    (hxb : EnvXFree Γ0) (hΨm : Env.AddDeclProofs.CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ_tc : CodeSpecEnv} (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨtcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hxbB : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGdB : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pAccelCb : BitVec 64} (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    (hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    {rt blk envPtr stRaw : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H2 : LkHeapMap} {envD : LkDecodeEnvData}
    {declPtr ctxRaw opsRaw pChk pES pIP pDE tc : BitVec 64} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame : Mem 64 → Prop}
    {okVal : List Nat → Prop} {m3 : Mem 64} {Q3 : Post [i32]}
    (hHooksNe : blk + 400#64 ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 envD decl)
    (hRef : LkEnvDataReflectsLkEnv H2 envD lkenv)
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl) (hRootDecl : Roots declPtr)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (addrs : LkTcCallbackAddrs)
    (hAdRo : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    (hZone3 : sfOpsDenEnvFramedZone rt addrs opsRaw H2 Roots
      (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
        ctxRaw opsRaw RoFrame)
      [(40#64, ctxRaw), (216#64, stRaw)] m3 envPtr lkenv)
    (hOk0Ax : ∀ av, decl = .axDecl av →
      okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    {invH : (Nat → Nat) → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hDet : ∀ {v1 v2 H1 H2' Fr1 Fr2 lps k1 k2 m p e1 e2},
      invH v1 H1 Fr1 .empty lps k1 m → invH v2 H2' Fr2 .empty lps k2 m →
      LiveExprIn H1 p e1 → LiveExprIn H2' p e2 → e1 = e2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.rt ≠ 0#64 ∧
        cfg.base.hooks = blk + 400#64 ∧
        TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc) ∧
        TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
          cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (invH v) (sfTcCompiledExtEnv Ψ_tc))
    (hBridge :
      let den := sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw (blk + 400#64)
          ctxRaw opsRaw RoFrame)
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl)
      (∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpsPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' rE r', BorrowStepH S H H' → LiveExprIn H' raw rE →
                  TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {eE : LkExpr} {sortE' : VExpr}
        {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
        {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S sortEPtr ∧ (tyPtr = 0#64 ∨ S tyPtr) ∧
        LiveExprIn H sortEPtr sE ∧ lkExprLC sE ∧ TrExprS env lkenv lps .empty sE sortE' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i64]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              Q (raw, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (raw, ()) m1) ∧
                (∀ H' uE u', BorrowStepH S H H' → LiveExprIn H' raw (.sort uE) →
                  lkLevelToVLevel lps uE = some u' → den.denVExpr m1 raw (.sort u')) ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {tyE : LkExpr} {tyPtr errPtr : BitVec 64} {m : Mem 64}
        {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tyPtr ∧ LiveExprIn H tyPtr tyE ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
            (fun _ _ _ _ => False)) ∧
     (∀ {lps : List LkName} {t' s' : VExpr} {tPtr sPtr errPtr : BitVec 64}
        {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ H S Fr k tE sE,
        (∀ us, us.length = lps.length → okVal us →
          k ≤ 128 ∧ invH (fun i => us.getD i 0) H Fr .empty lps k m) ∧
        LiveFootprint H S ∧ S tPtr ∧ S sPtr ∧
        LiveExprIn H tPtr tE ∧ LiveExprIn H sPtr sE ∧ lkExprLC tE ∧ lkExprLC sE ∧
        TrExprS env lkenv lps .empty tE t' ∧ TrExprS env lkenv lps .empty sE s' ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE) ∧
        ∀ (P : (Nat → Nat) → Post [i32]),
          (∀ us, us.length = lps.length → okVal us →
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1)
              "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m
              (P (fun i => us.getD i 0)) (fun _ _ _ _ => False)) →
          Ψ_ad addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
            (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
            (fun (r, ()) m1 =>
              Q (r, ()) m1 ∧
              ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
                (∀ us, us.length = lps.length → okVal us →
                  P (fun i => us.getD i 0) (1#32, ()) m1) ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv os ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
            (fun _ _ _ _ => False)))
    (hPre0 : sfEnvAddDecl0Spec Ψ_ad (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun _ _ => True) (fun _ _ _ _ => False))
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    -- 1. Full non-inductive `lk_env_add_decl` soundness over live Mode-V `blk + 400#64`:
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) ∧
    -- 2. Live-hook (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) dynamic 12-pin `mv_kissat_cic`
    --    `lk_tc_accel_dispatch` soundness for every `v`:
    (∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.hooks = blk + 400#64 ∧
        ∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec
            e : BitVec 64} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
          {rest : Bag} {rawOuter : AllocMap} {F_outer F_call : Mem 64 → Prop}
          {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
          {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
          {m : Mem 64} {Q : Post [i64]},
          mvM.pins =
            ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
          (∀ eE H' res, lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2KissatLiveNb5Hit lkenv mvM H' eE res →
            V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE res) →
          SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer H R_c A F_call m →
          denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
          HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
          (∀ ar H' m',
            LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
              (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
            SfV2KissatLiveTcStateAt ro cfg pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
              pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter F_outer
              H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call m' →
            (ar ≠ 0#64 →
              (∃ eE, LiveExprIn H e eE ∧
                V2KissatLiveNb5Hit lkenv mvM H' eE ar ∧
                V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
                  (lps := lps) (Δ := Δ) (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
                  H' eE ar) ∧
              ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
                IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
            Q (ar, ()) m') →
          sfFullCompiledTcEnv Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False) ∧
          sfMasterTcCbClosedEnv ro Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False)) := by
  intro ExtFrame
  let Γrec : Env := fun g a b xs m Q _ =>
    lkTcFullRecBelow (sfTcCompiledExtEnv Ψ_tc) (kBudget 0 128 6 0 + 1) g a b xs m Q
      (fun _ _ _ _ => False)
  have hTcOps : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsRaw H2 Roots ExtFrame
        [(40#64, ctxRaw), (216#64, stRaw)] env lkenv (lkDeclLevelParams decl))
      addrs Ψ_ad lkenv envPtr := by
    refine v2Sound_tcSoundOpsBCast_of_v2PinFullLink_M0_fl128 (Γrec := Γrec) (tc := tc)
      (invH := invH) hΨm (wfStd3CastB_model_exists_cast boundedHierarchy8 hInv3.2.1.wf_cast).2.1
      hmE hNonEmpty hDet (fun v => ?_) hBridge.1 hBridge.2.1 hBridge.2.2.1 hBridge.2.2.2
    obtain ⟨cfg, hTcEq, _, _, hs, hdI, hdE⟩ := hCfgOf v
    have h74 := sfV2BudgetStep_all7_and_all4_ad_cic_sound_M0_fl128 deps api hL2Sub Ψexec ro hL1Le
      hΨtcM hΨtcLe hB hmE hs hdI hdE hAdRo
    rw [← hTcEq]; exact h74.1
  refine ⟨sfV2Leaf_addDecl_nonInd_sound ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM hΨA hM0 hA0
      hNotInd hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl addrs hZone3
      ⟨okVal, hOk0Ax, hLvlB, hTcOps⟩ hPre0 hPre3,
    fun v => ?_⟩
  obtain ⟨cfg, hTcEq, hrt0, hHkEq, _, _, _⟩ := hCfgOf v
  refine ⟨cfg, hTcEq, hHkEq, fun hPinsEq hToCic hState hd hRE heT hQ => ?_⟩
  rw [← hTcEq]
  refine sfV2Kissat_tcAccelDispatch_live_sound api ro Ψ_in Ψ_tc Γbase hxbB hΨinM hΨtcM hΓ₀ hΨNb
    hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hInc hDec hNat hNil hApp hMc hMkLit cfg hmE hB_cb (hHkEq ▸ hHooksNe) hCb0 hCbBind hrt0 hRecAr
    (fun eE H' res hLiveHit => ?_) hState hd hRE heT hQ
  have hKw := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
  have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
    lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
      (hPinsEq ▸ hLiveHit.1)
  exact (v2MvKissatCicHitB8_to_dynHitSound hInv3.2.1 (hToCic eE H' res hPass hLiveHit)).1

end

#assert_std3 SfV2KissatLiveTcStateAt
#assert_std3 sfV2Kissat_tryReduceAccelGated_live_sound
#assert_std3 sfV2Kissat_tcAccelDispatch_live_sound
#assert_std3 sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128
#assert_std3 sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbLive
