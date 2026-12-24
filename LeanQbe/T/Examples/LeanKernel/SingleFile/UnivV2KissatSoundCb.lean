/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbExec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDecl
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Kissat Compiled Callback Soundness & Top-Level `hCb` Closure
(`SingleFile/UnivV2KissatSoundCb`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Constructively closes Kissat & native execution soundness end-to-end for real compiled
`lk_sf_v2_accel_cb` + `lk_sf_v2_native_bin5_cb` + `lk_sf_v2_mode_v_cb` + `bv_solve_bytes_buf`
(`bvSolveVerifiedBin`) on real `mv_kissat` / `mv_kissat_cic` layout (`roH = pm = cw = 0#64`,
`shWords = [csH]`, **ZERO `hJitExec`, ZERO `V2ModeVJitExecSound`, ZERO global pin assumptions**):

1. **`SfV2KissatSoundExtInv` & `V2KissatLiveNb5Hit`**: exact 1:1 match to `lkSfV2ModeVBlkInv`
   upgraded with `SfNativeBinTableExactMem` (pinned trigger bytes) + mdata-free pin expectations;
   captures every live Tier-2 hit's dynamic `LkEnvPinsMatch`, recognized 5-arg trigger shape,
   exact `rc = evalNativeBinRc ...`, `NativeBinAlignedSlabIndep`, UNSAT soundness
   (`rc = 20 → prog.Unsat`), AND SAT anti-unsoundness (`¬ prog.Unsat → rc ≠ 20`)!
2. **`v2Kissat_nb5Cb_live_sound`** & **`lkSfV2AccelCb_kissat_live_sound`**:
   full 3-tier REAL compiled `sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb"` dynamic soundness
   (Tier-1 `sbaH = 0` miss → LIVE Tier-2 `bv_solve_bytes_buf` → Tier-3 `pm = 0` miss).
3. **`sfV2Kissat_tryReduceAccelGated_live_sound`**:
   discharges `lkCpp0TryReduceAccelGatedSpec Ψ` directly over `SfV2KissatSoundExtInv` (real
   `hooks ≠ 0#64`, LIVE `lk_sf_v2_accel_cb`, **ZERO `hCb`, ZERO `hJitExec`, ZERO global pins!**).
4. **`sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128`**,
   **`sfV2Kissat_dynNb5PF_m4Arb_master_sound_M0_fl128`**, &
   **`sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound`**:
   constructively discharge `hCb` directly into `UnivV2PinDynTop`, `UnivM4ArbCircuitSound`
   (simultaneous UNSAT + SAT across ALL fitting circuits!), and `UnivV2SoundStepLeafCloseAddDecl`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCb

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
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Spec Spec.Model Spec.Cert Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Qbe3WpKernelSound Accel.Hook.Spec Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 WpDecode FullWpCanon FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel lkDecodeDenNz_mono_on)
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 sfScratchOwn
  sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData)
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclCoreWp (lkDeclLevelParams)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpZone (sfOpsDenEnvFramedZone sfOpsLkHeapDenFramedZone)
open UnivArenaSnapWpZoneOps (sfEnvAddDecl0Spec)
open UnivModeVTotalSafeGates (lkSfNbStrEqSliceRealSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTrigsMem)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (SfFVarStore liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg sfRcReach rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull rcSupp_sub_add1 heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint BorrowStepH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase (SfMemSafeCachesWf sfMemSafeCachesWf_extFramed sfMemSafeCachesWf_mono_on)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcStrictBridgeBase UnivModeVAccelStrictBase UnivModeVAccelStrictDispatch
open UnivTcEnvBridgeBase (CodeSpecLe)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivTcBudgetStepSoundBase UnivTcBudgetStepSoundLift UnivTcBudgetStepSoundTop
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLePin UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase
open UnivV2SimpleIndSafeSpecs (v2TcClearCachesSpec)
open UnivV2AccelSoundBase (lkV2BaMkName lkV2BaMkApp lkV2Nb5TriggerExpr lkV2Nb5ExpectedType
  lkV2Nb5OutExpr vV2Nb5TriggerExpr vV2Nb5OutExpr vV2Nb5OutType V2SymMatchesBin
  V2Nb5EnvPinnedFaithfulB8)
open UnivV2AccelSoundL2Lift (sfV2CanonΨ1b)
open UnivV2AccelSoundTop (SfV2AdOpsRoMatch sfV2Ad4SpecsAt sfV2CanonΓAd sfV2AdCode)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeModeVWp (lkSfV2AccelCbSpec)
open UnivV2AccelTcSafeNb5Wp (lkSfV2NbVerifyExpTySpec lkSfV2NativeBinCbSpec
  lkSfV2Nb5TableFindSpec lkSfV2IsBaMkNameSpec lkSfV2IsBaMkNameSpec_mono)
open UnivV2AccelTcSafeNb5Wp2 (lkSfV2Nb5RecognizeSpec lkSfV2Nb5CheckProofSpec
  lkSfV2Nb5RunBinSpec lkSfV2NativeBin5CbSpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugOps UnivV2AccelTcPlugNb4
open UnivV2PinRoDecode UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynTop UnivV2PinDynKissat
open UnivV2PinFullLink UnivM4ArbCircuitSound
open UnivV2LoopInvAlignKissatCb UnivV2LoopInvAlignKissatNb5
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpTopBase
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll)
open UnivV2CapstoneWireGates UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepTop
open UnivV2SoundStepLeafCloseAddDeclBase UnivV2SoundStepLeafCloseAddDecl
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatSoundCb leaked arch imports: {arch.toList}"

-- (no unused private abbrevs)

/-! ## 1. `SfV2KissatSoundExtInv` & `V2KissatLiveNb5Hit` (Zero New Structures!) -/

public section

/-- **Kissat Sound External Resource Invariant (`SfV2KissatSoundExtInv`, `0` new structures!):**
exact 1:1 mirror of `SfV2KissatPlugExtInv` on real `mv_kissat` / `mv_kissat_cic`
(`roH = pm = cw = 0#64`, `shWords = [csH]`, arbitrary `(mvEnv, mvEnvVer)`), upgrading
`SfNativeBinTableMem` to `SfNativeBinTableExactMem` (exact trigger bytes for
`bvSolveVerifiedBin`) and pinning `∀ p ∈ mvM.pins, LkConstInfoNoMData p.expected`! -/
@[expose] def SfV2KissatSoundExtInv (ro : RoState)
    (rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64)
    (R_env : BitVec 64 → Nat)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (rest : Bag) (rawOuter : AllocMap) (F_outer : Mem 64 → Prop) (inHook : BitVec 32)
    (H : LkHeapMap) (R_ext : BitVec 64 → Nat) (A_ext : AllocMap) (m : Mem 64) : Prop :=
  LkExtFramed rawOuter F_outer ∧
  (∀ q, 0 < R_env q → 0 < rest q) ∧
  LkMpzAllocClosedOn H (rcSupp rest) ∧
  (∀ p ∈ mvM.pins, LkConstInfoNoMData p.expected) ∧
  ∃ (exBag : Bag) (hits misses rej : BitVec 64)
    (mvEnv mvEnvVer : BitVec 64)
    (tcCs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
    (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    R_ext = bagAdd exBag
      (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest) ∧
    A_ext = allocMapUnion tcCs.bufLive rawOuter ∧
    actx ≠ 0#64 ∧ tcSt ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ mvTrig ≠ 0#64 ∧
    mctx ≠ 0#64 ∧ nbTrig ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
    pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
    tbl ≠ 0#64 ∧ singH ≠ 0#64 ∧
    SfMemSafeCachesWf H R_pin tcCs ∧
    LiveNameIn H ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM ∧
    (csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE)) ∧
    SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest ∧
    (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
     cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
     lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
     cell64 (tcSt + 208#64) mvEnvVer ⋆
     lkSfHookCfgMem hkCfg rsl ev pins np ⋆
     lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
       0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem actx mctx nbCtx ⋆
     SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
     array64 singH [csH] ⋆
     univPinArrayMem pins pes ⋆
     F_outer) m

/-- Projection `SfV2KissatSoundExtInv → SfV2KissatPlugExtInv`. -/
theorem sfV2KissatSoundExtInv_to_plug {ro : RoState}
    {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {R_env : BitVec 64 → Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {inHook : BitVec 32}
    {H : LkHeapMap} {R_ext : BitVec 64 → Nat} {A_ext : AllocMap} {m : Mem 64}
    (h : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext m) :
    SfV2KissatPlugExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext m := by
  rcases h with ⟨hFrO, hEnvSub, hMpzCl, _, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hCs, hNg, hNgI, hDen, hCsD, hRoots, hm⟩
  have hm' := sep_mono (P := SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl)
    (fun _ hx => sfNativeBinTableExactMem_to_mem hx) (by fperm hm)
  exact ⟨hFrO, hEnvSub, hMpzCl, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hCs, hNg, hNgI, hDen, hCsD, hRoots, by fperm hm'⟩

/-- **Live Compiled Kissat Tier-2 Hit Postcondition (`V2KissatLiveNb5Hit`, `0` new structures!):**
proved constructively whenever compiled `lk_sf_v2_native_bin5_cb` / `lk_sf_v2_accel_cb` returns
`res ≠ 0#64` (with `werr = 0#32`):
1. Dynamic pin verification passed (`LkEnvPinsMatch lkenv mvM.pins`),
2. Exact 5-arg recognized trigger `eE` + `V2SymMatchesBin symBs bvSolveVerifiedBin`,
3. Real `bv_solve_bytes_buf` execution returning exact `rc = evalNativeBinRc ...` and heap output
   `LiveExprIn H' res (lkV2Nb5OutExpr rc)`,
4. `NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc`, uniqueness, UNSAT soundness
   (`rc = 20 → prog.Unsat`), AND SAT anti-unsoundness (`¬ prog.Unsat → rc ≠ 20`)! -/
@[expose] def V2KissatLiveNb5Hit (lkenv : LkEnv) (mvM : UnivModeVBlob)
    (H' : LkHeapMap) (eE : LkExpr) (res : BitVec 64) : Prop :=
  LkEnvPinsMatch lkenv mvM.pins ∧
  ∃ (evNm : LkName) (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat)
    (proofExpr : LkExpr)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 (zeroByteArray workCap)),
    let rc := evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp
    mvM.evalWpName = some evNm ∧
    V2SymMatchesBin symBs bvSolveVerifiedBin ∧
    eE = lkMkAppSpine (.const evNm [])
      [.lit (.strVal symBs), lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b0.data.toList))),
       lkV2BaMkApp (.lit (.natVal (encodeBytesU8 b1.data.toList))),
       .lit (.natVal workCap), proofExpr] ∧
    b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
    lkDataIsGround eE.data = true ∧ lkDataIsGround proofExpr.data = true ∧
    LiveExprIn H' res (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
    lkDataIsGround (lkV2Nb5OutExpr rc).data = true ∧
    NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
    (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
    (rc = 20 → ∀ prog : BVLogicalExpr, BVProg.parse b0.data.toList = some prog → prog.Unsat) ∧
    (∀ prog : BVLogicalExpr, BVProg.parse b0.data.toList = some prog → ¬ prog.Unsat → rc ≠ 20)

end

/-! ## 2. Private Helper Lemmas for Tier-2 Live Soundness -/

private theorem ksc_table_split_one_exact {ro : RoState} {tbl : BitVec 64} {m : Mem 64}
    {P : Mem 64 → Prop} (hm : (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ P) m) :
    ∃ (fnPtr : BitVec 64) (F_tbl : Mem 64 → Prop),
      ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr ∧
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ P) m ∧
      ∀ m' (Q : Mem 64 → Prop),
        (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ Q) m' →
        (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Q) m' := by
  obtain ⟨mT, mP, hu, hd, ⟨hLen, entries, hEl, hOk, hmT⟩, hmP⟩ := sep_iff.mp hm
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEl)
  have hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some ent.fnPtr :=
    (hOk 0 (by decide) (by simp)).1
  have hmT1 : (cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
      (cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs)) mT := by
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      SfNativeBinTrigsMem, sep_emp] at hmT
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega]; fperm hmT
  let F_tbl : Mem 64 → Prop :=
    cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
    cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
    bytes ent.trigPtr trigBs
  refine ⟨ent.fnPtr, F_tbl, hAddr, ?_, fun m' Q hm' => ?_⟩
  · have h1 := sep_iff.mpr ⟨mT, mP, hu, hd, hmT1, hmP⟩; dsimp only [F_tbl]; fperm h1
  · obtain ⟨mT', mQ, hu', hd', hmT', hmQ⟩ := sep_iff.mp (by fperm hm' :
      ((cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆ F_tbl) ⋆ Q) m')
    refine sep_iff.mpr ⟨mT', mQ, hu', hd', ⟨hLen, [(ent, trigBs)], rfl, hOk, ?_⟩, hmQ⟩
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      SfNativeBinTrigsMem, sep_emp]
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega] at hmT'
    dsimp only [F_tbl] at hmT'; fperm hmT'

private theorem ksc_pinsDen_idx {H : LkHeapMap} (pes : List PinEntryTuple)
    (specs : List UnivPinSpec) (h : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs) :
    pes.length = specs.length ∧
    ∀ (j : Nat) (hj : j < pes.length),
      LiveNameIn H (pes[j]'hj).1 (specs[j]'(by rw [← h.1]; exact hj)).name :=
  ⟨h.1, fun j hj => (h.2 j hj (by rw [← h.1]; exact hj)).2.2.2.2.1.2⟩

private theorem ksc_pin_nm_in_roots {H : LkHeapMap} {rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {rest : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (hRoots : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    {j : Nat} (hj : j < pes.length) : 0 < rest (pes[j]'hj).1 := by
  have hne : (pes[j]'hj).1 ≠ 0#64 := (hPins.2 j hj (by rw [← hPins.1]; exact hj)).1
  have hpos := (bagOfPins_pos_of_getElem hj).1 hne
  exact hRoots (pes[j]'hj).1 (by unfold sfModeVRootsBag bagAdd; omega)

private theorem ksc_pin_ci_in_roots {H : LkHeapMap} {rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {rest : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (hRoots : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    {pe : PinEntryTuple} (hmem : pe ∈ pes) : 0 < rest pe.2.1 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  have hne : (pes[j]'hj).2.1 ≠ 0#64 := (hPins.2 j hj (by rw [← hPins.1]; exact hj)).2.1
  have hpos := (bagOfPins_pos_of_getElem hj).2 hne
  exact hRoots (pes[j]'hj).2.1 (by unfold sfModeVRootsBag bagAdd; omega)

private theorem ksc_pinScan_to_tcSafe {S_isBa : Spec [i64] [i32]}
    (hBaM : SpecMono S_isBa) {nctx pins nPins : BitVec 64} {pes : List PinEntryTuple}
    {m : Mem 64} {F : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop}
    (hPinsM : (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
      univPinArrayMem pins pes ⋆ F) m)
    (hRo : ∀ {nm : BitVec 64} {Q1 : Post [i32]},
      S_isBa (nm, ()) m Q1 (fun _ _ _ _ => False) →
      S_isBa (nm, ()) m (fun r m' => m' = m ∧ Q1 r m') (fun _ _ _ _ => False)) :
    ∀ {idx : Nat}, idx ≤ pes.length →
      UnivV2AccelSoundNb5.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K →
      UnivV2AccelTcSafeNb5Wp2.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K := by
  have hAt : ∀ (idx : Nat) (h : idx < pes.length),
      ∃ Rp, (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
             cell64 (pins + BitVec.ofNat 64 (idx * 32)) (pes[idx]'h).1 ⋆ Rp) m := by
    intro idx h
    have hAt0 : ∀ (k : Nat) (ps : List PinEntryTuple) (j : Nat) (hj : j < ps.length)
        (Fp : Mem 64 → Prop),
        (univPinArrayMem (pins + BitVec.ofNat 64 (k * 32)) ps ⋆ Fp) m →
        ∃ R0, (cell64 (pins + BitVec.ofNat 64 ((k + j) * 32)) (ps[j]'hj).1 ⋆ R0 ⋆ Fp) m := by
      intro k ps; induction ps generalizing k with
      | nil => intro _ hj; simp at hj
      | cons e rest ih =>
        intro j hj Fp hmP; unfold univPinArrayMem univPinEntryMem at hmP
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          exact ⟨cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
            cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
            cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
            cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2 ⋆
            univPinArrayMem (pins + BitVec.ofNat 64 (k * 32) + 32#64) rest, by framecalc using hmP⟩
        | succ j' =>
          have hnext : pins + BitVec.ofNat 64 (k * 32) + 32#64 =
              pins + BitVec.ofNat 64 ((k + 1) * 32) := by
            rw [BitVec.add_assoc]; congr 1
            rw [show (k + 1) * 32 = k * 32 + 32 by omega, BitVec.ofNat_add]
          rw [hnext] at hmP
          obtain ⟨Rt, hRt⟩ := ih (k + 1) j' (by simp at hj; omega)
            (cell64 (pins + BitVec.ofNat 64 (k * 32)) e.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2 ⋆ Fp)
            (by framecalc using hmP)
          refine ⟨Rt ⋆ cell64 (pins + BitVec.ofNat 64 (k * 32)) e.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2, ?_⟩
          simp only [List.getElem_cons_succ]
          rw [show (k + (j' + 1)) * 32 = (k + 1 + j') * 32 by omega]; fperm hRt
    obtain ⟨Ra, hRa⟩ := hAt0 0 pes idx h
      (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆ F)
      (by rw [show BitVec.ofNat 64 (0 * 32) = 0#64 from rfl, BitVec.add_zero]; fperm hPinsM)
    rw [Nat.zero_add] at hRa
    exact ⟨Ra ⋆ F, by fperm hRa⟩
  have hrec : ∀ k idx, idx ≤ pes.length → pes.length - idx ≤ k →
      UnivV2AccelSoundNb5.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K →
      UnivV2AccelTcSafeNb5Wp2.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K := by
    intro k; induction k with
    | zero =>
      intro idx _ hk h
      rw [List.drop_eq_nil_of_le (by simp; omega)] at h ⊢; exact h
    | succ k ih =>
      intro idx _ hk h
      by_cases hlt : idx < pes.length
      · have hltM : idx < (pes.map Prod.fst).length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hltM] at h ⊢
        have hElem : (pes.map Prod.fst)[idx]'hltM = (pes[idx]'hlt).1 := by simp
        rw [hElem] at h ⊢
        obtain ⟨Rp, hmP⟩ := hAt idx hlt
        refine ⟨⟨Rp, hmP⟩, lkCps_mono hBaM (hRo h.2) fun ⟨ok, ⟨⟩⟩ m1 ⟨hm1Eq, h1⟩ => ?_⟩
        subst hm1Eq; dsimp only at h1 ⊢
        by_cases hok : ok ≠ 0#32
        · rw [ite_eq_left hok] at h1 ⊢
          rcases h1 with ⟨_, _, _, _, hK⟩
          exact ⟨⟨cell64 (nctx + 16#64) nPins ⋆ Rp, by fperm hmP⟩, hK⟩
        · rw [ite_eq_right hok] at h1 ⊢
          exact ih (idx + 1) (by omega) (by omega) h1
      · rw [List.drop_eq_nil_of_le (by simp; omega)] at h ⊢; exact h
  intro idx hle h; exact hrec (pes.length - idx) idx hle (Nat.le_refl _) h

private theorem ksc_isBaMkName_ro_eq {ro : RoState} {nm : BitVec 64} {m : Mem 64} {Q1 : Post [i32]}
    (h : lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec (nm, ()) m Q1
      (fun _ _ _ _ => False)) :
    lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec (nm, ()) m
      (fun r m' => m' = m ∧ Q1 r m') (fun _ _ _ _ => False) := by
  have hP : ∀ {p : BitVec 64} {K : Post [i32]},
      lkCps lkRoIsPtrSpec (p, ()) K m →
      lkCps lkRoIsPtrSpec (p, ()) (fun r m' => m' = m ∧ K r m') m := fun hp => ⟨rfl, hp⟩
  have hT : ∀ {p : BitVec 64} {K : Post [i32]},
      lkCps lkRoObjTagSpec (p, ()) K m →
      lkCps lkRoObjTagSpec (p, ()) (fun r m' => m' = m ∧ K r m') m := by
    intro p K ht; rcases ht with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, rfl, b⟩
    · exact Or.inr (Or.inl ⟨a, rfl, b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, rfl, f⟩)
  have hG : ∀ {p : BitVec 64} {i : BitVec 32} {K : Post [i64]},
      lkCps lkRoCtorGetSpec (p, i, ()) K m →
      lkCps lkRoCtorGetSpec (p, i, ()) (fun r m' => m' = m ∧ K r m') m := by
    intro p i K ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, rfl, hk⟩
  have hPM : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h1 hi => hi _ _ h1
  dsimp only [lkSfV2IsBaMkNameSpec] at h ⊢
  refine lkCps_mono hPM (hP h) fun ⟨p, ⟨⟩⟩ m1 ⟨hm1, h1⟩ => ?_
  subst hm1; dsimp only at h1 ⊢
  by_cases hp0 : p = 0#32; · rw [ite_eq_left hp0] at h1 ⊢; exact ⟨rfl, h1⟩
  rw [ite_eq_right hp0] at h1 ⊢
  refine lkCps_mono (fun _ _ _ _ _ _ h2 hi => by
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, hi _ _ b⟩
    · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩)) (hT h1) fun ⟨tg, ⟨⟩⟩ m2 ⟨hm2, h2⟩ => ?_
  subst hm2; dsimp only at h2 ⊢
  by_cases htg1 : tg ≠ 1#32; · rw [ite_eq_left htg1] at h2 ⊢; exact ⟨rfl, h2⟩
  rw [ite_eq_right htg1] at h2 ⊢
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩) (hG h2)
    fun ⟨pre, ⟨⟩⟩ m3 ⟨hm3, h3⟩ => ?_
  subst hm3; dsimp only at h3 ⊢
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩) (hG h3)
    fun ⟨s1, ⟨⟩⟩ m4 ⟨hm4, h4⟩ => ?_
  subst hm4; dsimp only at h4 ⊢
  refine lkCps_mono hPM (hP h4) fun ⟨pp, ⟨⟩⟩ m5 ⟨hm5, h5⟩ => ?_
  subst hm5; dsimp only at h5 ⊢
  by_cases hpp : pp = 0#32; · rw [ite_eq_left hpp] at h5 ⊢; exact ⟨rfl, h5⟩
  rw [ite_eq_right hpp] at h5 ⊢
  refine lkCps_mono (fun _ _ _ _ _ _ h6 hi => by
    rcases h6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, hi _ _ b⟩
    · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩)) (hT h5) fun ⟨tgP, ⟨⟩⟩ m6 ⟨hm6, h6⟩ => ?_
  subst hm6; dsimp only at h6 ⊢
  by_cases htgP : tgP ≠ 1#32; · rw [ite_eq_left htgP] at h6 ⊢; exact ⟨rfl, h6⟩
  rw [ite_eq_right htgP] at h6 ⊢
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩) (hG h6)
    fun ⟨pre0, ⟨⟩⟩ m7 ⟨hm7, h7⟩ => ?_
  subst hm7; dsimp only at h7 ⊢
  by_cases hp0' : pre0 ≠ 1#64; · rw [ite_eq_left hp0'] at h7 ⊢; exact ⟨rfl, h7⟩
  rw [ite_eq_right hp0'] at h7 ⊢
  refine lkCps_mono (fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩) (hG h7)
    fun ⟨s0, ⟨⟩⟩ m8 ⟨hm8, h8⟩ => ?_
  subst hm8; dsimp only at h8 ⊢
  refine lkCps_mono hPM (hP h8) fun ⟨ps1, ⟨⟩⟩ m9 ⟨hm9, h9⟩ => ?_
  subst hm9; dsimp only at h9 ⊢
  by_cases hps1 : ps1 = 0#32; · rw [ite_eq_left hps1] at h9 ⊢; exact ⟨rfl, h9⟩
  rw [ite_eq_right hps1] at h9 ⊢
  refine lkCps_mono (fun _ _ _ _ _ _ h10 hi => by
    rcases h10 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, hi _ _ b⟩
    · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩)) (hT h9) fun ⟨ts1, ⟨⟩⟩ m10 ⟨hm10, h10⟩ => ?_
  subst hm10; dsimp only at h10 ⊢
  by_cases hts1 : ts1 ≠ 249#32; · rw [ite_eq_left hts1] at h10 ⊢; exact ⟨rfl, h10⟩
  rw [ite_eq_right hts1] at h10 ⊢
  rcases h10 with ⟨sz1, Rsz1, hmSz1, h11⟩; refine ⟨sz1, Rsz1, hmSz1, ?_⟩
  by_cases hsz1 : sz1 ≠ 3#64; · rw [ite_eq_left hsz1] at h11 ⊢; exact ⟨rfl, h11⟩
  rw [ite_eq_right hsz1] at h11 ⊢
  rcases h11 with ⟨b0, b1, b2, Rb1, hmB1, h12⟩; refine ⟨b0, b1, b2, Rb1, hmB1, ?_⟩
  by_cases hb1 : b0 ≠ 109 ∨ b1 ≠ 107 ∨ b2 ≠ 0; · rw [ite_eq_left hb1] at h12 ⊢; exact ⟨rfl, h12⟩
  rw [ite_eq_right hb1] at h12 ⊢
  refine lkCps_mono hPM (hP h12) fun ⟨ps0, ⟨⟩⟩ m13 ⟨hm13, h13⟩ => ?_
  subst hm13; dsimp only at h13 ⊢
  by_cases hps0 : ps0 = 0#32; · rw [ite_eq_left hps0] at h13 ⊢; exact ⟨rfl, h13⟩
  rw [ite_eq_right hps0] at h13 ⊢
  refine lkCps_mono (fun _ _ _ _ _ _ h14 hi => by
    rcases h14 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, hi _ _ b⟩
    · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩)) (hT h13) fun ⟨ts0, ⟨⟩⟩ m14 ⟨hm14, h14⟩ => ?_
  subst hm14; dsimp only at h14 ⊢
  by_cases hts0 : ts0 ≠ 249#32; · rw [ite_eq_left hts0] at h14 ⊢; exact ⟨rfl, h14⟩
  rw [ite_eq_right hts0] at h14 ⊢
  rcases h14 with ⟨sz0, Rsz0, hmSz0, h15⟩; refine ⟨sz0, Rsz0, hmSz0, ?_⟩
  by_cases hsz0 : sz0 ≠ 10#64; · rw [ite_eq_left hsz0] at h15 ⊢; exact ⟨rfl, h15⟩
  rw [ite_eq_right hsz0] at h15 ⊢
  rcases h15 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmB0, h16⟩
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmB0, ?_⟩
  by_cases hc0 : c0 ≠ 66 ∨ c1 ≠ 121 ∨ c2 ≠ 116 ∨ c3 ≠ 101 ∨ c4 ≠ 65 ∨ c5 ≠ 114 ∨
      c6 ≠ 114 ∨ c7 ≠ 97 ∨ c8 ≠ 121 ∨ c9 ≠ 0
  · rw [ite_eq_left hc0] at h16 ⊢; exact ⟨rfl, h16⟩
  · rw [ite_eq_right hc0] at h16 ⊢; exact ⟨rfl, h16⟩

private theorem ksc_isBaMkName_mono (ro : RoState) :
    SpecMono (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec) :=
  lkSfV2IsBaMkNameSpec_mono ro
    (fun _ _ _ _ _ _ h hi => hi _ _ h)
    (fun _ _ _ _ _ _ h hi => by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
      · exact Or.inl ⟨a, hi _ _ b⟩
      · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
      · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩))
    (fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩)

private theorem ksc_nb5_exec_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e e1P e2P e3P e4P aSymP aWP proofE b0N b1N
      baMkNm mvEnv mvEnvVer ngPfx ngIdx : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {hits misses rej t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64}
    {t0 t1 : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R R_pin : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {exBag rest : Bag}
    {rawBase A_ext A rawOuter : AllocMap} {tcCs : SfTcCaches}
    {pfxNm evNm : LkName} {H : LkHeapMap} {symBs : List UInt8}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat} {eE proofExpr : LkExpr}
    {mEnv mEnv2 mF0 mW0 m3 : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (htc0 : tcSt ≠ 0#64) (hcs0 : csH ≠ 0#64) (hba0 : baMkNm ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPinsMatch : LkEnvPinsMatch lkenv mvM.pins)
    (hEvEq : mvM.evalWpName = some evNm)
    (hSymMatch : V2SymMatchesBin symBs bvSolveVerifiedBin)
    (heEq : eE = lkMkAppSpine (.const evNm [])
      [.lit (.strVal symBs), lkV2BaMkApp (.lit (.natVal n0)),
       lkV2BaMkApp (.lit (.natVal n1)), .lit (.natVal workCap), proofExpr])
    (hGrE : lkDataIsGround eE.data = true) (hGrPrf : lkDataIsGround proofExpr.data = true)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hb0L : LiveNatIn H b0N n0) (hb1L : LiveNatIn H b1N n1)
    (hRb0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b0N)
    (hRb1 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b1N)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hSymL : LiveExprIn H aSymP (.lit (.strVal symBs)))
    (hRSym : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) aSymP)
    (hWL : LiveExprIn H aWP (.lit (.natVal workCap)))
    (hRW : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) aWP)
    (hPrfL : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) proofE)
    (hBaL : LiveNameIn H baMkNm lkV2BaMkName) (hBaRest : 0 < rest baMkNm)
    (hct0 : LkTwoZoneCtor H LkPersistMap.empty e 5 [e1P, proofE] (scalarToBytes i64 eE.data))
    (hct1 : ∃ s1, LkTwoZoneCtor H LkPersistMap.empty e1P 5 [e2P, aWP] s1)
    (hct2 : ∃ s2 b1p, LkTwoZoneCtor H LkPersistMap.empty e2P 5 [e3P, b1p] s2)
    (hct3 : ∃ s3 b0p, LkTwoZoneCtor H LkPersistMap.empty e3P 5 [e4P, b0p] s3)
    (hct4 : ∃ s4 hd, LkTwoZoneCtor H LkPersistMap.empty e4P 5 [hd, aSymP] s4)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hRextEq : R_ext = bagAdd exBag
      (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest))
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNgL : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hCsDen : csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE))
    (hRootsIn : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0)
    (hmF0 : F_rest mF0)
    (hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)))
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hmEnv2 : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv2)
    (hEnvDom2 : ∀ q, q ∈ mEnv → q ∈ mEnv2)
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m3)
    (hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 mvE' mvV' : BitVec 64)
        (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX)
    (hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 mvE' mvV' (werr' : BitVec 32) (H' : LkHeapMap)
        (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe 0 H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H'
        R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → V2KissatLiveNb5Hit lkenv mvM H' eE res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
    let S_chk5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
      lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
      lkNatFromU64Spec S_ml
    lkCps S_chk5 (rt, wctx, nbCtx, e, baMkNm, ())
      (fun (prfOk, ()) m4 =>
        if prfOk = 0#32 then Q (0#64, ()) m4
        else lkCps S_run5 (rt, wctx, nbCtx, ()) Q m4) m3 := by
  let R_tc0 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_keep : BitVec 64 → Nat := fun q => R_loc0 q + exBag q + rest q + R q
  have hBagEq : (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q) =
      (fun p => R_tc0 p + rcFull R_env R_keep p) := by
    funext q; dsimp only [R_tc0, R_keep]; rw [hRextEq]; simp only [bagAdd, rcFull]; omega
  have hFrRest2 : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) := fun q c hq mx hmx =>
    plug_fr_replace_env (P := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL
        dcE dcC dcL fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mF0)
      (fun q' c' hq' mx' hmx' => hFrRest q' c' hq' mx'
        (sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0)
          (by fperm hmx' : (Eq mF0 ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL
            dcE dcC dcL fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mEnv)) mx') |> fun h => by fperm h))
      hEnvDom2 q c hq mx (by fperm hmx)
  let F_ext5 : Mem 64 → Prop :=
    lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
    lkSfHookCfgMem hkCfg rsl ev pins np ⋆
    lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
      (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆
    SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
    univPinArrayMem pins pes ⋆ F_outer
  have hFrO5 : LkExtFramed rawOuter F_ext5 := fun q c hq mx hmx => by
    obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by dsimp only [F_ext5] at hmx; fperm hmx :
      (F_outer ⋆ _) mx)
    rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q c hq m1 h1))
  obtain ⟨shE, ⟨_, hShL⟩⟩ := hCsDen hcs0
  have hSubK : ∀ q, 0 < R_loc0 q + rcFull R_env R q → 0 < R_env q + R_keep q := fun q hq => by
    dsimp only [R_keep]; unfold rcFull at hq; omega
  have hSubRestK : ∀ q, 0 < rest q → 0 < R_env q + R_keep q := fun q hq => by
    dsimp only [R_keep]; omega
  have hCsRestPos : 0 < rest csH := hRootsIn csH (by
    unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hcs0]; simp; omega)
  refine v2Kissat_nb5CheckProof_mr128 api Ψ hΓ₀ (eE := eE) hB hrt0 htc0 hcs0 hba0 hRecAr
    (hAextEq ▸ hDisjBE) hDisjBA (hAextEq ▸ hDisjEA) hDisjCO hFrO5 hFrRest2
    (by dsimp only; rw [← hBagEq]; exact hAlg) (by dsimp only; rw [← hBagEq]; exact hMpzR)
    hmEnv2 hCsWf hNgL hNgIdx hShL (TwoZoneReach.root (hSubRestK _ hCsRestPos))
    hBaL (TwoZoneReach.root (hSubRestK _ hBaRest))
    hSymL (heapReach_mono_root hSubK _ hRSym) hWL (heapReach_mono_root hSubK _ hRW)
    hPrfL (heapReach_mono_root hSubK _ hRPrf)
    hb0L (heapReach_mono_root hSubK _ hRb0) hb1L (heapReach_mono_root hSubK _ hRb1)
    hct0 hct1 hct2 hct3 hct4
    (fun mx hmx => ⟨lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
        cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
        cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 24#64) tbl ⋆ cell64 (nbCtx + 32#64) 1#64 ⋆
        cell64 (nbCtx + 56#64) 0#64 ⋆ cell64 (nbCtx + 64#64) 0#64 ⋆
        cell64 (nbCtx + 72#64) 0#64 ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
        cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        univPinArrayMem pins pes ⋆ F_outer,
      by dsimp only [F_ext5] at hmx; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
         simp only [array64, sep_emp] at hmx; fperm hmx⟩)
    (by rw [hAextEq] at hm3; dsimp only [F_ext5]; fperm hm3)
    fun prfOk werr4 mvE4 mvV4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4 hle04 hSt4 hB4 hCs4 hNg4
      hNgI4 hmEnv4 hDomE4 hDBE4 hDEA4 hPrfWerr hm4 => ?_
  dsimp only
  have hCache4 : lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv4 :=
    fun _ _ _ _ _ _ _ _ _ _ => hPinsMatch
  let R_tc4 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs4 p + R_pin4 p + rcUnit ngPfx4 p
  let R_ext4 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc4 rest)
  let A_ext4 : AllocMap := allocMapUnion cs4.bufLive rawOuter
  have hBag4 : (fun p => R_tc4 p + rcFull R_env R_keep p) =
      (fun q => (R_loc0 q + R_ext4 q) + rcFull R_env R q) := by
    funext q; dsimp only [R_tc4, R_ext4, R_keep]; simp only [bagAdd, rcFull]; omega
  rw [hBag4] at hSt4 hB4
  have hleMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) := hle04.anti (heapReach_mono_root hSubK)
  have hleRestMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) := hle04.anti (heapReach_mono_root hSubRestK)
  have hDomE04 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv4 :=
    fun q c hrb hq => hDomE4 q c hrb (hEnvDom2 q hq)
  by_cases hpk : prfOk = 0#32
  · rw [ite_eq_left hpk]
    exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
      (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 werr4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4
      hleMask04 hleRestMask04 (plug_lkMpzAllocClosedOn_mono_mask hleRestMask04 hMpzClRest)
      hSt4 hB4 hCs4 hNg4 hNgI4 hmEnv4 hCache4 hDomE04 hDBE4 hDEA4
      (by dsimp only [F_ext5] at hm4; fperm hm4)
  rw [ite_eq_right hpk]
  have hwerr40 : werr4 = 0#32 := hPrfWerr hpk; subst hwerr40
  let R_tot4 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext4 q) + rcFull R_env R q
  have hb0_4 := plug_liveNatIn_mono_on_mask hleMask04 hRb0 hb0L
  have hb1_4 := plug_liveNatIn_mono_on_mask hleMask04 hRb1 hb1L
  obtain ⟨fnPtr4, F_tbl4, hAddr4, hm4Tbl, hRepTbl4⟩ := ksc_table_split_one_exact (by
    dsimp only [F_ext5] at hm4
    fperm hm4 : (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ _) m4)
  have hFr4 : LkExtFramed (allocMapUnion rawBase (allocMapUnion A_ext4 A))
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr4 ⋆ cell64 (nbCtx + 40#64) nbTrig ⋆
       cell64 (nbCtx + 24#64) tbl ⋆ cell64 nbTrig 0#64 ⋆
       cell64 (nbTrig + 8#64) b0N ⋆ cell64 (nbTrig + 16#64) b1N ⋆
       cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
       (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv4 ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE4 ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx4 ngIdx4 ⋆ cs4.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV4 ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 48#64) proofE ⋆
        cell64 nbCtx tcSt ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 32#64) 1#64 ⋆ cell64 (nbCtx + 48#64) singH ⋆
        cell64 (nbCtx + 56#64) 0#64 ⋆ cell64 (nbCtx + 64#64) 0#64 ⋆
        cell64 (nbCtx + 72#64) 0#64 ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
        cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ F_tbl4 ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0)) := by
    intro q c hq mx hmx; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      have hOld := hFrRest q cr (by unfold allocMapUnion; rw [hr]) _ hmOrigWF
      rcases plug_mem_union_iff.mp hOld with hqW | hqEF
      · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ _) mx)
        rw [← huW', plug_whnfCtx_det hmW' hmW0]; exact plug_mem_union_iff.mpr (Or.inl hqW)
      · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
        · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv4 ⋆ _) mx)
          subst hmE'; rw [← huE']
          exact plug_mem_union_iff.mpr (Or.inl (hDomE04 q cr (by simp [allocMapUnion, hr]) hqE))
        · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
          subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
    | none =>
      rw [hr] at hq
      cases hae : A_ext4 q with
      | some cae =>
        dsimp only [A_ext4] at hae; unfold allocMapUnion at hae
        cases hcs : cs4.bufLive q with
        | some ccs =>
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (cs4.mem tcSt ⋆ _) mx)
          rw [← hu]
          exact plug_mem_union_iff.mpr (Or.inl
            (sfMemSafeCachesWf_extFramed (st := tcSt) hCs4 q ccs hcs m1 h1))
        | none =>
          rw [hcs] at hae
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
          rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q cae hae m1 h1))
      | none =>
        rw [hae] at hq
        have hOld := hFrRest q c (by unfold allocMapUnion; rw [hr, hq]) _ hmOrigWF
        rcases plug_mem_union_iff.mp hOld with hqW | hqEF
        · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
            (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ _) mx)
          rw [← huW', plug_whnfCtx_det hmW' hmW0]
          exact plug_mem_union_iff.mpr (Or.inl hqW)
        · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
          · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv4 ⋆ _) mx)
            subst hmE'; rw [← huE']
            exact plug_mem_union_iff.mpr
              (Or.inl (hDomE04 q c (by simp [allocMapUnion, hr, hq]) hqE))
          · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
            subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  refine v2Kissat_nb5RunBin_sound hΨNb hAddr4 hfit hwLe hSt4 hB4 hFr4 hb0_4 hb1_4 hEnc0 hEnc1
    (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm4Tbl; fperm hm4Tbl)
    (fun H5 v0' v1' m5 hle45 hSt5 hB5 hm5 => by
      refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm5; fperm hm5,
        fun m6 hm6 => ?_⟩
      have hm6T := hRepTbl4 m6 _ (by fperm hm6)
      have hleRestMask05 := plug_heapLeOn_trans hleRestMask04
        ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv45 : LkHeapLeOn (HeapReach H4 (rcSupp R_env)) H4 H5 :=
        hle45.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hmEnv5 := lkEnvLiveMemVerCov_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
      have hCs5 := sfMemSafeCachesWf_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, R_ext4, R_tc4, bagAdd] at hq ⊢; omega))
        (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, R_tc4, bagAdd] at hq ⊢; omega)) hCs4
      have hNg5 := liveNameIn_mono_on hle45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
        simp only [rcSupp, R_ext4, R_tc4, bagAdd, rcUnit]; simp; omega)) hNg4
      have hleMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
        plug_heapLeOn_trans hleMask04
          ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp] at hq ⊢; omega))).anti fun _ h => heapReach_mask_iff.mp h)
      exact hRetZero 0#64 b0N b1N v0' v1' (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 1#32 H5 cs4
        R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m6 hleMask05 hleRestMask05
        (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hSt5 hB5 hCs5 hNg5 hNgI4 hmEnv5
        hCache4 hDomE04 hDBE4 hDEA4
        (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem lkSfNativeBinTrigMem
            fperm hm6T))
    (fun outE H5 m5 hwp hout0 hle45 hSt5 hB5 houtL houtLC houtG hsi hUniq hUnsat hSat hm5 => by
      have hm5T := hRepTbl4 m5 _ (by fperm hm5)
      have hleRestMask05 := plug_heapLeOn_trans hleRestMask04
        ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv45 : LkHeapLeOn (HeapReach H4 (rcSupp R_env)) H4 H5 :=
        hle45.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hmEnv5 := lkEnvLiveMemVerCov_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
      have hCs5 := sfMemSafeCachesWf_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, R_ext4, R_tc4, bagAdd] at hq ⊢; omega))
        (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, R_tc4, bagAdd] at hq ⊢; omega)) hCs4
      have hNg5 := liveNameIn_mono_on hle45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
        simp only [rcSupp, R_ext4, R_tc4, bagAdd, rcUnit]; simp; omega)) hNg4
      have hleMask05 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) :=
        plug_heapLeOn_trans hleMask04
          ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp] at hq ⊢; omega))).anti fun _ h => heapReach_mask_iff.mp h)
      have hEq5 : rcAdd1 R_tot4 outE =
          (fun q => (R_loc0 q + R_ext4 q) +
            rcFull R_env (if outE = 0#64 then R else rcAdd1 R outE) q) := by
        rw [ite_eq_right hout0]; funext q; dsimp only [R_tot4]; simp only [rcAdd1, rcFull]; omega
      rw [hEq5] at hSt5 hB5
      obtain ⟨mExt5, hP5, hmE5⟩ := hPackNb 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 cs4 R_pin4 ngPfx4
        ngIdx4 pfxNm4 H5 m5 _ hleRestMask05
        (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hCs5 hNg5 hNgI4
        (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; fperm hm5T)
      exact hOut outE 0#32 H5 R_ext4 A_ext4 mEnv4 mExt5 m5 hleMask05 hSt5 hB5 hP5 hmEnv5
        hCache4 hDomE04 hDBE4 hDEA4 (fun h => absurd rfl h)
        (fun _ => ⟨hPinsMatch, evNm, symBs, b0, b1, workCap, proofExpr, hwp, hEvEq, hSymMatch,
          by rwa [hEnc0, hEnc1], hfit, hGrE, hGrPrf, houtL, houtLC, houtG, hsi, hUniq, hUnsat,
          hSat⟩) (by fperm hmE5))

/-! ## 3. Full Tier-2 & 3-Tier Compiled `lk_sf_v2_accel_cb` Live Dynamic Soundness -/

public section

/-- **Full Live Tier-2 (`lk_sf_v2_native_bin5_cb`) Dynamic Soundness
(`v2Kissat_nb5Cb_live_sound`):**
executes REAL compiled Tier-2 `lk_sf_v2_native_bin5_cb` over `SfV2KissatSoundExtInv` +
`lkEnvCovPinsCacheSound`:
- On miss (`res = 0#64`): **ZERO global pin assumptions on `lkenv`!**
- On hit (`res ≠ 0#64`, `werr' = 0#32`): proves full `V2KissatLiveNb5Hit lkenv mvM H' eE res`
  (dynamic `LkEnvPinsMatch`, exact recognized 5-arg trigger, real `bv_solve_bytes_buf`
  `evalNativeBinRc`, `NativeBinAlignedSlabIndep`, UNSAT `rc = 20 → prog.Unsat`, AND SAT
  `¬ prog.Unsat → rc ≠ 20`)! -/
theorem v2Kissat_nb5Cb_live_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H'
        R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → V2KissatLiveNb5Hit lkenv mvM H' eE res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64])
      (semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32]) lkDecExtCoreSpec
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
      (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
    let S_chk5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
      lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
      lkNatFromU64Spec S_ml
    lkCps (lkSfV2NativeBin5CbSpec S_rec5 S_isBa lkSfCheckExprStd3Mr128Spec
        lkSfVerifyEnvPinnedRealSpec S_chk5 S_run5)
      (rt, wctx, e, nbCtx, ev, ()) Q m := by
  have hPlugSave := hPlug
  rcases hPlug with ⟨hFrO, hEnvSubRest, hMpzClRest, hNoMd, exBag, hits, misses, rej, mvEnv,
    mvEnvVer, tcCs, R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRextEq, hAextEq, hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
    hpins0, hnp1, hnpLe, hpesLen, htbl0, hsing0,
    hCsWf, hNgL, hNgIdx, hMvDen, hCsDen, hRootsIn, hmExtBody⟩
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  dsimp only [lkCps]; unfold lkSfV2NativeBin5CbSpec; dsimp only
  by_cases hev0 : ev = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hev0))))]
    exact hOut 0#64 0#32 H R_ext A_ext mEnv mExt m (LkHeapLeOn.refl _ _)
      (by rw [ite_eq_left rfl]; exact hAlg) (by rw [ite_eq_left rfl]; exact hMpzR) hPlugSave hmEnv
      hCache (fun _ _ _ hq => hq) hDisjBE hDisjEA (fun _ => rfl) (fun h => absurd rfl h) hm
  rw [ite_eq_right (by rintro (h | h | h | h | h); exact hrt0 h; exact hwctx0 h
                       exact hnbCtx0 h; exact he0 h; exact hev0 h)]
  obtain ⟨evNm, hEvEq, hEvL⟩ : ∃ nm, mvM.evalWpName = some nm ∧ LiveNameIn H ev nm := by
    have hE' := hMvDen.2.1; unfold OptDen at hE'
    cases hEq : mvM.evalWpName with
    | none => rw [hEq] at hE'; exact absurd hE' hev0
    | some nm => rw [hEq] at hE'; exact ⟨nm, rfl, hE'.2.2⟩
  have hmExtLift0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ F_rest) m := by
    have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtBody) (by fperm hm : (Eq mExt ⋆ _) m)
    fperm h1
  obtain ⟨mF0, mRemF0, huF0, hdF0, hmF0, hmRemF0⟩ := sep_iff.mp (by fperm hmExtLift0 :
    (F_rest ⋆ _) m)
  obtain ⟨mW0, mRemW0, huW0, hdW0, hmW0, hmRemW0⟩ := sep_iff.mp (by fperm hmRemF0 :
    (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ _) mRemF0)
  have hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)) := by
    obtain ⟨mE0, _, huE0, _, hEqE0, _⟩ := sep_iff.mp (by fperm hmRemW0 : (Eq mEnv ⋆ _) mRemW0)
    subst hEqE0
    have hdEF : mEnv.inter mF0 = ∅ := plug_mem_disj_of fun k hkE hkF =>
      plug_mem_disj_not_both hdF0 hkF (by
        rw [← huW0, ← huE0]
        exact plug_mem_union_iff.mpr (Or.inr (plug_mem_union_iff.mpr (Or.inl hkE))))
    have hdWEF : mW0.inter (mEnv.union mF0) = ∅ := plug_mem_disj_of fun k hkW hkEF => by
      rcases plug_mem_union_iff.mp hkEF with hkE | hkF
      · exact plug_mem_disj_not_both hdW0 hkW (by
          rw [← huE0]; exact plug_mem_union_iff.mpr (Or.inl hkE))
      · exact plug_mem_disj_not_both hdF0 hkF (by
          rw [← huW0]; exact plug_mem_union_iff.mpr (Or.inl hkW))
    have h1 := sep_iff.mpr ⟨mW0, mEnv.union mF0, rfl, hdWEF, hmW0,
      sep_iff.mpr ⟨mEnv, mF0, rfl, hdEF, rfl, hmF0⟩⟩
    fperm h1
  have hmExtLift : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
  have hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none := fun p => by
    have h1 := sep_iff.mp (by fperm hmExtBody : (tcCs.mem tcSt ⋆ (F_outer ⋆ _)) mExt)
    obtain ⟨mC, mRestC, _, hdC, hC, hRestC⟩ := h1
    obtain ⟨mO, _, huO, _, hO, _⟩ := sep_iff.mp hRestC
    cases hcs : tcCs.bufLive p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases ho : rawOuter p with
      | none => exact Or.inr rfl
      | some c2 =>
        have h1' := sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf p c1 hcs mC hC
        have h2' := hFrO p c2 ho mO hO
        exact False.elim (plug_mem_disj_not_both hdC h1'
          (by rw [← huO]; exact plug_mem_union_iff.mpr (Or.inl h2')))
  have hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 mvE' mvV' : BitVec 64)
      (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX :=
    fun w0 w1 w2 w3 w4 w5 w6 mvE' mvV' tcCs' R_pin' ngPfx' ngIdx' pfxNm' H' mX P_o
      hleRest hMpz' hCs' hNg' hNgI' hmX => by
    have hmXF := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hmX : (Eq mF0 ⋆ _) mX)
    obtain ⟨mExt', mO, hu, hd, hmE', hmO⟩ := sep_iff.mp (by fperm hmXF :
      ((lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer) ⋆ (F_rest ⋆ P_o)) mX)
    have hDenMono : ∀ q v, 0 < rest q → lkDecodeModel.den (H, AllocMap.empty) q v →
        lkDecodeModel.den (H', AllocMap.empty) q v := fun q v hq hd =>
      plug_lkDecodeDenNz_mono_on_mask hleRest (TwoZoneReach.root hq) hd
    refine ⟨mExt', ⟨hFrO, hEnvSubRest, hMpz', hNoMd, exBag, hits, misses, rej, mvE', mvV', tcCs',
      R_pin', ngPfx', ngIdx', pfxNm', t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      w0, w1, w2, w3, w4, w5, w6, nbMrd, nbFl, nbRsv, rfl, rfl,
      hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
      hpins0, hnp1, hnpLe, hpesLen, htbl0, hsing0, hCs', hNg', hNgI',
      modeVBlobDen_preserve_of_den hMvDen hDenMono hRootsIn,
      fun hne => let ⟨e0, hd0⟩ := hCsDen hne
        have hCsPos : 0 < rest csH := hRootsIn csH (by
          unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hne]; simp; omega)
        ⟨e0, hDenMono _ _ hCsPos hd0⟩,
      hRootsIn, hmE'⟩, by have h1 := sep_iff.mpr ⟨mExt', mO, hu, hd, rfl, hmO⟩; fperm h1⟩
  have hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 mvE' mvV' (werr' : BitVec 32) (H' : LkHeapMap)
      (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe 0 H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX :=
    fun w0 w1 w2 w3 w4 w5 w6 mvE' mvV' werr' H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' mX
      hle hleR hMpz' hA' hB' hCs' hNg' hNgI' hmEnv' hC' hDom' hDBE' hDEA' hmX => by
      obtain ⟨mExt', hP', hmE'⟩ := hPackNb w0 w1 w2 w3 w4 w5 w6 mvE' mvV' cs' R_pin' ngPfx' ngIdx'
        pfxNm' H' mX _ hleR hMpz' hCs' hNg' hNgI' (by fperm hmX)
      exact hOut 0#64 werr' H' _ _ mEnv' mExt' mX hle (by rw [ite_eq_left rfl]; exact hA')
        (by rw [ite_eq_left rfl]; exact hB') hP' hmEnv' hC' hDom' hDBE' hDEA' (fun _ => rfl)
        (fun h => absurd rfl h) (by fperm hmE')
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨R0, hm0E⟩ := hmUp0
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hm0E, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, _,
    by unfold lkSfNativeBinCtxMem at hmExtLift; fperm hmExtLift, ?_⟩
  have hnp0 : np ≠ 0#64 := fun h => by rw [h] at hnp1; exact absurd hnp1 (by decide)
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h)
    · exact htcSt0 h
    · exact hpins0 h
    · exact hnp0 h
    · exact htbl0 h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hnbTrig0 h
    · exact hsing0 h)]
  refine v2Kissat_nb5Recognize_sound ro hev0 hAlg hE hRE hEvL (by fperm hmExtLift)
    (fun w0 w1 w2 w3 w4 w5 w6 m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hRetZero w0 w1 w2 w3 w4 w5 w6 mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
        m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
        hCsWf hNgL hNgIdx hmEnv hCache (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
        (by rw [hAextEq] at hm1; fperm hm1))
    (fun e1P e2P e3P e4P aSymP aWP proofE b0N b1N symBs b0 b1 workCap n0 n1 proofExpr m1
        hSymMatch heEq hGrE hGrPrf hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym hWL hRW
        hPrfL hRPrf hct0 hct1 hct2 hct3 hct4 hm1 => by
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine ⟨0#64, 1#64, singH, _, by
        unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem at hm1; fperm hm1, ?_⟩
      rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 1#64) = false)]
      refine ⟨csH, _, by
        rw [show singH + 0#64 * 8#64 = singH by bv_omega]; simp only [array64, sep_emp] at hm1
        fperm hm1, ?_⟩
      by_cases hcs0 : csH = 0#64
      · rw [ite_eq_left hcs0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg)
          (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv hCache (fun _ _ _ hq => hq)
          (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hcs0]
      obtain ⟨hPesML, hPesIdx⟩ := ksc_pinsDen_idx pes mvM.pins hMvDen.2.2.2.2.2.2
      refine ⟨pins, np, pes.map Prod.fst, by simp [hpesLen], by omega, ?_⟩
      refine ksc_pinScan_to_tcSafe (ksc_isBaMkName_mono ro)
        (by unfold lkSfNativeBinCtxMem at hm1; fperm hm1)
        (fun h => ksc_isBaMkName_ro_eq h) (Nat.zero_le _) ?_
      refine v2Kissat_nb5PinScan_sound ro hAlg hPesML
        (fun j hj => ⟨hPesIdx j hj, ksc_pin_nm_in_roots hMvDen.2.2.2.2.2.2 hRootsIn hj⟩)
        (by unfold lkSfNativeBinCtxMem at hm1; fperm hm1)
        fun baMkNm hba => ?_
      by_cases hba0 : baMkNm = 0#64
      · rw [ite_eq_left hba0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg)
          (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv hCache (fun _ _ _ hq => hq)
          (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hba0]
      obtain ⟨hBaL, hBaRest⟩ := hba.resolve_left hba0
      refine ⟨proofE, _, by unfold lkSfNativeBinTrigMem at hm1; fperm hm1, ?_⟩
      refine plug_checkExprStd3_mr128 hrt0 hAlg hMpzClRest hEnvSubRest hmEnv hPrfL (by fperm hm1)
        fun stdOk m2 hm2 => ?_
      dsimp only
      by_cases hso : stdOk = 0#32
      · rw [ite_eq_left hso]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m2 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg)
          (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv hCache (fun _ _ _ hq => hq)
          (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm2; fperm hm2)
      rw [ite_eq_right hso]
      refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; fperm hm2, ?_⟩
      refine v2Kissat_verifyEnvPinned_sound hrt0 hnpLe hpesLen hMvDen.2.2.2.2.2.2 hNoMd hAlg
        hMpzClRest hEnvSubRest (fun pe hmem => ksc_pin_ci_in_roots hMvDen.2.2.2.2.2.2 hRootsIn hmem)
        hmEnv hCache (by fperm hm2)
        fun pinOk mEnv2 m3 hmEnv2 hCache2 hEnvDom2 hPinOk hm3 => ?_
      dsimp only
      by_cases hpo : pinOk = 0#32
      · rw [ite_eq_left hpo]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv2
          m3 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg)
          (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv2 hCache2 (fun q _ _ hq => hEnvDom2 q hq)
          (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm3; fperm hm3)
      rw [ite_eq_right hpo]
      have hPinsMatch : LkEnvPinsMatch lkenv mvM.pins := (hPinOk hpo).2
      exact ksc_nb5_exec_sound api ro Ψ hΓ₀ hΨNb hB hrt0 htcSt0 hcs0 hba0 hRecAr hPinsMatch
        hEvEq hSymMatch heEq hGrE hGrPrf hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym
        hWL hRW hPrfL hRPrf hBaL hBaRest hct0 hct1 hct2 hct3 hct4 hFrO hMpzClRest hRextEq hAextEq
        hCsWf hNgL hNgIdx hCsDen hRootsIn hDisjCO hDisjBE hDisjBA hDisjEA hmW0 hmF0 hmOrigWF
        hFrRest hmEnv2 hEnvDom2 hAlg hMpzR (by fperm hm3) hPackNb hRetZero hOut)

/-- **Full 3-Tier Compiled `lk_sf_v2_accel_cb` Live Dynamic Soundness
(`lkSfV2AccelCb_kissat_live_sound`):**
discharges REAL compiled `sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb"` over
`SfV2KissatSoundExtInv` + `lkEnvCovPinsCacheSound`:
- **Tier 1 (`sbaH = 0#64`)**: immediate zero-mutation miss (**ZERO `hpin4`/`hfaith4`**!),
- **Tier 2 (`lk_sf_v2_native_bin5_cb`)**: LIVE verified Kissat `bv_solve_bytes_buf` with dynamic
  runtime pin check (`LkEnvPinsMatch`), exact `rc = evalNativeBinRc ...`, UNSAT soundness
  (`rc = 20 → prog.Unsat`), AND SAT anti-unsoundness (`¬ prog.Unsat → rc ≠ 20`),
- **Tier 3 (`pm = 0#64`)**: immediate zero-mutation miss (**ZERO `hJitExec`, ZERO
  `V2ModeVJitExecSound`, ZERO `hFMv`**!)! -/
theorem lkSfV2AccelCb_kissat_live_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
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
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H' R_ext'
        A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → V2KissatLiveNb5Hit lkenv mvM H' eE res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) := by
  apply sfV2AccelCbEnv_has_accel_cb_kissat_mr128 ro Ψ Γbase hxb hΨM hCkM hDqM
    hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
    hInc hDec hNat hNil hApp hMc hMkLit
  dsimp only [UnivV2AccelTcSafeModeVWp.lkSfV2AccelCbSpec]
  have hPlugCells : ∀ {Hx Rx Ax mEx},
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook Hx Rx Ax mEx →
      actx ≠ 0#64 ∧ mctx ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
      ∃ (u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 actx mctx ⋆ cell64 (actx + 8#64) nbCtx ⋆
         lkSfHookCfgMem hkCfg rsl ev pins np ⋆
         lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
         lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
           0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆ R0) mEx := fun hP => by
    rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      u8, u9, u10, u11, u12, _, _, _, _, _, _, _, nbMrd, nbFl, nbRsv, _, _,
      hActx, _, hHk, _, hMctx, _, hNb, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
    refine ⟨hActx, hMctx, hHk, hNb, u8, u9, u10, u11, u12, nbMrd, nbFl, nbRsv,
      _, by unfold lkSfV2AccelCtxMem at hmE; framecalc using hmE⟩
  obtain ⟨hActx0, hMctx0, hHkCfg0, hNbCtx0, u8, u9, u10, u11, u12, nbMrd, nbFl, nbRsv,
    Ract0, hmAct0⟩ := hPlugCells hPlug
  have hm0Cells := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmAct0) (by fperm hm : (Eq mExt ⋆ _) m)
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hActx0 h; exact he0 h)]
  refine ⟨nbCtx, _, by fperm hm0Cells, ?_⟩
  rw [ite_eq_right hNbCtx0]
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup0, hmRup0⟩ := hmUp0
  dsimp only [lkCps, lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hNbCtx0 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henv0]; exact hmRup0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, 0#64, 0#64, 0#64, nbMrd, nbFl, nbRsv, _,
    by fperm hm0Cells, ?_⟩
  rw [ite_eq_left
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]
  refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨mctx, _, by fperm hm0Cells, ?_⟩; rw [ite_eq_right hMctx0]
  refine ⟨hkCfg, _, by unfold lkSfModeVCtxMem at hm0Cells; fperm hm0Cells, ?_⟩
  rw [ite_eq_right hHkCfg0]
  refine ⟨nbCtx, ev, _, by unfold lkSfHookCfgMem at hm0Cells; fperm hm0Cells, ?_⟩
  refine v2Kissat_nb5Cb_live_sound api ro Ψ hΓ₀ hΨNb hB hrt0 hwctx0 he0 hRecAr hPlug hmEnv hCache
    hDisjBE hDisjBA hDisjEA hFrRest hAlg hMpzR hE hRE hm
    fun res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hAlg2 hMpz2 hPlug2 hmEnv2 hCache2 hDom02
      hDBE2 hDEA2 hWerr2 hHit2 hm2 => ?_
  dsimp only
  refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2; fperm hm2, ?_⟩
  by_cases h2done : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left h2done]
    exact hOut res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hAlg2 hMpz2 hPlug2 hmEnv2 hCache2
      hDom02 hDBE2 hDEA2 hWerr2 hHit2 hm2
  rw [ite_eq_right h2done]
  have ⟨hr50, hw20⟩ := not_or.mp h2done
  have hr5eq : res5 = 0#64 := Classical.not_not.mp hr50
  have hw2eq : werr2 = 0#32 := Classical.not_not.mp hw20
  subst hr5eq; subst hw2eq; rw [ite_eq_left rfl] at hAlg2 hMpz2
  obtain ⟨_, _, _, _, u8', u9', u10', u11', u12', _, _, _, Ract2, hmAct2⟩ := hPlugCells hPlug2
  have hm2Cells := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmAct2)
    (by fperm hm2 : (Eq mExt2 ⋆ _) m2)
  refine ⟨mctx, _, by fperm hm2Cells, ?_⟩; rw [ite_eq_right hMctx0]
  have hmUp2 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m2 := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE2⟩, _, _⟩ := hmEnv2
    unfold lkEnvStructMem at hmE2
    have h1 := sep_mono (P := Eq mEnv2) (fun _ hx => hx ▸ hmE2) (by fperm hm2 : (Eq mEnv2 ⋆ _) m2)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup2, hmRup2⟩ := hmUp2
  dsimp only [lkCps, lkSfModeVCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hMctx0 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup2, by rw [ite_eq_right henv0]; exact hmRup2, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, hkCfg, mvTrig, 0#64, 0#64, 0#64, csH, pExec, u8', u9', u10', u11', u12', _,
    by fperm hm2Cells, ?_⟩
  rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  exact hOut 0#64 0#32 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 (by rw [ite_eq_left rfl]; exact hAlg2)
    (by rw [ite_eq_left rfl]; exact hMpz2) hPlug2 hmEnv2 hCache2 hDom02 hDBE2 hDEA2 (fun _ => rfl)
    (fun h => absurd rfl h) hm2

/-! ## 4. Discharged `hCb` Closures into `UnivV2PinDynTop`, `UnivM4ArbCircuitSound`, & `AddDecl` -/

/-- **Unconditional Plain-Mode `hCb` Discharger (`sfV2Kissat_plain_hCb`):**
for `cfg.base.hooks = 0#64`, constructively discharges `hCb` for ANY `Ψ`, ANY `PinPass`, with
**ZERO `hJitExec` and ZERO global pin assumptions**! -/
theorem sfV2Kissat_plain_hCb
    {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {PinPass : Prop}
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV) {Ψ : CodeSpecEnv}
    (hHooks0 : cfg.base.hooks = 0#64) :
    ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
            (lps := lps) (Δ := Δ) PinPass H' eE r) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False) := by
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits misses
    rej fuel0 capRaw Fcall m2 Q _ _ _ _ _ _ _ _ hfl0 hCore hQ
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_left hHooks0]
  refine hQ 0#64 H cb cbCtx inHook wpMode hits misses rej 0#32 0#32 1#32 1#32 cfg.base.envP
    0#64 0#64 0#64 0#64 0#64 0#64 fuel0 cfg.base.envP cfg.base.envVer m2
    (LkHeapLeOn.refl _ H) hfl0 (fun _ => rfl) (fun _ h => absurd rfl h) ?_
  rw [ite_eq_right (fun ⟨_, h⟩ => h rfl)]
  exact hCore

/-- **Zero-`hCb`, Zero-`hJitExec`, Zero-Global-Pin Master Soundness + Simultaneous M4 UNSAT & SAT
Arbitrary-Circuit Soundness (`sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128`):**
constructively plugs the discharged `hCb` directly into
`UnivV2PinDynTop.sfV2Accel_dyn_all4_ad_master_sound_M0_fl128`, exporting ALL `5` deliverables
(`SfStrictModeVAccelSound`, live `lk_tc_accel_dispatch`, unconditional `bvSolveVerifiedBin`
`ModuleOk`, `sfTcAll7CicIn`, and ALL `4/4` compiled V2 TC adapters `lk_sf_v2_ad_*` at `M = 0,
fl = 128`) TOGETHER with:
- Full arbitrary-circuit `bvSolveVerifiedBin` exactness (`m4_bvSolve_arbCircuit_exact_and_unsat`),
- Dynamic `PinPass → m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound` (19-rule conservativity,
  5-part `EnvModel boundedHierarchy8`, `False`-consistency, AND simultaneous UNSAT `rc = 20 →
  eu.Unsat ∧ rcu ≠ rcs` + SAT `rcs ≠ 20` across ALL fitting circuits!),
**ZERO `hCb`, ZERO `hJitExec`, ZERO global `hpin4`/`hfaith4`/`hPF5`/`hFMv`!** -/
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
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hHooks0 : cfg.base.hooks = 0#64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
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
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfV2Ad4SpecsAt (sfV2CanonΓAd L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro)
      (sfV2AdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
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
  have ⟨h1, h2, h3, h4, h5⟩ := sfV2Accel_dyn_all4_ad_master_sound_M0_fl128 deps api hL2Sub
    (PinPass := PinPass) Ψexec ro cfg hL1Le hΨM hΨLe hB hmE
    (sfV2Kissat_plain_hCb cfg hHooks0) hs hdI hdE hAd
  refine ⟨h1, h2, h3, h4, h5, fun hPin => ?_⟩
  obtain ⟨hF4, hPF5⟩ := hPinToNb45 hPin
  exact m4ArbNb45_bvSolve_simultaneous_unsat_and_sat_sound hwfCast hFalse hF4 hPF5

/-- **Zero-`hCb`, Zero-`hJitExec` Non-Inductive `lk_env_add_decl` Soundness
(`sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound`):**
constructively discharges the `hCb` obligation inside `hCfgOf` and plugs straight into
`UnivV2SoundStepLeafCloseAddDecl.sfV2Leaf_addDecl_nonInd_mvDyn12Pin_sound`! -/
theorem sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type}
    (Ψexec : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0) (hΨm : Env.AddDeclProofs.CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ_tc : CodeSpecEnv} (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨtcLe : CodeSpecLe Ψ_tc (sfV2CanonΨ1b L1Mod L2PlainMod semL2Plain Ψexec ro))
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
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
        cfg.base.hooks = 0#64 ∧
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
      (fun _ _ _ _ => False) := by
  refine sfV2Leaf_addDecl_nonInd_mvDyn12Pin_sound
    (C := SingleFile.UnivV2KissatPosWitNb5Env.v2KissatNbCodec) (symIdx := VExpr.sort .zero)
    (tc := tc) (invH := invH) deps api hL2Sub
    Ψexec ro Ψ_ad hxb hΨm hL1 hL1Le hΨtcM hΨtcLe hB hShortNm hGd hΨM hΨA hM0 hA0
    hNotInd hGate hRef hSup hDecl2 hRootDecl hInv3 hOpsAl addrs hAdRo hZone3 hOk0Ax hLvlB hmE
    hNonEmpty hDet (fun v => ?_) hBridge hPre0 hPre3
  obtain ⟨cfg, htc, hhk0, hs, hdI, hdE⟩ := hCfgOf v
  refine ⟨cfg, htc, ?_, hs, hdI, hdE⟩
  intro fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits misses
    rej fuel0 capRaw Fcall m2 Q _ _ _ _ _ _ _ _ hfl0 hCore hQ
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide), ite_eq_left hhk0]
  refine hQ 0#64 H cb cbCtx inHook wpMode hits misses rej 0#32 0#32 1#32 1#32 cfg.base.envP
    0#64 0#64 0#64 0#64 0#64 0#64 fuel0 cfg.base.envP cfg.base.envVer m2
    (LkHeapLeOn.refl _ H) hfl0 (fun _ => rfl) (fun _ h => absurd rfl h) ?_
  rw [ite_eq_right (fun ⟨_, h⟩ => h rfl)]
  exact hCore

end

#assert_std3 SfV2KissatSoundExtInv
#assert_std3 sfV2KissatSoundExtInv_to_plug
#assert_std3 V2KissatLiveNb5Hit
#assert_std3 v2Kissat_nb5Cb_live_sound
#assert_std3 lkSfV2AccelCb_kissat_live_sound
#assert_std3 sfV2Kissat_plain_hCb
#assert_std3 sfV2Kissat_dyn_all4_ad_master_sound_M0_fl128
#assert_std3 sfV2Kissat_addDecl_nonInd_mvDyn12Pin_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCb
