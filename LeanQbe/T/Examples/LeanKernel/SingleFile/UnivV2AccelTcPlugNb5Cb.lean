/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNbCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 Live 5-Arg NativeBin Callback Bridge (`SingleFile/UnivV2AccelTcPlugNb5Cb`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) MR 128 live Tier-2
(`lk_sf_v2_native_bin5_cb`) total memory safety:

1. `plug_nb5Cb_mr128`: composes `plug_nb5Recognize_mr128`, `plug_nb5PinScan_mr128`,
   `plug_checkExprStd3_mr128`, `plug_verifyEnvPinned_envCov`, `plug_nb5CheckProof_mr128`,
   and `plug_nb5RunBin_mr128` over `SfV2AccelPlugExtInv` + MR 128
   `LkTwoZoneExtInv + LkAlgHeapInvLe + lkEnvLiveMemVerCov`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Cb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkDataIsGround lkEnvStructMem lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpState (SpecMono lkCps lkCps_mono lkTcEnvVerTag)
open Accel.Hook.Spec Accel.Hook.ProofGateSpec Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpL2Api NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivModeVTotalSafeGates (lkSfNbStrEqSliceRealSpec)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem SfNativeBinTrigsMem)
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull rcSupp_sub_add1 rcAdd1_self_pos LkRcInv heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLePin UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMpzBoundLePart1 UnivMpzBoundLePart2
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivV2AccelTcSafeBase (SfV2RootsIn lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeNb5Wp
  (lkSfV2NbVerifyExpTySpec lkSfV2Nb5TableFindSpec lkSfV2IsBaMkNameSpec)
open UnivV2AccelTcSafeNb5Wp2
  (lkSfV2Nb5RecognizeSpec lkSfV2Nb5CheckProofSpec lkSfV2Nb5RunBinSpec lkSfV2NativeBin5CbSpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugGate UnivV2AccelTcPlugOps UnivV2AccelTcPlugNb4
open UnivV2AccelTcPlugNb5RecMr128 UnivV2AccelTcPlugMvCb UnivV2AccelTcPlugNbCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "architecture-independence violation: imported {arch}"

private theorem nb5c_table_split_one {ro : RoState} {tbl : BitVec 64} {m : Mem 64}
    {P : Mem 64 → Prop}
    (hm : (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ P) m) :
    ∃ fnPtr F_tbl,
      ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr ∧
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ P) m ∧
      ∀ m' P', (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ P') m' →
        (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ P') m' := by
  obtain ⟨mT, mR, huT, hdT, ⟨hRoTbl, entries, hEntL, hEntOk, hmT⟩, hmR⟩ := sep_iff.mp hm
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntL)
  obtain ⟨hAddr, _, _, _, _⟩ := hEntOk 0 (by decide) (by simp)
  have hmT' : (cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
      (cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs)) mT := by
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      SfNativeBinTrigsMem, sep_emp] at hmT
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega]; fperm hmT
  refine ⟨ent.fnPtr, cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
      cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
      bytes ent.trigPtr trigBs, hAddr,
    by have h1 := sep_iff.mpr ⟨mT, mR, huT, hdT, hmT', hmR⟩; fperm h1,
    fun m' P' hm' => by
      obtain ⟨mT', mR', hu', hd', h1', h2'⟩ := sep_iff.mp (by fperm hm' :
        ((cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
          cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
          cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
          bytes ent.trigPtr trigBs) ⋆ P') m')
      refine sep_iff.mpr ⟨mT', mR', hu', hd', ⟨hRoTbl, [(ent, trigBs)], rfl, hEntOk, ?_⟩, h2'⟩
      simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
        SfNativeBinTrigsMem, sep_emp]
      rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega] at h1'; fperm h1'⟩

private theorem nb5c_pinsDen_idx {H : LkHeapMap}
    (pes : List PinEntryTuple) (peMs : List UnivPinSpec)
    (h : PinsDen lkDecodeModel (H, AllocMap.empty) pes peMs) :
    pes.length = peMs.length ∧
    ∀ (j : Nat) (hj : j < pes.length),
      LiveNameIn H (pes[j]'hj).1 (peMs[j]'(h.1 ▸ hj)).name :=
  ⟨h.1, fun j hj => (h.2 j hj (h.1 ▸ hj)).2.2.2.2.1.2⟩

private theorem nb5c_pin_nm_in_roots {H : LkHeapMap} {rsl ev roH pm cw cs : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {roots : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (h : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    {j : Nat} (hj : j < pes.length) : 0 < roots (pes[j]'hj).1 := by
  have hlen := hPins.1
  have hne : (pes[j]'hj).1 ≠ 0#64 := (hPins.2 j hj (by omega)).1
  exact h _ (by
    unfold sfModeVRootsBag
    exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_right ((bagOfPins_pos_of_getElem hj).1 hne)))))))

private theorem nb5c_pin_ci_in_roots {H : LkHeapMap} {rsl ev roH pm cw cs : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {roots : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (h : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    {pe : PinEntryTuple} (hmem : pe ∈ pes) : 0 < roots pe.2.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hlen := hPins.1
  have hne : (pes[i]'hi).2.1 ≠ 0#64 := (hPins.2 i hi (by omega)).2.1
  exact h _ (by
    unfold sfModeVRootsBag
    exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_right ((bagOfPins_pos_of_getElem hi).2 hne)))))))

private theorem nb5_exec_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx e sh0 : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest exBag : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {hits misses rej : BitVec 64} {tcCs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm baMkName : LkName}
    {t0 t1 : BitVec 32} {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64}
    {e1P e2P e3P e4P aSymP aWP proofE b0N b1N baMkNm : BitVec 64}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat} {eE aSymE aWE proofExpr : LkExpr}
    {H : LkHeapMap} {mEnv mEnv2 mW0 mF0 m3 : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hsh0 : sh0 ≠ 0#64) (hba0 : baMkNm ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hb0L : LiveNatIn H b0N n0) (hb1L : LiveNatIn H b1N n1)
    (hRb0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b0N)
    (hRb1 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) b1N)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hSymL : LiveExprIn H aSymP aSymE)
    (hRSym : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) aSymP)
    (hWL : LiveExprIn H aWP aWE)
    (hRW : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) aWP)
    (hPrfL : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) proofE)
    (hBaL : LiveNameIn H baMkNm baMkName) (hBaRest : 0 < rest baMkNm)
    (hct0 : LkTwoZoneCtor H LkPersistMap.empty e 5 [e1P, proofE] (scalarToBytes i64 eE.data))
    (hct1 : ∃ s1, LkTwoZoneCtor H LkPersistMap.empty e1P 5 [e2P, aWP] s1)
    (hct2 : ∃ s2 b1, LkTwoZoneCtor H LkPersistMap.empty e2P 5 [e3P, b1] s2)
    (hct3 : ∃ s3 b0, LkTwoZoneCtor H LkPersistMap.empty e3P 5 [e4P, b0] s3)
    (hct4 : ∃ s4 hd, LkTwoZoneCtor H LkPersistMap.empty e4P 5 [hd, aSymP] s4)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hRextEq : R_ext = bagAdd exBag (bagAdd (fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest))
    (hAextEq : A_ext = allocMapUnion tcCs.bufLive rawOuter)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNgL : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hshDen : ∀ sh ∈ ([sh0] : List (BitVec 64)), sh ≠ 0#64 →
      ∃ e0, lkDecodeModel.den (H, AllocMap.empty) sh (.expr e0))
    (hRootsIn : SfV2RootsIn rsl ev roH pm cw csH sbaH zbaH u64H pes [sh0] rest)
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
    (hAlg : LkAlgHeapInvLe M H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m3)
    (hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 : BitVec 64)
        (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
        (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
          tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
          pExec R_env pes mvM [sh0] rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX)
    (hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 (werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 →
          Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe M H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q => (R_loc0 q + R_ext' q) +
        rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM [sh0] rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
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
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
      (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
      sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
    univPinArrayMem pins pes ⋆ F_outer
  have hFrO5 : LkExtFramed rawOuter F_ext5 := fun q c hq mx hmx => by
    obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by dsimp only [F_ext5] at hmx; fperm hmx :
      (F_outer ⋆ _) mx)
    rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q c hq m1 h1))
  obtain ⟨shE, ⟨_, hShL⟩⟩ := hshDen sh0 (by simp) hsh0
  have hSubK : ∀ q, 0 < R_loc0 q + rcFull R_env R q → 0 < R_env q + R_keep q := fun q hq => by
    dsimp only [R_keep]; unfold rcFull at hq; omega
  have hSubRestK : ∀ q, 0 < rest q → 0 < R_env q + R_keep q := fun q hq => by
    dsimp only [R_keep]; omega
  refine plug_nb5CheckProof_mr128 api Ψ hΓ₀ (eE := eE) hB hrt0 hsh0 hba0 hmGe hRecAr
    (hAextEq ▸ hDisjBE) hDisjBA (hAextEq ▸ hDisjEA) hDisjCO hFrO5 hFrRest2
    (by dsimp only; rw [← hBagEq]; exact hAlg)
    (by dsimp only; rw [← hBagEq]; exact hMpzR) hmEnv2 hCsWf hNgL hNgIdx
    hShL (TwoZoneReach.root (hSubRestK _ (hRootsIn.2.2.2.2 sh0 (by simp) hsh0)))
    hBaL (TwoZoneReach.root (hSubRestK _ hBaRest))
    hSymL (heapReach_mono_root hSubK _ hRSym) hWL (heapReach_mono_root hSubK _ hRW)
    hPrfL (heapReach_mono_root hSubK _ hRPrf)
    hb0L (heapReach_mono_root hSubK _ hRb0) hb1L (heapReach_mono_root hSubK _ hRb1)
    hct0 hct1 hct2 hct3 hct4
    (fun mx hmx => ⟨lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
        cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
        cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 24#64) tbl ⋆ cell64 (nbCtx + 32#64) 1#64 ⋆
        cell64 (nbCtx + 56#64) sbaH ⋆ cell64 (nbCtx + 64#64) zbaH ⋆
        cell64 (nbCtx + 72#64) u64H ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
        cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
        univPinArrayMem pins pes ⋆ F_outer,
      by dsimp only [F_ext5] at hmx; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
         simp only [array64, sep_emp] at hmx; fperm hmx⟩)
    (by rw [hAextEq] at hm3; dsimp only [F_ext5]; fperm hm3)
    fun prfOk werr4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4 hle04 hSt4 hB4 hCs4 hNg4 hNgI4
      hmEnv4 hDomE4 hDBE4 hDEA4 hPrfWerr hm4 => ?_
  dsimp only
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
      (BitVec.ofNat 64 workCap) proofE werr4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4
      hleMask04 hleRestMask04 (plug_lkMpzAllocClosedOn_mono_mask hleRestMask04 hMpzClRest)
      hSt4 hB4 hCs4 hNg4 hNgI4 hmEnv4 hDomE04 hDBE4 hDEA4 (by dsimp only [F_ext5] at hm4; fperm hm4)
  rw [ite_eq_right hpk]
  have hwerr40 : werr4 = 0#32 := hPrfWerr hpk; subst hwerr40
  let R_tot4 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext4 q) + rcFull R_env R q
  have hb0_4 := plug_liveNatIn_mono_on_mask hleMask04 hRb0 hb0L
  have hb1_4 := plug_liveNatIn_mono_on_mask hleMask04 hRb1 hb1L
  obtain ⟨fnPtr4, F_tbl4, hAddr4, hm4Tbl, hRepTbl4⟩ := nb5c_table_split_one (by
    dsimp only [F_ext5] at hm4
    fperm hm4 : (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ _) m4)
  have hFr4 : LkExtFramed (allocMapUnion rawBase (allocMapUnion A_ext4 A))
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr4 ⋆ cell64 (nbCtx + 40#64) nbTrig ⋆
       cell64 (nbCtx + 24#64) tbl ⋆ cell64 nbTrig 0#64 ⋆
       cell64 (nbTrig + 8#64) b0N ⋆ cell64 (nbTrig + 16#64) b1N ⋆
       cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
       (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv4 ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx4 ngIdx4 ⋆ cs4.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        cell64 (nbTrig + 48#64) proofE ⋆
        cell64 nbCtx tcSt ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
        cell64 (nbCtx + 32#64) 1#64 ⋆ cell64 (nbCtx + 48#64) singH ⋆
        cell64 (nbCtx + 56#64) sbaH ⋆ cell64 (nbCtx + 64#64) zbaH ⋆
        cell64 (nbCtx + 72#64) u64H ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
        cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ F_tbl4 ⋆ array64 singH [sh0] ⋆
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
          exact plug_mem_union_iff.mpr (Or.inl
            (hDomE04 q cr (by simp [allocMapUnion, hr]) hqE))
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
            exact plug_mem_union_iff.mpr (Or.inl
              (hDomE04 q c (by simp [allocMapUnion, hr, hq]) hqE))
          · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
            subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  refine plug_nb5RunBin_mr128 hΨNb hAddr4 hfit hwLe hSt4 hB4 hFr4 hb0_4 hb1_4 hEnc0 hEnc1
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
        hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hmEnv5 : lkEnvLiveMemVerCov H5 R_env envP envVer lkenv mEnv4 :=
        lkEnvLiveMemVerCov_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
          simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
      have hCs5 : SfMemSafeCachesWf H5 R_pin4 cs4 :=
        sfMemSafeCachesWf_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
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
            simp only [rcSupp] at hq ⊢; omega))).anti
            fun _ h => heapReach_mask_iff.mp h)
      exact hRetZero 0#64 b0N b1N v0' v1' (BitVec.ofNat 64 workCap) proofE 1#32 H5 cs4 R_pin4
        ngPfx4 ngIdx4 pfxNm4 mEnv4 m6 hleMask05 hleRestMask05
        (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hSt5 hB5 hCs5 hNg5 hNgI4 hmEnv5
        hDomE04 hDBE4 hDEA4
        (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem lkSfNativeBinTrigMem
            fperm hm6T))
    (fun outE H5 m5 outExpr hout0 hle45 hSt5 hB5 houtL houtG hm5 => by
      have hm5T := hRepTbl4 m5 _ (by fperm hm5)
      have hleRestMask05 := plug_heapLeOn_trans hleRestMask04
        ((lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, R_ext4, bagAdd] at hq ⊢; omega))).anti
          fun _ h => heapReach_mask_iff.mp h)
      have hleEnv45 : LkHeapLeOn (HeapReach H4 (rcSupp R_env)) H4 H5 :=
        hle45.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, rcFull] at hq ⊢; omega)
      have hmEnv5 : lkEnvLiveMemVerCov H5 R_env envP envVer lkenv mEnv4 :=
        lkEnvLiveMemVerCov_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
          simp only [rcSupp, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
      have hCs5 : SfMemSafeCachesWf H5 R_pin4 cs4 :=
        sfMemSafeCachesWf_mono_on hSt4.2.1 (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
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
            simp only [rcSupp] at hq ⊢; omega))).anti
            fun _ h => heapReach_mask_iff.mp h)
      have hEq5 : rcAdd1 R_tot4 outE =
          (fun q => (R_loc0 q + R_ext4 q) +
            rcFull R_env (if outE = 0#64 then R else rcAdd1 R outE) q) := by
        rw [ite_eq_right hout0]; funext q; dsimp only [R_tot4]; simp only [rcAdd1, rcFull]; omega
      rw [hEq5] at hSt5 hB5
      obtain ⟨mExt5, hP5, hmE5⟩ := hPackNb 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4
        H5 m5 _ hleRestMask05 (plug_lkMpzAllocClosedOn_mono_mask hleRestMask05 hMpzClRest) hCs5
        hNg5 hNgI4 (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; fperm hm5T)
      exact hOut outE 0#32 H5 R_ext4 A_ext4 mEnv4 mExt5 m5 hleMask05 hSt5 hB5 hP5 hmEnv5
        hDomE04 hDBE4 hDEA4
        (fun h => absurd rfl h) (fun _ => ⟨outExpr, houtL, houtG⟩) (by fperm hmE5))

public section

/-- Full live hit/miss MR 128 total safety theorem for Tier 2 (`lk_sf_v2_native_bin5_cb`) on
`[bvSolveVerifiedBin]` over `SfV2AccelPlugExtInv` + MR 128 `LkTwoZoneExtInv + LkAlgHeapInvLe`. -/
theorem plug_nb5Cb_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {M : Nat} {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
      tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
      pExec R_env pes mvM shWords rest rawOuter F_outer inHook H R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe M H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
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
      LkAlgHeapInvLe M H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
        tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
        pExec R_env pes mvM shWords rest rawOuter F_outer inHook H' R_ext' A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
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
  rcases hPlug with ⟨hFrO, hEnvSubRest, hMpzClRest, exBag, hits, misses, rej, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRextEq, hAextEq, hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
    hpins0, hnp1, hnpLe, hpesLen, htbl0, hbins1, hbinsLe, hsing0, hshLen,
    hsba0, hzba0, hu640, hpExec0, hCsWf, hNgL, hNgIdx, hMvDen, hu64Den, hsbaDen, hzbaDen,
    hshDen, hRootsIn, hmExtBody⟩
  cases shWords with
  | nil => simp at hshLen
  | cons sh0 shTail =>
  cases shTail with
  | cons _ _ => simp at hshLen
  | nil =>
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  dsimp only [lkCps]
  unfold lkSfV2NativeBin5CbSpec
  dsimp only
  by_cases hev0 : ev = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hev0))))]
    exact hOut 0#64 0#32 H R_ext A_ext mEnv mExt m (LkHeapLeOn.refl _ _)
      (by rw [ite_eq_left rfl]; exact hAlg) (by rw [ite_eq_left rfl]; exact hMpzR) hPlugSave hmEnv
      (fun _ _ _ hq => hq) hDisjBE hDisjEA (fun _ => rfl) (fun h => absurd rfl h) hm
  rw [ite_eq_right (by rintro (h | h | h | h | h); exact hrt0 h; exact hwctx0 h
                       exact hnbCtx0 h; exact he0 h; exact hev0 h)]
  obtain ⟨evNm, hEvL⟩ : ∃ nm, LiveNameIn H ev nm := by
    have hE' := hMvDen.2.1; unfold OptDen at hE'
    cases hEq : mvM.evalWpName with
    | none => rw [hEq] at hE'; exact absurd hE' hev0
    | some nm => rw [hEq] at hE'; exact ⟨nm, hE'.2.2⟩
  have hmExtLift0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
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
        exact plug_mem_union_iff.mpr (Or.inr
          (plug_mem_union_iff.mpr (Or.inl hkE))))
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
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
  have hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none := fun p => by
    cases hc : tcCs.bufLive p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases ho : rawOuter p with
      | none => exact Or.inr rfl
      | some c2 =>
        exfalso
        obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp (by fperm hmExtBody :
          (tcCs.mem tcSt ⋆ (F_outer ⋆ _)) mExt)
        obtain ⟨mO, _, huO, _, hO, _⟩ := sep_iff.mp h2
        exact plug_mem_disj_not_both hd
          (sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf p c1 hc m1 h1)
          (by rw [← huO]; exact plug_mem_union_iff.mpr (Or.inl (hFrO p c2 ho mO hO)))
  have hPackNb : ∀ (w0 w1 w2 w3 w4 w5 w6 : BitVec 64)
      (tcCs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (H' : LkHeapMap) (mX : Mem 64) (P_other : Mem 64 → Prop),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      SfMemSafeCachesWf H' R_pin' tcCs' → LiveNameIn H' ngPfx' pfxNm' →
      ngIdx'.toNat ≤ 0xFFFFFFFF →
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX →
      ∃ mExt',
        SfV2AccelPlugExtInv ro [bvSolveVerifiedBin] rt pool envP envVer hooks pAccelCb actx
          tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev roH pm cw csH sbaH zbaH u64H
          pExec R_env pes mvM [sh0] rest rawOuter F_outer inHook H'
          (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
            rcUnit ngPfx' p) rest))
          (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
        (Eq mExt' ⋆ F_rest ⋆ P_other) mX := fun w0 w1 w2 w3 w4 w5 w6 tcCs' R_pin' ngPfx' ngIdx'
      pfxNm' H' mX P_o hleRest hMpz' hCs' hNg' hNgI' hmX => by
    have hmXF := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hmX : (Eq mF0 ⋆ _) mX)
    obtain ⟨mExt', mO, hu, hd, hmE', hmO⟩ := sep_iff.mp (by fperm hmXF :
      ((lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer) ⋆ (F_rest ⋆ P_o)) mX)
    have hDenMono : ∀ q v, 0 < rest q → lkDecodeModel.den (H, AllocMap.empty) q v →
        lkDecodeModel.den (H', AllocMap.empty) q v := fun q v hq hd =>
      plug_lkDecodeDenNz_mono_on_mask hleRest (TwoZoneReach.root hq) hd
    refine ⟨mExt', ⟨hFrO, hEnvSubRest, hMpz', exBag, hits, misses, rej, tcCs', R_pin',
      ngPfx', ngIdx', pfxNm', t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      w0, w1, w2, w3, w4, w5, w6, nbMrd, nbFl, nbRsv, rfl, rfl,
      hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
      hpins0, hnp1, hnpLe, hpesLen, htbl0, hbins1, hbinsLe, hsing0, hshLen,
      hsba0, hzba0, hu640, hpExec0, hCs', hNg', hNgI',
      UnivArenaTotalSafetyWpLoop.modeVBlobDen_preserve_of_den hMvDen hDenMono hRootsIn.1,
      let ⟨e0, hd0, hg0⟩ := hu64Den; ⟨e0, hDenMono _ _ hRootsIn.2.2.2.1 hd0, hg0⟩,
      let ⟨e0, hd0⟩ := hsbaDen; ⟨e0, hDenMono _ _ hRootsIn.2.1 hd0⟩,
      let ⟨e0, hd0⟩ := hzbaDen; ⟨e0, hDenMono _ _ hRootsIn.2.2.1 hd0⟩,
      fun sh hmem hne => let ⟨e0, hd0⟩ := hshDen sh hmem hne
        ⟨e0, hDenMono _ _ (hRootsIn.2.2.2.2 sh hmem hne) hd0⟩,
      hRootsIn, hmE'⟩, by have h1 := sep_iff.mpr ⟨mExt', mO, hu, hd, rfl, hmO⟩; fperm h1⟩
  have hRetZero : ∀ w0 w1 w2 w3 w4 w5 w6 (werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
      (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' mX : Mem 64),
      let R_tc' := fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_ext' := bagAdd exBag (bagAdd R_tc' rest)
      let A_ext' := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      LkAlgHeapInvLe M H' (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + R_ext' q) + rcFull R_env R q)) →
      SfMemSafeCachesWf H' R_pin' cs' → LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [sh0] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX → Q (0#64, ()) mX :=
    fun w0 w1 w2 w3 w4 w5 w6 werr' H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' mX
      hle hleR hMpz' hA' hB' hCs' hNg' hNgI' hmEnv' hDom' hDBE' hDEA' hmX => by
      obtain ⟨mExt', hP', hmE'⟩ := hPackNb w0 w1 w2 w3 w4 w5 w6 cs' R_pin' ngPfx' ngIdx' pfxNm' H'
        mX _ hleR hMpz' hCs' hNg' hNgI' (by fperm hmX)
      exact hOut 0#64 werr' H' _ _ mEnv' mExt' mX hle (by rw [ite_eq_left rfl]; exact hA')
        (by rw [ite_eq_left rfl]; exact hB') hP' hmEnv' hDom' hDBE' hDEA' (fun _ => rfl)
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
  refine plug_nb5Recognize_mr128 ro hev0 hAlg hE hRE hEvL (by fperm hmExtLift)
    (fun w0 w1 w2 w3 w4 w5 w6 m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hRetZero w0 w1 w2 w3 w4 w5 w6 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m1
        (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
        hCsWf hNgL hNgIdx hmEnv (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
        (by rw [hAextEq] at hm1; fperm hm1))
    (fun e1P e2P e3P e4P aSymP aWP proofE b0N b1N b0 b1 workCap n0 n1 aSymE aWE proofExpr m1
        hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym hWL hRW hPrfL hRPrf
        hct0 hct1 hct2 hct3 hct4 hm1 => by
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine ⟨0#64, 1#64, singH, _, by
        unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem at hm1; fperm hm1, ?_⟩
      rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 1#64) = false)]
      refine ⟨sh0, _, by
        rw [show singH + 0#64 * 8#64 = singH by bv_omega]; simp only [array64, sep_emp] at hm1
        fperm hm1, ?_⟩
      by_cases hsh0 : sh0 = 0#64
      · rw [ite_eq_left hsh0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m1
          (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
          hCsWf hNgL hNgIdx hmEnv (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hsh0]
      obtain ⟨hPesML, hPesIdx⟩ := nb5c_pinsDen_idx pes mvM.pins hMvDen.2.2.2.2.2.2
      refine ⟨pins, np, pes.map Prod.fst, by simp [hpesLen], by omega, ?_⟩
      refine plug_nb5PinScan_mr128 ro hAlg hMpzClRest hPesML
        (fun j hj => ⟨hPesIdx j hj, nb5c_pin_nm_in_roots hMvDen.2.2.2.2.2.2 hRootsIn.1 hj⟩)
        (by unfold lkSfNativeBinCtxMem at hm1; fperm hm1)
        fun baMkNm hba => ?_
      by_cases hba0 : baMkNm = 0#64
      · rw [ite_eq_left hba0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m1
          (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
          hCsWf hNgL hNgIdx hmEnv (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hba0]
      obtain ⟨baMkName, hBaL, hBaRest⟩ := hba.resolve_left hba0
      refine ⟨proofE, _, by unfold lkSfNativeBinTrigMem at hm1; fperm hm1, ?_⟩
      refine plug_checkExprStd3_mr128 hrt0 hAlg hMpzClRest hEnvSubRest hmEnv hPrfL (by fperm hm1)
        fun stdOk m2 hm2 => ?_
      dsimp only
      by_cases hso : stdOk = 0#32
      · rw [ite_eq_left hso]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m2
          (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
          hCsWf hNgL hNgIdx hmEnv (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm2; fperm hm2)
      rw [ite_eq_right hso]
      refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; fperm hm2, ?_⟩
      refine plug_verifyEnvPinned_envCov hrt0 hnpLe hpesLen hMvDen.2.2.2.2.2.2 hAlg hMpzClRest
        hEnvSubRest (fun pe hmem => nb5c_pin_ci_in_roots hMvDen.2.2.2.2.2.2 hRootsIn.1 hmem) hmEnv
        (by fperm hm2)
        fun pinOk mEnv2 m3 hmEnv2 hEnvDom2 hm3 => ?_
      dsimp only
      by_cases hpo : pinOk = 0#32
      · rw [ite_eq_left hpo]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv2 m3
          (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR)
          hCsWf hNgL hNgIdx hmEnv2 (fun q _ _ hq => hEnvDom2 q hq) (hAextEq ▸ hDisjBE)
          (hAextEq ▸ hDisjEA) (by rw [hAextEq] at hm3; fperm hm3)
      rw [ite_eq_right hpo]
      exact nb5_exec_mr128 api ro Ψ hΓ₀ hΨNb hB hrt0 hsh0 hba0 hmGe hRecAr hfit hwLe hb0L hb1L
        hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym hWL hRW hPrfL hRPrf hBaL hBaRest hct0 hct1 hct2 hct3 hct4
        hFrO hMpzClRest hRextEq hAextEq hCsWf hNgL hNgIdx hshDen hRootsIn hDisjCO hDisjBE hDisjBA
        hDisjEA hmW0 hmF0 hmOrigWF hFrRest hmEnv2 hEnvDom2 hAlg hMpzR (by fperm hm3) hPackNb
        hRetZero hOut)

end -- public section

#assert_std3 plug_nb5Cb_mr128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Cb
