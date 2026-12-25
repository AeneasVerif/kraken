/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) Non-Inductive 4-Adapter Bridge
(`SingleFile/UnivV2NonIndTcBridgeKissat`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Constructively discharges the 4-adapter non-inductive TC callback soundness bridge for
**REAL LIVE Kissat Mode-V** (`hooks = blk + 400#64 ≠ 0#64` — NO `hooks = 0#64` shortcut!):

- **`sfV2KissatMv_nonIndTcBridge_discharged`**:
  fuses `v2AdMvKissat_4adapters_Γ1b_uncond` (REAL LIVE Mode-V memory safety +
  `v2AdMvKissatRunMem` preservation) with our 4 compiled CIC soundness bridges
  (`v2NonInd_ad{Check,EnsureSort,IsProp,IsDefEq}_cic_sound`) via `v2ObsCodeSpecAll Ψ_ad` +
  `v2Obs_liveHeapInv_expr_det` across ALL `4` adapters (`checkFn`, `ensureSortFn`, `isPropFn`,
  `isDefEqFn`) on concrete aligned LIVE Mode-V two-zone state (`v2AdMvKissatRunMem`), eliminating
  both `v2NonIndTcBridge` and `hDet`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissat

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcFullCicSound (isDefEqCastB_wf)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem v2AdMvKissat_4adapters_Γ1b_uncond)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2NonIndTcBridgeBase
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2NonIndTcBridgeKissat leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: Two-Zone Framing & Per-Adapter Bridges -/

private theorem km_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem km_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
    rw [hBufEq]; exact hq
  exact km_sep_mem_of_left (by fperm hmCs :
    ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem km_run_liveHeapInv {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) : LkLiveHeapInv rt H m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1

private theorem km_run_extFramed {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple}
    {R_env : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {mvEnv : BitVec 64} {td mvTc : LkDecodeTcStateData}
    {le errSlot : BitVec 32}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hMvTc : sfSafeTcInv (H, ext) blk mvEnv mvTc)
    (hFrO : LkExtFramed rawOuter F_outer)
    (hExtEq : ext = allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc)
      rawOuter) (v2TcCacheBufs td)))
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envRaw envVer lkenv mE → q ∈ mE)
    (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64) :
    LkExtFramed ext
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆
       (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
        lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
        lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
        array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_outer)) := by
  intro q c hqc mAll hmAll
  rw [hExtEq] at hqc
  have hU : ∀ {A B : AllocMap}, allocMapUnion A B q = some c → A q = some c ∨ B q = some c := by
    intro A B h; unfold allocMapUnion at h; cases hA : A q with
    | some ca => simp only [hA, Option.some.injEq] at h; exact Or.inl (by rw [h])
    | none => rw [hA] at h; exact Or.inr h
  rcases hU hqc with hBase | hRest1
  · rcases hRawOrig q c hBase with rfl | hInE
    · exact km_sep_mem_of_left (by fperm hmAll : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mAll)
        fun _ hT => td.mem_base hT
    · exact km_sep_mem_of_left (by fperm hmAll :
        (lkEnvLiveMemVerCov H R_env envRaw envVer lkenv ⋆ _) mAll) fun _ hE => hInE H _ hE
  · rcases hU hRest1 with hMvOuter | hTdBuf
    · rcases hU hMvOuter with hMvBuf | hOut
      · exact km_sep_mem_of_left (by fperm hmAll :
          (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mAll)
          fun _ hM => km_tcCacheBufs_framed hMvTc q c hMvBuf _ hM
      · exact km_sep_mem_of_left (by fperm hmAll : (F_outer ⋆ _) mAll)
          fun _ hO => hFrO q c hOut _ hO
    · exact km_sep_mem_of_left (by fperm hmAll : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mAll)
        fun _ hT => km_tcCacheBufs_framed hTc q c hTdBuf _ hT

private theorem km_envVer_of_cov {H : LkHeapMap} {R_env : Bag} {envRaw envVer : BitVec 64}
    {lkenv : LkEnv} {mE : Mem 64} (h : lkEnvLiveMemVerCov H R_env envRaw envVer lkenv mE) :
    ∃ Rv, (cell64 (envRaw + 40#64) envVer ⋆ Rv) mE :=
  (lkEnvLiveMemVerCov_to_ver h).2.1

private theorem km_run_split_for_ad {ro : RoState} {rt blk envPtr envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    ∃ F_rest : Mem 64 → Prop,
      ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envPtr ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
      sfSafeTcInv (H, ext) stRaw envPtr td ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad))))) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) ∧
      (∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) envVer ⋆ Rv) mF) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m := by
  rcases hRun with ⟨hCtxNe, hStNe, _, henvNe, hOps48, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hTc, hMvTc, _, _, _, hFrO, _, _, _, _, _, hInv, hExtEq, _, _, _, hRawOrig,
    hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
  refine ⟨mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆
    lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
    lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
      0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
    array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_outer,
    hCtxNe, hStNe, henvNe, hOps48, hTc,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv,
    km_run_extFramed (ro := ro) (rt := rt) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
      (pAI := pAI) (pCb := pCb) (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np)
      (rsl := rsl) (ev := ev) (csH := csH) (pes := pes) (le := le) (errSlot := errSlot)
      (blk := blk) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
      hTc hMvTc hFrO hExtEq hRawOrig hits misses rej t0 t1 t2 t3 t4 t5 t6 u8 u9 u10 u11 u12
      nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv,
    (fun mF hmF => by
      have hmF' : (lkEnvLiveMemVerCov H R_env envPtr envVer lkenv ⋆
          (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
           lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
           lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
           lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
           lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
             0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
           lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
           lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
             0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
           lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
           SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆
           array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
           cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_outer))
          mF := by fperm hmF
      obtain ⟨mE, mR, hu1, hd1, hE, _⟩ := sep_iff.mp hmF'
      obtain ⟨Rv, hRv⟩ := km_envVer_of_cov hE
      have hAll : ((cell64 (envPtr + 40#64) envVer ⋆ Rv) ⋆ Eq mR) mF :=
        sep_iff.mpr ⟨mE, mR, hu1, hd1, hRv, rfl⟩
      exact ⟨Rv ⋆ Eq mR, by fperm hAll⟩),
    by unfold lkAddDeclTcOpsMem at hm; fperm hm⟩

private theorem km_adCheck_bridge
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hSafe : ∀ {R_ad : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eE → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext ex
        mvEnv td mvTc le errSlot m →
      (∀ r H' ext' ex' mvEnv' td' mvTc' errOut m',
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
          (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' →
        Q (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envPtr, 1#32, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
    {R_ad : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (he : LiveExprIn H e eE) (hRe : HeapReach H (rcSupp (rcFull R_env R_ad)) e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp R_env) lp)
    (hCohLvl : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext
      ex mvEnv td mvTc le errSlot m)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
        (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env
        (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
        mvEnv' td' mvTc' le errOut m' →
      (r ≠ 0#64 → ∃ (rE : LkExpr) (e' ty' : VExpr),
        LiveExprIn H' r rE ∧ lkExprLC rE ∧
        TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
        e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
        e'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ∀ us, us.length = lps.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
          ∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
              ty' (.sort w)) →
      Q (r, ()) m') :
    Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envPtr, 1#32, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' mvEnv' td' mvTc' errOut,
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
          (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m'
    | some ⟨us, _, _⟩ => fun (raw, ()) m4 =>
      raw ≠ 0#64 →
        ∃ (H_end : LkHeapMap) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
          LkLiveHeapInv rt H_end m4 ∧ LiveExprIn H_end raw rE ∧ lkExprLC rE ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
          TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            ty' (.sort u)
  have hAll : ∀ i : ι, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envPtr, 1#32, e, lp, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe he hRe hlp hRlp hRun fun r H' ext' ex' mvEnv' td' mvTc' errOut m' hle hRes
        hRun' => ⟨H', ext', ex', mvEnv', td', mvTc', errOut, hle, hRes, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        km_run_split_for_ad hRun
      let R_keep := bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad)))
      refine hΨAd (v2NonInd_adCheck_cic_sound deps api hL2Sub ro Ψ_tc Ψ1b
        hΨtcM hΨ1bLe hB (v := fun i => us.getD i 0)
        (okV := fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧
          (fun i => us.getD i 0) = fun i => us0.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us.getD i 0))
        hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS
        ⟨us, hlen, hok, rfl⟩ (hTriad (fun i => us.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hInv1, hfp⟩ := hEnterInv htc0 hlen hok hPost
          have hReK : HeapReach H (rcSupp R_keep) e :=
            heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega)
              e hRe
          exact ⟨H, HeapReach H (rcSupp R_keep), Fr, hInv1, hfp, hReK, he, hlp⟩)
        (fun tc r H_tc Fr m2 htc0 hInv2 => hExitInv htc0 hlen hok hInv2)
        (hCohLvl us hlen hok).2)
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', mvEnv', td', mvTc', errOut, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' mvEnv' td' mvTc' errOut m' hle hRun' fun hr0 => ?_
  have hInv' := km_run_liveHeapInv hRun'
  obtain ⟨rE0', hrE0'⟩ := hRes hr0
  obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, rE0, e', ty', u0, hInvEnd0, hrE0, hlc0, _, htrE, htrR, hT0, _, hty0S⟩ :=
    hall (some ⟨us0, hlen0, hok0⟩) hr0
  have hrEq0 : rE0' = rE0 := v2Obs_liveHeapInv_expr_det hInv' hInvEnd0 hrE0' hrE0
  subst hrEq0
  have hwfE := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
  have hwfTy := (isDefEqCastB_wf hmE.metaCast.closed hty0S).1
  have huseE :=
    (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hT0).1
  have huseTy :=
    (IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hty0S).1
  refine ⟨rE0', e', ty', hrE0', hlc0, htrE, htrR, hwfE, hwfTy, huseE, huseTy,
    fun us hlen hok => ?_⟩
  obtain ⟨H_end1, rE1, e1', ty1', u1, hInvEnd1, hrE1, _, hcohR1, htrE1, htrR1, hT1, hBu1, hty1S⟩ :=
    hall (some ⟨us, hlen, hok⟩) hr0
  have hrEq1 : rE1 = rE0' := v2Obs_liveHeapInv_expr_det hInvEnd1 hInv' hrE1 hrE0'
  subst hrEq1
  have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrE1 htrE
    ((hCohLvl us hlen hok).1.top e1' e' htrE1 htrE) hT1
  have hEqR := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrR1 htrR
    (hcohR1.top ty1' ty' htrR1 htrR) hty1S
  exact ⟨hcohR1, .defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), u1, hBu1, IsDefEqCastB.refl_r hEqR⟩

private theorem km_adEnsureSort_bridge
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hSafe : ∀ {R_ad : Bag} {se oe : BitVec 64} {sE : LkExpr}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se sE → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
      (oe = 0#64 ∨ (∃ oeE : LkExpr, LiveExprIn H oe oeE) ∧
        HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext ex
        mvEnv td mvTc le errSlot m →
      (∀ r H' ext' ex' mvEnv' td' mvTc' errOut m',
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
          (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' →
        Q (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envPtr, 1#32, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
    {R_ad : Bag} {se oe : BitVec 64} {sE : LkExpr} {x' sortE' : VExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hse : LiveExprIn H se sE) (hRse : HeapReach H (rcSupp (rcFull R_env R_ad)) se)
    (hoe : oe = 0#64 ∨ (∃ oeE : LkExpr, LiveExprIn H oe oeE) ∧
      HeapReach H (rcSupp (rcFull R_env R_ad)) oe)
    (hlcS : lkExprLC sE) (htrS : TrExprS env lkenv lps .empty sE sortE')
    (hAllTy : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' sortE' ∧
      ∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          sortE' (.sort w))
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext
      ex mvEnv td mvTc le errSlot m)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
        (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env
        (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
        mvEnv' td' mvTc' le errOut m' →
      (r ≠ 0#64 → ∃ (uE : LkLevel) (u' : VLevel),
        u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
        lkLevelToVLevel lps uE = some u' ∧
        ∀ us, us.length = lps.length → okVal us →
          u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            x' (.sort u')) →
      Q (r, ()) m') :
    Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envPtr, 1#32, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' mvEnv' td' mvTc' errOut,
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) ∧
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
          (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m'
    | some ⟨us, _, _⟩ => fun (raw, ()) m4 =>
      raw ≠ 0#64 →
        ∃ (H_end : LkHeapMap) (uE : LkLevel) (u' : VLevel),
          LkLiveHeapInv rt H_end m4 ∧ u'.WF lps.length ∧
          LiveExprIn H_end raw (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            x' (.sort u')
  have hAll : ∀ i : ι, Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envPtr, 1#32, se, oe, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe hse hRse hoe hRun fun r H' ext' ex' mvEnv' td' mvTc' errOut m' hle hRes
        hRun' => ⟨H', ext', ex', mvEnv', td', mvTc', errOut, hle, hRes, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohS, hx, w, hBw, hsT⟩ := hAllTy us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        km_run_split_for_ad hRun
      let R_keep := bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad)))
      refine hΨAd (v2NonInd_adEnsureSort_cic_sound deps api hL2Sub ro Ψ_tc Ψ1b
        hΨtcM hΨ1bLe hB (v := fun i => us.getD i 0)
        (okV := fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧
          (fun i => us.getD i 0) = fun i => us0.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us.getD i 0))
        hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS
        ⟨us, hlen, hok, rfl⟩ hlcS hcohS htrS hBw hx hsT (hTriad (fun i => us.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hInv1, hfp⟩ := hEnterInv htc0 hlen hok hPost
          have hSeK : HeapReach H (rcSupp R_keep) se :=
            heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega)
              se hRse
          have hOeK : oe = 0#64 ∨ HeapReach H (rcSupp R_keep) oe :=
            hoe.imp id fun h =>
              heapReach_mono_root
                (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega) oe h.2
          exact ⟨H, HeapReach H (rcSupp R_keep), Fr, hInv1, hfp, hSeK, hOeK, hse⟩)
        (fun tc r H_tc Fr m2 htc0 hInv2 => hExitInv htc0 hlen hok hInv2))
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', mvEnv', td', mvTc', errOut, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' mvEnv' td' mvTc' errOut m' hle hRun' fun hr0 => ?_
  have hInv' := km_run_liveHeapInv hRun'
  obtain ⟨uE0', huE0'⟩ := hRes hr0
  obtain ⟨us0, hlen0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, uE0, u', hInvEnd0, hwfU, huE0, huL0, _, _⟩ :=
    hall (some ⟨us0, hlen0, hok0⟩) hr0
  have hEq0 : LkExpr.sort uE0' = LkExpr.sort uE0 :=
    v2Obs_liveHeapInv_expr_det hInv' hInvEnd0 huE0' huE0
  injection hEq0 with huEq0; subst huEq0
  refine ⟨uE0', u', hwfU, huE0', huL0, fun us hlen hok => ?_⟩
  obtain ⟨H_end1, uE1, u1', hInvEnd1, _, huE1, huL1, hBu1, hT1⟩ :=
    hall (some ⟨us, hlen, hok⟩) hr0
  have hEq1 : LkExpr.sort uE1 = LkExpr.sort uE0' :=
    v2Obs_liveHeapInv_expr_det hInvEnd1 hInv' huE1 huE0'
  injection hEq1 with huEq1; subst huEq1
  rw [huL0] at huL1; injection huL1 with hu'Eq; subst hu'Eq
  exact ⟨hBu1, hT1⟩

private theorem km_adIsProp_bridge
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs m0 Q0 X0)
    (hSafe : ∀ {R_ad : Bag} {ty : BitVec 64} {tyE : LkExpr}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyE → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext ex
        mvEnv td mvTc le errSlot m →
      (∀ res H' ext' ex' mvEnv' td' mvTc' errOut m',
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envPtr, 1#32, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
    {R_ad : Bag} {ty : BitVec 64} {tyE : LkExpr} {ty' : VExpr} {u : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hty : LiveExprIn H ty tyE) (hRty : HeapReach H (rcSupp (rcFull R_env R_ad)) ty)
    (hlcTy : lkExprLC tyE) (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hAllTy : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
        ty' (.sort u))
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext
      ex mvEnv td mvTc le errSlot m)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
        (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
        H' ext' ex' mvEnv' td' mvTc' le errOut m' →
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          ty' (.sort .zero)) →
      Q (res, ()) m') :
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' mvEnv' td' mvTc' errOut,
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H' ext' ex' mvEnv' td' mvTc' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ =>
      r ≠ 0#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
        ty' (.sort .zero)
  have hAll : ∀ i : ι, Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, ty, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe hty hRty hRun fun res H' ext' ex' mvEnv' td' mvTc' errOut m' _ hle hRun' =>
        ⟨H', ext', ex', mvEnv', td', mvTc', errOut, hle, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohTy, hTyS⟩ := hAllTy us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        km_run_split_for_ad hRun
      let R_keep := bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad)))
      refine hΨAd (v2NonInd_adIsProp_cic_sound deps api hL2Sub ro Ψ_tc Ψ1b
        hΨtcM hΨ1bLe hB (v := fun i => us.getD i 0)
        (okV := fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧
          (fun i => us.getD i 0) = fun i => us0.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us.getD i 0))
        hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS
        ⟨us, hlen, hok, rfl⟩ hlcTy hcohTy htrTy hTyS (hTriad (fun i => us.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hInv1, hfp⟩ := hEnterInv htc0 hlen hok hPost
          have hTyK : HeapReach H (rcSupp R_keep) ty :=
            heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega)
              ty hRty
          exact ⟨H, HeapReach H (rcSupp R_keep), Fr, hInv1, hfp, hTyK, hty⟩)
        (fun tc H_tc Fr m2 htc0 hInv2 => hExitInv htc0 hlen hok hInv2))
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', mvEnv', td', mvTc', errOut, hle, hRun'⟩ := hall none
  exact hQ res H' ext' ex' mvEnv' td' mvTc' errOut m' hle hRun'
    fun hne us hlen hok => hall (some ⟨us, hlen, hok⟩) hne

private theorem km_adIsDefEq_bridge
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hSafe : ∀ {R_ad : Bag} {t s : BitVec 64} {tE sE : LkExpr}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tE → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
      LiveExprIn H s sE → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext ex
        mvEnv td mvTc le errSlot m →
      (∀ res H' ext' ex' mvEnv' td' mvTc' errOut m',
        (res = 0#32 ∨ res = 1#32) →
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envPtr, 1#32, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2)
    {R_ad : Bag} {t s : BitVec 64} {tE sE : LkExpr} {t' s' : VExpr} {u : VLevel}
    {lps : List LkName} {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (ht : LiveExprIn H t tE) (hRt : HeapReach H (rcSupp (rcFull R_env R_ad)) t)
    (hs : LiveExprIn H s sE) (hRs : HeapReach H (rcSupp (rcFull R_env R_ad)) s)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hAllTy : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
      (∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          t' (.sort w)) ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
        s' (.sort u))
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
      pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext
      ex mvEnv td mvTc le errSlot m)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
        (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
        H' ext' ex' mvEnv' td' mvTc' le errOut m' →
      (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
        ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            t' s' (.sort u')) →
      Q (res, ()) m') :
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let ι := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  haveI : Nonempty ι := ⟨none⟩
  let Qs : ι → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' mvEnv' td' mvTc' errOut,
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') ∧
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H' ext' ex' mvEnv' td' mvTc' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ =>
      r ≠ 0#32 → ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          t' s' (.sort u')
  have hAll : ∀ i : ι, Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, t, s, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe ht hRt hs hRs hRun fun res H' ext' ex' mvEnv' td' mvTc' errOut m' _ hle
        hRun' => ⟨H', ext', ex', mvEnv', td', mvTc', errOut, hle, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohT, hcohS, ⟨w, hBw, htW⟩, hsU⟩ := hAllTy us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        km_run_split_for_ad hRun
      let R_keep := bagAdd ex (bagAdd mvTc.bag (bagAdd rest (rcFull R_env R_ad)))
      refine hΨAd (v2NonInd_adIsDefEq_cic_sound deps api hL2Sub ro Ψ_tc Ψ1b
        hΨtcM hΨ1bLe hB (v := fun i => us.getD i 0)
        (okV := fun lps0 => ∃ us0, us0.length = lps0.length ∧ okVal us0 ∧
          (fun i => us.getD i 0) = fun i => us0.getD i 0)
        (R_keep := R_keep) (F_rest := F_rest) (invH := invH (fun i => us.getD i 0))
        hmE hCtxNe hStNe henvNe hOps48 hTc hV2k hFr hEnvVer hmS
        ⟨us, hlen, hok, rfl⟩ hlcT hlcS hcohT hcohS htrT htrS hBw htW hsU
        (hTriad (fun i => us.getD i 0))
        (fun tc m1 htc0 hPost => by
          obtain ⟨Fr, hInv1, hfp⟩ := hEnterInv htc0 hlen hok hPost
          have hTK : HeapReach H (rcSupp R_keep) t :=
            heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega)
              t hRt
          have hSK : HeapReach H (rcSupp R_keep) s :=
            heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega)
              s hRs
          exact ⟨H, HeapReach H (rcSupp R_keep), Fr, hInv1, hfp, hTK, hSK, ht, hs⟩)
        (fun tc H_tc Fr m2 htc0 hInv2 => hExitInv htc0 hlen hok hInv2))
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', mvEnv', td', mvTc', errOut, hle, hRun'⟩ := hall none
  exact hQ res H' ext' ex' mvEnv' td' mvTc' errOut m' hle hRun'
    fun hne us hlen hok => hall (some ⟨us, hlen, hok⟩) hne

/-! ## 1. LIVE Mode-V Kissat (`hooks = blk + 400#64 ≠ 0#64`) 4-Adapter CIC+Safety Bridge -/

public section

/-- **LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) 4-Adapter Soundness Bridge
(`sfV2KissatMv_nonIndTcBridge_discharged`, ZERO `v2NonIndTcBridge`, ZERO `hDet`!):**
constructively fuses `v2AdMvKissat_4adapters_Γ1b_uncond` (REAL LIVE Mode-V memory safety +
`v2AdMvKissatRunMem` preservation) with our 4 compiled CIC soundness bridges
(`v2NonInd_ad{Check,EnsureSort,IsProp,IsDefEq}_cic_sound`) via `v2ObsCodeSpecAll Ψ_ad` +
`v2Obs_liveHeapInv_expr_det` across ALL `4` adapters (`checkFn`, `ensureSortFn`, `isPropFn`,
`isDefEqFn`)! -/
theorem sfV2KissatMv_nonIndTcBridge_discharged
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type}
    (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env) {Γ₀ : Env}
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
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
    {pCb : BitVec 64} (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hUses : EnvUsesOnlyDeclared env)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2) :
    -- 1. `lk_sf_v2_ad_check` (safety + `v2AdMvKissatRunMem` + full 19-rule CIC soundness):
    (∀ {R_ad : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eE → HeapReach H (rcSupp (rcFull R_env R_ad)) e →
      LiveLpsIn H lp lps → HeapReach H (rcSupp R_env) lp →
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE ∧
        LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE) →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext ex
        mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
          (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' →
        (r ≠ 0#64 → ∃ (rE : LkExpr) (e' ty' : VExpr),
          LiveExprIn H' r rE ∧ lkExprLC rE ∧
          TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
          e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
          e'.hasConst (fun n => (env.constants n).isNone) = false ∧
          ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
          ∀ us, us.length = lps.length → okVal us →
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
            ∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
                ty' (.sort w)) →
        Q (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envPtr, 1#32, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    -- 2. `lk_sf_v2_ad_ensure_sort`:
    (∀ {R_ad : Bag} {se oe : BitVec 64} {sE : LkExpr} {x' sortE' : VExpr} {lps : List LkName}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se sE → HeapReach H (rcSupp (rcFull R_env R_ad)) se →
      (oe = 0#64 ∨ (∃ oeE : LkExpr, LiveExprIn H oe oeE) ∧
        HeapReach H (rcSupp (rcFull R_env R_ad)) oe) →
      lkExprLC sE → TrExprS env lkenv lps .empty sE sortE' →
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' sortE' ∧
        ∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            sortE' (.sort w)) →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext ex
        mvEnv td mvTc le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env
          (if r = 0#64 then R_ad else rcAdd1 R_ad r) rest rawBase rawOuter F_outer H' ext' ex'
          mvEnv' td' mvTc' le errOut m' →
        (r ≠ 0#64 → ∃ (uE : LkLevel) (u' : VLevel),
          u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧
          ∀ us, us.length = lps.length → okVal us →
            u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
              x' (.sort u')) →
        Q (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envPtr, 1#32, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    -- 3. `lk_sf_v2_ad_is_prop`:
    (∀ {R_ad : Bag} {ty : BitVec 64} {tyE : LkExpr} {ty' : VExpr} {u : VLevel} {lps : List LkName}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyE → HeapReach H (rcSupp (rcFull R_env R_ad)) ty →
      lkExprLC tyE → TrExprS env lkenv lps .empty tyE ty' →
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          ty' (.sort u)) →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext ex
        mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            ty' (.sort .zero)) →
        Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envPtr, 1#32, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    -- 4. `lk_sf_v2_ad_is_def_eq`:
    (∀ {R_ad : Bag} {t s : BitVec 64} {tE sE : LkExpr} {t' s' : VExpr} {u : VLevel}
        {lps : List LkName} {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
        {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tE → HeapReach H (rcSupp (rcFull R_env R_ad)) t →
      LiveExprIn H s sE → HeapReach H (rcSupp (rcFull R_env R_ad)) s →
      lkExprLC tE → lkExprLC sE →
      TrExprS env lkenv lps .empty tE t' → TrExprS env lkenv lps .empty sE s' →
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
        (∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            t' (.sort w)) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          s' (.sort u)) →
      v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
        nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer H ext ex
        mvEnv td mvTc le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
          (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp R_env))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
        v2AdMvKissatRunMem ro rt blk envPtr envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb
          pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
          H' ext' ex' mvEnv' td' mvTc' le errOut m' →
        (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
          ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
              t' s' (.sort u')) →
        Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envPtr, 1#32, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  have hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB := by
    have hEq : tcMemSafeDagConst 0 = 26 := by decide
    rwa [hEq]
  have hAd := v2AdMvKissat_4adapters_Γ1b_uncond (rt := rt) (blk := blk) (envRaw := envPtr)
    (envVer := envVer) (stRaw := stRaw) (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk)
    (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (pCb := pCb) (pExec := pExec)
    (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (lkenv := lkenv) (pes := pes) (mvM := mvM) (R_env := R_env) (rest := rest)
    (rawBase := rawBase) (rawOuter := rawOuter) (F_outer := F_outer)
    api ro Ψ_in Ψ_tc Ψ1b Ψ_ad Γbase hxbB hΨinM hΨtcM hΨ1bLe hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl
    hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp
    hMc hMkLit hB_cb hCb0 hCbBind hΨAd
  exact
    ⟨km_adCheck_bridge deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hB
        (hΨAd (Or.inl ⟨rfl, rfl⟩)) hAd.1 hUses hmE hNonEmpty hTriad hEnterInv hExitInv,
     km_adEnsureSort_bridge deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hB
        (hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩))) hAd.2.1 hmE hNonEmpty hTriad hEnterInv hExitInv,
     km_adIsProp_bridge deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hB
        (hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hAd.2.2.1 hmE hTriad hEnterInv hExitInv,
     km_adIsDefEq_bridge deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hB
        (hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hAd.2.2.2 hmE hTriad hEnterInv hExitInv⟩

end

#assert_std3 sfV2KissatMv_nonIndTcBridge_discharged

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissat
