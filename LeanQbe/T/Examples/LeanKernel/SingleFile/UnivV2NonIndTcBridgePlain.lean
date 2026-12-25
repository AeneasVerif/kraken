/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInit
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Plain-Mode (`hooks = 0#64`) Non-Inductive 4-Adapter Soundness Bridge
(`SingleFile/UnivV2NonIndTcBridgePlain`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

- **`sfV2Plain_nonIndTcBridge_discharged`**:
  constructively fuses `v2AdPlain_4adapters_Γ1b_unsync` (Plain-mode memory safety +
  `v2AdPlainAlignRunMem` preservation) with our 4 compiled CIC soundness bridges
  (`v2NonInd_ad{Check,EnsureSort,IsProp,IsDefEq}_cic_sound`) via `v2ObsCodeSpecAll Ψ_ad` +
  `v2Obs_liveHeapInv_expr_det` across ALL `4` adapters (`checkFn`, `ensureSortFn`, `isPropFn`,
  `isDefEqFn`) on concrete aligned Plain-mode two-zone state (`hooks = 0#64`), eliminating both
  `v2NonIndTcBridge` and `hDet`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgePlain

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsNameLevelCtors (lkStringMemAt)
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState (lkExprMapMem lkExprPsetMem lkTcStateMem)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv)
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore lkSfCtxMem_to_region
  lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpBase UnivArenaSnapWpCleanCore UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivTcFullCicSound (isDefEqCastB_wf)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcClearErrExtCoreSpec
  sfV2AdBridge_tcMem_to_region120)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2EnvExtSplit v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2SimpleIndSafeTcAdapters (v2_extFramed_cell32_upd)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesUnsync (v2AdPlainAlignRunMem v2AdPlain_4adapters_Γ1b_unsync)
open UnivV2Std3GateWpBase (lkSfV2DeclDepthNoMDataSpec)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk lkV2IndMkShortNameEqSpec)
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_keepMetaOnFrame_ctxSt)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2QuotAndNonIndSoundPlainAddDecl
  (sfV2Plain_lkCheckNameSpec_of_align sfV2Plain_sfEnvAddConst0Spec_of_align
   sfV2Plain_sfExprCheckStructuralGenSpec_of_align sfV2Plain_sfEnvUpdateCleanSingleGenSpec_of_align
   sfV2Plain_sfDecRealSpec_of_align)
open UnivV2KissatMvNonIndQuotInit (sfV2Align_addDecl_quot_sound_uncond)
open UnivV2NonIndTcBridgeBase
open UnivV2NonIndTcBridgeStore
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
    throwError "SingleFile.UnivV2NonIndTcBridgePlain leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: Two-Zone Plain Framing, Splitting, & Live Heap Extraction -/

private theorem pl_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem pl_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt pool envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
    rw [hBufEq]; exact hq
  exact pl_sep_mem_of_left (by fperm hmCs :
    ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem pl_envData_mem_base {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envRaw mE) : envRaw ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm
    have hf := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at hf
    exact pl_sep_mem_of_left (by fperm hf : (cell64 envRaw _ ⋆ _) mE) fun _ h => cell64_mem_base h
  · rw [ite_eq_right hes] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm
      have hf := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at hf
      exact pl_sep_mem_of_left (by fperm hf : (cell64 envRaw _ ⋆ _) mE)
        fun _ h => cell64_mem_base h

private theorem pl_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hes : ed.es ≠ 0#64) (hm : ed.mem (H, ext) envRaw mE) :
    ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hes] at hm
  cases htk : ed.tokEs with
  | none => rw [htk] at hm; exact False.elim hm
  | some aSz =>
    rw [htk] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen) mE := by
      fperm hsp
    refine pl_sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem pl_envData_ver {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envRaw mE) :
    ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm
    have h := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h; exact ⟨_, by fperm h⟩
  · rw [ite_eq_right hes] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm; have h := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h
      exact ⟨_, by fperm h⟩

private theorem pl_run_liveHeapInv {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) : LkLiveHeapInv rt H m :=
  lkTwoZoneExt_to_liveHeapInv (by have hm := hRun.2.2.2.2.2.2.2; fperm hm)
    hRun.2.2.2.2.2.1.1.2.2.2.2.2.1

private theorem pl_run_split_for_ad {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {rest : Bag} {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ex : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m) :
    ∃ F_rest : Mem 64 → Prop,
      ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envPtr ≠ 0#64 ∧ opsRaw + 48#64 ≠ 0#64 ∧
      sfSafeTcInv (H, ext) stRaw envPtr td ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ex (bagAdd ed.bag rest))) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
        cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) ∧
      (∀ mF, F_rest mF → ∃ Rv, (cell64 (envPtr + 40#64) ed.ver ⋆ Rv) mF) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envPtr ⋆
       lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m := by
  rcases hRun with ⟨_, hCtxNe, hOps48, hEnv, hTc, hInv, hSp, hm⟩
  let F_rest : Mem 64 → Prop :=
    ed.mem (H, ext) envPtr ⋆ cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  refine ⟨F_rest, hCtxNe, hTc.1.1, hEnv.1.1, hOps48, hTc.1,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv, ?_, ?_, ?_⟩
  · intro q c hqc mx hmx
    rcases hSp q c hqc with ⟨h0, _⟩ | rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInF
    · exact absurd rfl h0
    · exact pl_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) q rt 0#64 envPtr ⋆ _) mx)
        fun _ hT => td.mem_base hT
    · exact pl_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx :
        (ed.mem (H, ext) q ⋆ _) mx) fun _ hE => pl_envData_mem_base hE
    · exact pl_sep_mem_of_left (by dsimp only [F_rest] at hmx; fperm hmx :
        (ed.mem (H, ext) envPtr ⋆ _) mx) fun _ hE => pl_envData_mem_es hes hE
    · exact pl_sep_mem_of_left (by fperm hmx : (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ _) mx)
        fun _ hT => pl_tcCacheBufs_framed hTc.1 q c hBuf _ hT
    · exact pl_sep_mem_of_left (by
        dsimp only [F_rest] at hmx
        have h1 : ((lkSfCtxMem ctxRaw stRaw 0#64 64#64 128#64 le 0#32 ⋆
            lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ⋆
            (td.mem (H, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H, ext) envPtr)) mx := by
          unfold lkAddDeclTcOpsMem; fperm hmx
        exact h1) hInF
  · intro mF hmF
    have hmF' : (ed.mem (H, ext) envPtr ⋆
        (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
         cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
         cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
         cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) mF := by
      dsimp only [F_rest] at hmF; fperm hmF
    obtain ⟨mE, mR, hu1, hd1, hE, _⟩ := sep_iff.mp hmF'
    obtain ⟨Rv, hRv⟩ := pl_envData_ver hE
    have hAll : ((cell64 (envPtr + 40#64) ed.ver ⋆ Rv) ⋆ Eq mR) mF :=
      sep_iff.mpr ⟨mE, mR, hu1, hd1, hRv, rfl⟩
    exact ⟨Rv ⋆ Eq mR, by fperm hAll⟩
  · dsimp only [F_rest]; unfold lkAddDeclTcOpsMem at hm; fperm hm

/-! ## 1. Plain-Mode (`hooks = 0#64`) Per-Adapter CIC + Safety Bridges -/

private theorem pl_adCheck_bridge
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
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {F_out : Mem 64 → Prop} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False))
    (hSafe : ∀ {rest : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eE → HeapReach H (fun q => 0 < rest q) e →
      LiveLpsIn H lp lps → HeapReach H (fun q => 0 < rest q) lp →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H ext ex ed td le errSlot m →
      (∀ r H' ext' td' errOut m',
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' →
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
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw 0#64 tc (opsRaw + 48#64) r H_tc m2)
    {rest : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (he : LiveExprIn H e eE) (hRe : HeapReach H (fun q => 0 < rest q) e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (fun q => 0 < rest q) lp)
    (hCohLvl : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE)
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
        errOut m' →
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
      ∃ H' ext' td' errOut,
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m'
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
      exact hSafe he hRe hlp hRlp hRun fun r H' ext' td' errOut m' hle hRes hRun' =>
        ⟨H', ext', td', errOut, hle, hRes, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        pl_run_split_for_ad hRun
      let R_keep := bagAdd ex (bagAdd ed.bag rest)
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
  obtain ⟨H', ext', td', errOut, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' td' errOut m' hle hRun' fun hr0 => ?_
  have hInv' := pl_run_liveHeapInv hRun'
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

private theorem pl_adEnsureSort_bridge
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
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {F_out : Mem 64 → Prop} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False))
    (hSafe : ∀ {rest : Bag} {se oe : BitVec 64} {sE : LkExpr}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se sE → HeapReach H (fun q => 0 < rest q) se →
      (oe = 0#64 ∨ (∃ oeE : LkExpr, LiveExprIn H oe oeE) ∧ HeapReach H (fun q => 0 < rest q) oe) →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H ext ex ed td le errSlot m →
      (∀ r H' ext' td' errOut m',
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' →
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
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw 0#64 tc (opsRaw + 48#64) r H_tc m2)
    {rest : Bag} {se oe : BitVec 64} {sE : LkExpr} {x' sortE' : VExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hse : LiveExprIn H se sE) (hRse : HeapReach H (fun q => 0 < rest q) se)
    (hoe : oe = 0#64 ∨ (∃ oeE : LkExpr, LiveExprIn H oe oeE) ∧ HeapReach H (fun q => 0 < rest q) oe)
    (hlcS : lkExprLC sE) (htrS : TrExprS env lkenv lps .empty sE sortE')
    (hAllTy : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' sortE' ∧
      ∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          sortE' (.sort w))
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
        errOut m' →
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
      ∃ H' ext' td' errOut,
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) ∧
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m'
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
      exact hSafe hse hRse hoe hRun fun r H' ext' td' errOut m' hle hRes hRun' =>
        ⟨H', ext', td', errOut, hle, hRes, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohS, hx, w, hBw, hsT⟩ := hAllTy us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        pl_run_split_for_ad hRun
      let R_keep := bagAdd ex (bagAdd ed.bag rest)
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
  obtain ⟨H', ext', td', errOut, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' td' errOut m' hle hRun' fun hr0 => ?_
  have hInv' := pl_run_liveHeapInv hRun'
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

private theorem pl_adIsProp_bridge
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
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {F_out : Mem 64 → Prop} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False))
    (hSafe : ∀ {rest : Bag} {ty : BitVec 64} {tyE : LkExpr}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyE → HeapReach H (fun q => 0 < rest q) ty →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H ext ex ed td le errSlot m →
      (∀ res H' ext' td' errOut m',
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
          H' ext' ex ed td' le errOut m' →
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
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw 0#64 tc (opsRaw + 48#64) r H_tc m2)
    {rest : Bag} {ty : BitVec 64} {tyE : LkExpr} {ty' : VExpr} {u : VLevel} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hty : LiveExprIn H ty tyE) (hRty : HeapReach H (fun q => 0 < rest q) ty)
    (hlcTy : lkExprLC tyE) (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hAllTy : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
        ty' (.sort u))
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H' ext' ex ed td' le errOut m' →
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
      ∃ H' ext' td' errOut,
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
          H' ext' ex ed td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ =>
      r ≠ 0#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
        ty' (.sort .zero)
  have hAll : ∀ i : ι, Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, ty, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe hty hRty hRun fun res H' ext' td' errOut m' hle hRun' =>
        ⟨H', ext', td', errOut, hle, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohTy, hTyS⟩ := hAllTy us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        pl_run_split_for_ad hRun
      let R_keep := bagAdd ex (bagAdd ed.bag rest)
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
  obtain ⟨H', ext', td', errOut, hle, hRun'⟩ := hall none
  exact hQ res H' ext' td' errOut m' hle hRun' fun hne us hlen hok =>
    hall (some ⟨us, hlen, hok⟩) hne

private theorem pl_adIsDefEq_bridge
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
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {F_out : Mem 64 → Prop} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd : ∀ {xs m0 Q0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False))
    (hSafe : ∀ {rest : Bag} {t s : BitVec 64} {tE sE : LkExpr}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tE → HeapReach H (fun q => 0 < rest q) t →
      LiveExprIn H s sE → HeapReach H (fun q => 0 < rest q) s →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H ext ex ed td le errSlot m →
      (∀ res H' ext' td' errOut m',
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
          H' ext' ex ed td' le errOut m' →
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
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw 0#64 tc (opsRaw + 48#64) r H_tc m2)
    {rest : Bag} {t s : BitVec 64} {tE sE : LkExpr} {t' s' : VExpr} {u : VLevel}
    {lps : List LkName} {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (ht : LiveExprIn H t tE) (hRt : HeapReach H (fun q => 0 < rest q) t)
    (hs : LiveExprIn H s sE) (hRs : HeapReach H (fun q => 0 < rest q) s)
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
    (hRun : v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
      H ext ex ed td le errSlot m)
    (hQ : ∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
        (errOut : BitVec 32) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H' ext' ex ed td' le errOut m' →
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
      ∃ H' ext' td' errOut,
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
          H' ext' ex ed td' le errOut m'
    | some ⟨us, _, _⟩ => fun (r, ()) _ =>
      r ≠ 0#32 → ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          t' s' (.sort u')
  have hAll : ∀ i : ι, Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envPtr, 1#32, t, s, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none =>
      exact hSafe ht hRt hs hRs hRun fun res H' ext' td' errOut m' hle hRun' =>
        ⟨H', ext', td', errOut, hle, hRun'⟩
    | some uPkg =>
      rcases uPkg with ⟨us, hlen, hok⟩
      obtain ⟨hcohT, hcohS, ⟨w, hBw, htW⟩, hsU⟩ := hAllTy us hlen hok
      obtain ⟨F_rest, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hFr, hEnvVer, hmS⟩ :=
        pl_run_split_for_ad hRun
      let R_keep := bagAdd ex (bagAdd ed.bag rest)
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
  obtain ⟨H', ext', td', errOut, hle, hRun'⟩ := hall none
  exact hQ res H' ext' td' errOut m' hle hRun' fun hne us hlen hok =>
    hall (some ⟨us, hlen, hok⟩) hne

public section

/-- **Plain-Mode (`hooks = 0#64`) 4-Adapter Soundness Bridge
(`sfV2Plain_nonIndTcBridge_discharged`, ZERO `v2NonIndTcBridge`, ZERO `hDet`!):**
constructively fuses `v2AdPlain_4adapters_Γ1b_unsync` (Plain-mode memory safety +
`v2AdPlainAlignRunMem` preservation) with our 4 compiled CIC soundness bridges
(`v2NonInd_ad{Check,EnsureSort,IsProp,IsDefEq}_cic_sound`) via `v2ObsCodeSpecAll Ψ_ad` +
`v2Obs_liveHeapInv_expr_det` across ALL `4` adapters (`checkFn`, `ensureSortFn`, `isPropFn`,
`isDefEqFn`)! -/
theorem sfV2Plain_nonIndTcBridge_discharged
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {F_out : Mem 64 → Prop} {okVal : List Nat → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hΨAd :
      let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
      let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx →
        Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
        xs mx Px Xx → Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs mx Px Xx →
        Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs mx Px Xx) ∧
      (∀ xs mx Px Xx, ΓAd "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
        xs mx Px Xx → Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs mx Px Xx))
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
      v2NonIndTcAllocPostMem rt envPtr stRaw 0#64 tc H ext R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw 0#64 tc (opsRaw + 48#64) r H_tc m2) :
    -- 1. `lk_sf_v2_ad_check`:
    (∀ {rest : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eE → HeapReach H (fun q => 0 < rest q) e →
      LiveLpsIn H lp lps → HeapReach H (fun q => 0 < rest q) lp →
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty eE ∧
        LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE) →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H ext ex ed td le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' →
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
    (∀ {rest : Bag} {se oe : BitVec 64} {sE : LkExpr} {x' sortE' : VExpr} {lps : List LkName}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se sE → HeapReach H (fun q => 0 < rest q) se →
      (oe = 0#64 ∨ (∃ oeE : LkExpr, LiveExprIn H oe oeE) ∧ HeapReach H (fun q => 0 < rest q) oe) →
      lkExprLC sE → TrExprS env lkenv lps .empty sE sortE' →
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty sE ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' sortE' ∧
        ∃ w, w.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            sortE' (.sort w)) →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H ext ex ed td le errSlot m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex ed td' le
          errOut m' →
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
    (∀ {rest : Bag} {ty : BitVec 64} {tyE : LkExpr} {ty' : VExpr} {u : VLevel} {lps : List LkName}
        {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyE → HeapReach H (fun q => 0 < rest q) ty →
      lkExprLC tyE → TrExprS env lkenv lps .empty tyE ty' →
      (∀ us, us.length = lps.length → okVal us →
        TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty tyE ∧
        HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
          ty' (.sort u)) →
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H ext ex ed td le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
          H' ext' ex ed td' le errOut m' →
        (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
            ty' (.sort .zero)) →
        Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envPtr, 1#32, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    -- 4. `lk_sf_v2_ad_is_def_eq`:
    (∀ {rest : Bag} {t s : BitVec 64} {tE sE : LkExpr} {t' s' : VExpr} {u : VLevel}
        {lps : List LkName} {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tE → HeapReach H (fun q => 0 < rest q) t →
      LiveExprIn H s sE → HeapReach H (fun q => 0 < rest q) s →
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
      v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
        H ext ex ed td le errSlot m →
      (∀ (res : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
          (errOut : BitVec 32) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdPlainAlignRunMem rt envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI rest F_out
          H' ext' ex ed td' le errOut m' →
        (res ≠ 0#32 → ∀ us, us.length = lps.length → okVal us →
          ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) []
              t' s' (.sort u')) →
        Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envPtr, 1#32, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  have hB_cb : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := by
    have hEq : tcMemSafeDagConst 0 * (128 + 1) = 26 * 129 := by decide
    rwa [hEq]
  have hAd := v2AdPlain_4adapters_Γ1b_unsync (rt := rt) (envRaw := envPtr) (stRaw := stRaw)
    (ctxRaw := ctxRaw) (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE)
    (pAI := pAI) (F_out := F_out) api ro Ψ_tc Ψ1b hnd hB_cb
  exact
    ⟨pl_adCheck_bridge deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hB
        (fun h => hΨAd.1 _ _ _ _ h)
        (fun he hRe hlp hRlp hRun hQ => hΨAd.1 _ _ _ _ (hAd.1 he hRe hlp hRlp hRun hQ))
        hUses hmE hNonEmpty hTriad hEnterInv hExitInv,
     pl_adEnsureSort_bridge deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hB
        (fun h => hΨAd.2.1 _ _ _ _ h)
        (fun hse hRse hoe hRun hQ => hΨAd.2.1 _ _ _ _ (hAd.2.1 hse hRse hoe hRun hQ))
        hmE hNonEmpty hTriad hEnterInv hExitInv,
     pl_adIsProp_bridge deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hB
        (fun h => hΨAd.2.2.1 _ _ _ _ h)
        (fun hty hRty hRun hQ => hΨAd.2.2.1 _ _ _ _ (hAd.2.2.1 hty hRty hRun hQ))
        hmE hTriad hEnterInv hExitInv,
     pl_adIsDefEq_bridge deps api hL2Sub Ψ_tc Ψ1b ro Ψ_ad hΨm hΨA hΨtcM hΨ1bLe hB
        (fun h => hΨAd.2.2.2 _ _ _ _ h)
        (fun ht hRt hs hRs hRun hQ => hΨAd.2.2.2 _ _ _ _ (hAd.2.2.2 ht hRt hs hRs hRun hQ))
        hmE hTriad hEnterInv hExitInv⟩

end

#assert_std3 sfV2Plain_nonIndTcBridge_discharged

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgePlain
