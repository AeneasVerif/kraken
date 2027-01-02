/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksPack
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksAlign
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksCtx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 12b:
  Zero-`hStore` Arbitrary-Circuit `lk_env_add_decl` (`.thmDecl`)
  (`SingleFile/UnivV2ArbCircuitDeclHooksStep`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Discharges **`hStore` completely** (`lean__env_store_const` → `lk_env_add_const` +
`lk_env_update_clean_single` → `SfEnvLiveCore rt H4 envRaw lkenv'`) inside real compiled
`foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` on
`akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm claimRet` (for
ARBITRARY `thmNm`, ARBITRARY `claimRet : Nat`!) by conjoining Track A (`v2AdAlignRunMem` +
`kfSafe_ad4_align_pin`) and Track B (`AkfCtxPreInv` + MR 228's arbitrary-circuit LIVE Kissat
`bv_solve_bytes_buf` HIT at unrestricted `kf = 128`) at `lean__check_constant_val`,
`lean__add_decl_tc_is_prop`, and `lean__check_val_has_type` via `v2ObsEnvConj Γ17`:
- **ZERO `hStore`, ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `hJitExec`, ZERO `hTc4`,
  ZERO `hmE` (discharged via `tcCastMeta_of_wfStd3CastB`!)**!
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
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksStep leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksStep

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono lkCps lkExpVoidCps lkExpValCps)
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL1Check FullWpL2Api FullWpL3Plain
open NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaDriverWpBase (sfScratchOwn)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (sfModeVRootsBag)
open UnivAddDeclOwned (SfEnvLiveCore SfEnvLiveCoreAt sfOpsDenEnvFramedWf KeepMetaOnFrame)
open UnivAddDeclIndWpBase (SfScratchOwned)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeTcInv_preserve lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeAddDeclBase (lkCheckNameLocalSpec lkTcIsDefEqExtSpec)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcTotalTermBase (MsStep msStep_weaken_add1 RcReachMs liveExprIn_msStep)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (WFStd3CastB)
open UnivTcFullCicCastEnv (TrEnvCastB tcCastMeta_of_wfStd3CastB)
open UnivArenaSnapWpBase (sfEnvStoreConstLocalSpec sfEnvAddConstLocalSpec
  sfEnvAddConstLocalSpec_mono)
open UnivArenaSnapWpCleanCore (sfEnvUpdateCleanSingleGenSpec sfEnvUpdateCleanSingleGenSpec_mono)
open UnivV2PinDynSem (lkSfEnvPassesPins)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2ExprCheckStructSpec v2TcCacheBufs)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignEnvInv_mono v2AlignTcInv)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem v2LeanCheckConstantValSpec
  v2LeanCheckValHasTypeSpec v2TcExprCallSpec)
open UnivV2LoopAlignDriverLoopStepBase (dl_envPin dl_tc_cacheBufs_mem dl_tc_mem_base
  dl_env_mem_base dl_cell64_base)
open UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvAll v2ObsCodeSpecMono v2ObsCodeSpecAll)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local)
open UnivV2QuotAndNonIndSoundPlainAddDecl (sfV2Plain_lkCheckNameSpec_of_align)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_objTag v2NonInd_liveCtor_fieldGet
  v2NonInd_liveCtor_ctorGet0 v2NonInd_checkDupUnivParams_nodup v2NonInd_checkNoMf
  v2NonInd_checkNoLb_lc)
open UnivV2NonIndTcBridgeStore (v2NonInd_storeConst0_walk_wf)
open UnivV2GfNonIndCloseWalk
open UnivV2KissatMvNonIndQuotCheck (qi_envMatches)
open UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open UnivV2KissatSoundCb (SfV2KissatSoundExtInv)
open UnivV2LiveKissatHitDefEqBase (khd_extInv_mono khd_extInv_framed)
open UnivV2LiveKissatFileBase (KfEqEnvOk)
open UnivV2LiveKissatDeclHooksSafe
open UnivV2LiveKissatDeclHooksSafeAd4 (kfMvBlkHookInv)
open UnivV2LiveKissatDeclHooksAlign (kfSafe_ad4_align_pin)
open UnivV2LiveKissatDeclHooksCtx (KfCtxGenPreInv kfCtx_dlEnvPin_to_probeWf)
open UnivV2LiveKissatDeclHooksStepBase (kfs_ctx_msStep_trans kfs_ctx_msStep_trans_add1
  kfs_ctx_rcReachMs_step kfs_ctx_liveHeapInv kfs_ctx_dec_gen kfs_ctx_opsUpdErr
  kfs_lean_add_thm_split_wp kfsPreThmFns kfs_preThm_bundle)
open UnivV2ArbCircuitKissatPin
open UnivV2ArbCircuitKissatBase
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCache (akf_cacheInv_mono_on)
open UnivV2ArbCircuitDeclHooksCtx
open UnivV2ArbCircuitDeclHooksPack
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. Track A (`v2AdAlignRunMem`) Walkers for `check_constant_val` & `check_val_has_type` -/

private theorem kfs_run_extFramed
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {mH : Mem 64}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF)) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hq mx hmx
  have hL : ∀ {P Q : Mem 64 → Prop}, (P ⋆ Q) mx → (∀ m1, P m1 → q ∈ m1) → q ∈ mx := fun h hp => by
    obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp h
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hp m1 h1)
  rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hT | hH | rfl | rfl | hOut
  · exact hL (by fperm hmx : (td.mem (H, ext) q rt 0#64 envRaw ⋆ _) mx) fun _ h => dl_tc_mem_base h
  · exact hL (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx) fun _ h => dl_env_mem_base h
  · exact hL (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx) fun _ h =>
      UnivV2GrandFusionAlignBase.gfa_env_es_mem hne h
  · exact hL (by fperm hmx : (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) mx) fun _ h =>
      dl_tc_cacheBufs_mem hTc hT h
  · exact hL (by fperm hmx : (Eq mH ⋆ _) mx) fun _ he => he ▸ hH
  · exact hL (by unfold lkSfCtxMem at hmx; fperm hmx : (cell64 q stRaw ⋆ _) mx) fun _ hc =>
      dl_cell64_base hc
  · exact hL (by unfold lkAddDeclTcOpsMem at hmx; fperm hmx : (cell64 q pChk ⋆ _) mx) fun _ hc =>
      dl_cell64_base hc
  · exact hL (by fperm hmx : (F_out ⋆ _) mx) hOut

private theorem kfs_run_dec_ext
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI r : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {rest : Bag} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q : Post [i32]}
    (hHkM : ∀ {HA HB extA hB mH}, LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv (bagAdd (bagSingle r) rest) F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext ex hBag ed td le errSlot m' → Q (rc, ()) m') :
    lkCps lkDecExtCoreSpec (rt, r, ()) Q m := by
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hHk, hSp, hm⟩
  let R_bag := bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))
  have hInv1 : v2HeapInv H (rcAdd1 R_bag r) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [rcAdd1, R_bag, bagAdd, bagSingle]
      by_cases h : q = r <;> simp [h] <;> omega) hInv
  have hFr := kfs_run_extFramed (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
    (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hTc.1 hSp
  refine lkAlgLe_dec hFr hInv1.1 (by fperm hm) fun rc H' m' hle hsub hAlg' hm' => ?_
  have hB' : UnivMpzBoundLeBase.LkHeapMpzBoundWfOnReach H' (rcSupp R_bag) := by
    refine ⟨hAlg'.2.2.2.2.1, fun p o a s d ls c hr hp hpay => ?_⟩
    obtain ⟨o0, h0, heqP⟩ := hsub p o hp
    have hBack : ∀ q, HeapReach H' (rcSupp R_bag) q → HeapReach H (rcSupp R_bag) q := by
      intro q hq; induction hq with
      | root hrt => exact TwoZoneReach.root hrt
      | step _ hedge ih =>
        refine TwoZoneReach.step ih ?_
        rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
          ⟨es, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
        · obtain ⟨ox0, hox0, heqPx⟩ := hsub _ ox hox
          obtain ⟨ox', hox', _, ht', hot', _⟩ := hle _ ox0 ih hox0
          rw [hox] at hox'; cases hox'
          exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨ox0, hox0, ht' ▸ ht, hot' ▸ hot,
            heqPx.symm.trans hpx⟩⟩, hmem⟩
        · cases hpe
        · obtain ⟨ox0, hox0, heqPx⟩ := hsub _ ox hox
          obtain ⟨ox', hox', _, ht', _, _⟩ := hle _ ox0 ih hox0
          rw [hox] at hox'; cases hox'
          exact Or.inr ⟨es, ⟨hx0, hns, Or.inl ⟨ox0, ac, hox0, ht' ▸ ht,
            heqPx.symm.trans hpx⟩⟩, hmem⟩
        · cases hpe
    exact hInv1.2.2 p o0 a s d ls c
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, rcAdd1] at hq ⊢; omega)
        (hBack p hr)) h0 (heqP.symm.trans hpay)
  have hI' : v2HeapInv H' R_bag := ⟨hAlg', hB'⟩
  have hleE : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_bag, bagAdd] at *; omega
  have hleH : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_bag, bagAdd] at *; omega
  have hEnv' : v2AlignEnvInv (H', ext) envRaw ed :=
    v2AlignEnvInv_mono hEnv hI'.1.1 (hleE.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hTc' : v2AlignTcInv (H', ext) stRaw envRaw td :=
    ⟨sfSafeTcInv_preserve hTc.1 (lkDecodePreservesOn_of_heapLeOn
       (hle.anti fun _ => heapReach_mono_roots fun q hq => by
         dsimp only [rcSupp, R_bag, bagAdd] at *; omega) (fun _ _ h _ => False.elim h)), hTc.2⟩
  have hm'1 := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
    (fun _ hx => UnivAddIndTotalSafeBase.lkDecodeTcStateData_preserve_on
      (stA := (H, ext)) (stB := (H', ext)) hx fun _ _ _ _ h => h) (by fperm hm')
  have hm'2 := sep_mono (P := ed.mem (H, ext) envRaw)
    (fun _ hx => UnivAddIndTotalSafeBase.lkDecodeEnvData_preserve_on
      (stA := (H, ext)) (stB := (H', ext)) hx fun _ _ _ _ h => h) (by fperm hm'1)
  exact hQ rc H' m' hleE ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv', hTc', hI', mH,
    hHkM hleH hHk, hSp, by fperm hm'2⟩

private theorem kfs_run_exprStruct
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI e : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {rest : Bag} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32}
    {eV : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (he : LiveExprIn H e eV) (hRe : HeapReach H (fun q => 0 < rest q) e)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (rc : BitVec 32) (m1 : Mem 64),
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
        F_out H ext ex hBag ed td le errSlot m1 → Q (rc, ()) m1) :
    v2ExprCheckStructSpec (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, hm⟩
  have hFr := kfs_run_extFramed (rt := rt) (hooks := hooks) (pChk := pChk) (pES := pES)
    (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hT.1 hSp
  exact ⟨H, ext, bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))), eV, _, hI, he,
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRe, hFr, by fperm hm,
    fun rc m1 hm1 => hQ rc m1 ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, by fperm hm1⟩⟩

private theorem kfs_le_trans_add1 {H0 H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    {r : BitVec 64}
    (h1 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H1)
    (h2 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle r) rest)))) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H2 :=
  gfNi_le_trans h1 (h2.anti fun _ => heapReach_mono_roots fun q hq => by
    dsimp only [rcSupp, bagAdd] at hq ⊢; omega)

private theorem kfs_trackA_checkCval (Ψ_ad : CodeSpecEnv)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {cv : LkConstantVal} {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [.bool, i32]}
    (hHkM : ∀ {HA HB extA hB mH}, LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ H' ext' ex' hBag' (ed' : LkDecodeEnvData) td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      Q (true, 0#32, ()) m') :
    v2LeanCheckConstantValSpec Ψ_ad (rt, 0#64, envRaw, cvalPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩; rcases hcv with ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H2 (fun q => 0 < rest q) np0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H2 (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [v2LeanCheckConstantValSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pES, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_
  refine v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_
  refine v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_
  have hChkNm : lkCheckNameLocalSpec (0#64, envRaw, np0, ()) m (fun (e1, ()) m1 => m1 = m)
      (fun _ _ _ _ => False) := by
    obtain ⟨mH0, _, _, hmRun0⟩ := hRun.2.2.2.2.2.2.2
    have hUp0 : envRaw ≠ 0#64 → ∃ R0, (cell64 (envRaw + 48#64) 0#64 ⋆ R0) m := fun _ =>
      ed.upEnv_zero (st := (H2, ext))
        (R := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
          td.mem (H2, ext) stRaw rt 0#64 envRaw ⋆ Eq mH0 ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)
        (by fperm hmRun0)
    exact ad_checkName_to_local hUp0 (sfV2Plain_lkCheckNameSpec_of_align
      (Q := fun (e1, ()) m1 => m1 = m) hRun.2.2.2.2.1.1 hnm
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRnp)
      (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hRun.2.2.2.2.2.2.1)
      (by fperm hmRun0) fun _ => rfl)
  refine Env.QuotProofs.lkCps_mono UnivDeclStepTotalSafeAddDeclBase.lkCheckNameLocalSpec_mono
    hChkNm fun ⟨e1, ⟨⟩⟩ m0 hm0 => ?_; rw [hm0]
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he1 : e1 ≠ 0#32; · rw [ite_eq_left he1]; simp only [↓reduceIte]; exact hErr e1 m he1
  rw [ite_eq_right he1]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.2.1 hinv0
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 _ => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he2 : e2 ≠ 0#32; · rw [ite_eq_left he2]; simp only [↓reduceIte]; exact hErr e2 m he2
  rw [ite_eq_right he2]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine kfs_run_exprStruct hty hRtp hRun fun e0s m1 hRun1 => ?_
  have hinv1 := gfNi_run_liveHeapInv hRun1
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he0s : e0s ≠ 0#32
  · rw [ite_eq_left he0s]; simp only [↓reduceIte]; exact hErr e0s m1 he0s
  rw [ite_eq_right he0s]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine v2NonInd_checkNoMf hinv1 hty fun e0 => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he0 : e0 ≠ 0#32; · rw [ite_eq_left he0]; simp only [↓reduceIte]; exact hErr e0 m1 he0
  rw [ite_eq_right he0]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine v2NonInd_checkNoLb_lc hinv1 hty fun e1b _ => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he1b : e1b ≠ 0#32
  · rw [ite_eq_left he1b]; simp only [↓reduceIte]; exact hErr e1b m1 he1b
  rw [ite_eq_right he1b]; simp only [Bool.true_eq_false, ↓reduceIte]
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  dsimp only [lkExpValCps, lkCps, v2TcExprCallSpec]
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  refine ⟨_, hSafeChk hty hRtp hlps hRlp hRun1w
    (QA := fun (tyOfTy, ()) m2 => ∃ H1 ext1 ex1 hBag1 ed1 td1 err1,
      (ed1.bag = ed.bag ∧ ed1.es = ed.es ∧ ed1.slots = ed.slots ∧ ed1.tl = ed.tl ∧
       ed1.ver = ed.ver ∧ (ed1.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H1 ∧
      (tyOfTy ≠ 0#64 → ∃ rE, LiveExprIn H1 tyOfTy rE) ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if tyOfTy = 0#64 then rest else bagAdd (bagSingle tyOfTy) rest) F_out H1 ext1 ex1 hBag1
        ed1 td1 0#32 err1 m2)
    (fun r H1 ext1 ex1 hBag1 ed1 td1 err1 m2 a b c d => ⟨H1, ext1, ex1, hBag1, ed1, td1, err1,
      a, b, c, d⟩),
    fun tyOfTy m2 ⟨H1, ext1, ex1, hBag1, ed1, td1, err1, hEd1, hle1, hRes1, hRun2⟩ => ?_⟩
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32; · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      exact kfs_run_dec_ext hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2; obtain ⟨rE, hrE⟩ := hRes1 htNe
  have hRtyOf : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tyOfTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  refine ⟨_, hSafeES hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w
    (QA := fun (sRes, ()) m3 => ∃ H3 ext3 ex3 hBag3 ed3 td3 err3,
      (ed3.bag = ed1.bag ∧ ed3.es = ed1.es ∧ ed3.slots = ed1.slots ∧ ed3.tl = ed1.tl ∧
       ed3.ver = ed1.ver ∧ (ed3.qi &&& 1#32) = (ed1.qi &&& 1#32)) ∧
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed1.bag (bagAdd (bagSingle tyOfTy) rest)))) H1 H3 ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if sRes = 0#64 then bagAdd (bagSingle tyOfTy) rest
         else bagAdd (bagSingle sRes) (bagAdd (bagSingle tyOfTy) rest))
        F_out H3 ext3 ex3 hBag3 ed3 td3 0#32 err3 m3)
    (fun r H3 ext3 ex3 hBag3 ed3 td3 err3 m3 a b _ d => ⟨H3, ext3, ex3, hBag3, ed3, td3, err3,
      a, b, d⟩),
    fun sRes m3 ⟨H3, ext3, ex3, hBag3, ed3, td3, err3, hEd3, hle3, hRun3⟩ => ?_⟩
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H3 :=
    kfs_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases hb2 : err3 ≠ 0#32 ∨ sRes = 0#64
  · rw [ite_eq_left hb2]
    have hecNe : (if err3 ≠ 0#32 then err3 else 7#32) ≠ 0#32 := by
      by_cases he : err3 ≠ 0#32; · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hs0 : sRes ≠ 0#64
    · rw [ite_eq_left hs0]; rw [ite_eq_right hs0] at hRun3
      refine kfs_run_dec_ext hHkM hRun3 fun _ _ m4 _ hRun4 => ?_
      exact kfs_run_dec_ext hHkM hRun4 fun _ _ m5 _ _ => hErr _ m5 hecNe
    · rw [ite_eq_right hs0]
      have hsE : sRes = 0#64 := Classical.not_not.mp hs0; rw [ite_eq_left hsE] at hRun3
      exact kfs_run_dec_ext hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]
  have hsNe : sRes ≠ 0#64 := fun h => hb2 (Or.inr h); rw [ite_eq_right hsNe] at hRun3
  refine kfs_run_dec_ext hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  refine kfs_run_dec_ext hHkM hRun4 fun _ H5 m5 hle45 hRun5 => ?_
  have hle05 := gfNi_le_trans (kfs_le_trans_add1 hle03 (hEd13.1 ▸ hle34)) (hEd13.1 ▸ hle45)
  exact hOk H5 ext3 ex3 hBag3 ed3 td3 err3 m5 hEd13 hle05 hRun5

private theorem kfs_trackA_checkValHasType (Ψ_ad : CodeSpecEnv)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {cv : LkConstantVal} {valE : LkExpr} {H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hHkM : ∀ {HA HB extA hB mH}, LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlotA : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlotA mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlotA : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlotA mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64)
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ H' ext' ex' hBag' (ed' : LkDecodeEnvData) td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      Q (true, 0#32, ()) m') :
    v2LeanCheckValHasTypeSpec Ψ_ad (rt, envRaw, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩; rcases hcv with ⟨np0, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  dsimp only [v2LeanCheckValHasTypeSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine kfs_run_exprStruct hval hRval hRun fun e0s m1 hRun1 => ?_
  have hinv1 := gfNi_run_liveHeapInv hRun1
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he0s : e0s ≠ 0#32
  · rw [ite_eq_left he0s]; simp only [↓reduceIte]; exact hErr e0s m1 he0s
  rw [ite_eq_right he0s]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine v2NonInd_checkNoMf hinv1 hval fun e0 => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he0 : e0 ≠ 0#32; · rw [ite_eq_left he0]; simp only [↓reduceIte]; exact hErr e0 m1 he0
  rw [ite_eq_right he0]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine v2NonInd_checkNoLb_lc hinv1 hval fun e1b _ => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he1b : e1b ≠ 0#32
  · rw [ite_eq_left he1b]; simp only [↓reduceIte]; exact hErr e1b m1 he1b
  rw [ite_eq_right he1b]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_
  refine v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  dsimp only [lkExpValCps, lkCps, v2TcExprCallSpec]
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  refine ⟨_, hSafeChk hval hRval hlps hRlp hRun1w
    (QA := fun (valTy, ()) m2 => ∃ H1 ext1 ex1 hBag1 ed1 td1 err1,
      (ed1.bag = ed.bag ∧ ed1.es = ed.es ∧ ed1.slots = ed.slots ∧ ed1.tl = ed.tl ∧
       ed1.ver = ed.ver ∧ (ed1.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H1 ∧
      (valTy ≠ 0#64 → ∃ rE, LiveExprIn H1 valTy rE) ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if valTy = 0#64 then rest else bagAdd (bagSingle valTy) rest) F_out H1 ext1 ex1 hBag1
        ed1 td1 0#32 err1 m2)
    (fun r H1 ext1 ex1 hBag1 ed1 td1 err1 m2 a b c d => ⟨H1, ext1, ex1, hBag1, ed1, td1, err1,
      a, b, c, d⟩),
    fun valTy m2 ⟨H1, ext1, ex1, hBag1, ed1, td1, err1, hEd1, hle1, hRes1, hRun2⟩ => ?_⟩
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32; · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      exact kfs_run_dec_ext hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2; obtain ⟨rE, hrE⟩ := hRes1 hvNe
  have hRvalTy : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  dsimp only [lkExpBoolCps, lkCps, lkTcIsDefEqExtSpec]
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  refine ⟨_, hSafeDE hrE hRvalTy hty1 hRtp1 hRun2w
    (QA := fun (deqRes, ()) m3 => ∃ H3 ext3 ex3 hBag3 ed3 td3 err3,
      (ed3.bag = ed1.bag ∧ ed3.es = ed1.es ∧ ed3.slots = ed1.slots ∧ ed3.tl = ed1.tl ∧
       ed3.ver = ed1.ver ∧ (ed3.qi &&& 1#32) = (ed1.qi &&& 1#32)) ∧
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed1.bag (bagAdd (bagSingle valTy) rest)))) H1 H3 ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (bagAdd (bagSingle valTy) rest) F_out H3 ext3 ex3 hBag3 ed3 td3 0#32 err3 m3)
    (fun r H3 ext3 ex3 hBag3 ed3 td3 err3 m3 a b d => ⟨H3, ext3, ex3, hBag3, ed3, td3, err3,
      a, b, d⟩),
    fun deqRes m3 ⟨H3, ext3, ex3, hBag3, ed3, td3, err3, hEd3, hle3, hRun3⟩ => ?_⟩
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 := kfs_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases herr3 : err3 ≠ 0#32
  · rw [ite_eq_left herr3]; simp only [↓reduceIte]
    exact kfs_run_dec_ext hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 herr3
  rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine kfs_run_dec_ext hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  have hle04 := gfNi_le_trans hle03 (hEd13.1 ▸ hle34)
  by_cases hne0 : deqRes ≠ 0#32
  · rw [decide_eq_true hne0]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk H4 ext3 ex3 hBag3 ed3 td3 err3 m4 hEd13 hle04 hRun4
  · rw [decide_eq_false hne0]; simp only [↓reduceIte]; exact hErr 3#32 m4 (by decide)

/-! ## 2. Track B (`AkfCtxPreInv`) Walkers for `check_constant_val` & `check_val_has_type` -/

private theorem kfs_trackB_checkCval
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hΨtcM : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB26 : minFloor + 26 * stepCost ≤ maxB)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat} {bud env oc lkenv}
    {rt envP envVer stRaw ctxRaw opsRaw hooks mrd fuel cvP nmP lpP tyP : BitVec 64}
    {pChk pES pIP pDE pAI : BitVec 64} {le pad oldErr : BitVec 32}
    {R_env : BitVec 64 → Nat} {rawBase rawOuter : AllocMap} {envPin : Mem 64 → Prop}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag} {F_outer F_rest : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {thmNm : LkName} {claimRet : Nat}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hOpsNe : opsRaw ≠ 0#64) (hOps48 : opsRaw + 48#64 ≠ 0#64) (hlp1 : lpP = 1#64)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat →
        UnivAddDeclOwned.LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hPre : AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc rt
      envP envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64)
      le pad oldErr lkenv R_env rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) m)
    (hcCv : LkTwoZoneCtor H LkPersistMap.empty cvP 0 [nmP, lpP, tyP] [])
    (hnmL : LiveNameIn H nmP thmNm)
    (htyL : LiveExprIn H tyP ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      claimRet))) (hRty : RcReachMs R_env R H tyP)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ H' m', MsStep R_env R H H' → lkenv.find? thmNm = none →
      AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc rt envP
        envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64)
        le pad 0#32 lkenv R_env rawBase envPin
        (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
        H' R A
        (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) m' →
      Q (true, 0#32, ()) m') :
    v2LeanCheckConstantValSpec Ψ_ad (rt, 0#64, envP, cvP, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  let extInv := SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
    nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  let F_ops : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  dsimp only [v2LeanCheckConstantValSpec]
  rw [ite_eq_right (not_or.mpr ⟨hPre.2.2.1, not_or.mpr ⟨hPre.2.2.2.1,
    not_or.mpr ⟨hcCv.1, by rw [hcCv.2.1]; decide⟩⟩⟩), ite_eq_right hOpsNe]
  obtain ⟨Ro0, hmo0, _⟩ := kfs_ctx_opsUpdErr (err1 := oldErr) hOps48 hPre
  refine ⟨pChk, pES, _, by fperm hmo0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  obtain ⟨H_real0, hinv0, _, _, _, hCtor0⟩ := kfs_ctx_liveHeapInv hPre
  obtain ⟨_, _, _, _, _, hmCv0⟩ := liveCtor_sep hinv0 (hCtor0 _ _ _ _ hcCv)
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmCv0
  dsimp only [lkCps, lkFieldGetSpec]
  refine ⟨nmP, _, by fperm hmCv0, ?_⟩
  refine ⟨lpP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 1 * 8) = cvP + 8#64 + 8 by rw [BitVec.add_assoc]; rfl]
    fperm hmCv0, ?_⟩
  refine ⟨tyP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 2 * 8) = cvP + 8#64 + 8 + 8 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    fperm hmCv0, ?_⟩
  refine akfs_ctx_checkName_thm_ok hEnvProbe hPre hnmL fun e1 hNotFoundFn => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he1 : e1 ≠ 0#32; · rw [ite_eq_left he1]; simp only [↓reduceIte]; exact hErr e1 m he1
  have he10 : e1 = 0#32 := Decidable.of_not_not he1; subst he10
  rw [ite_eq_right (by decide)]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hNotFound := hNotFoundFn rfl
  dsimp only [lkCps, lkCheckDupUnivParamsSpec]
  rw [ite_eq_right (by rw [hlp1]; decide)]
  refine ⟨[], by rw [hlp1]; rfl, ?_⟩
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  rw [ite_eq_right (by decide)]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine akfs_ctx_exprStruct_ok hExtF hPre htyL hRty fun e0s m0a hPre0a => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he0s : e0s ≠ 0#32
  · rw [ite_eq_left he0s]; simp only [↓reduceIte]; exact hErr e0s m0a he0s
  rw [ite_eq_right he0s]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine akfs_ctx_noMVarFVar_ok hPre0a htyL fun e3 => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he3 : e3 ≠ 0#32; · rw [ite_eq_left he3]; simp only [↓reduceIte]; exact hErr e3 m0a he3
  rw [ite_eq_right he3]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine akfs_ctx_noLooseBVars_ok hPre0a htyL fun e4 => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he4 : e4 ≠ 0#32; · rw [ite_eq_left he4]; simp only [↓reduceIte]; exact hErr e4 m0a he4
  rw [ite_eq_right he4]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- **CALL 1 (`lk_sf_v2_ad_check(ty, [])`)**
  dsimp only [lkExpValCps, lkCps, v2TcExprCallSpec]
  obtain ⟨Rop1, hmop1, hUpd1⟩ := kfs_ctx_opsUpdErr (err1 := 0#32) hOps48 hPre0a
  refine ⟨pChk, ctxRaw, oldErr, _, by rw [BitVec.add_zero]; fperm hmop1, fun mw1 hmw1 => ?_⟩
  have hPre0z := hUpd1 mw1 (by rw [BitVec.add_zero] at hmw1; fperm hmw1)
  have hlp0 : LiveLpsIn H lpP [] := by rw [hlp1]; rfl
  let Q1 : Post [i64] := fun (r, ()) m1 => ∃ err1 H1, MsStep R_env R H H1 ∧
    (r = 0#64 → KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel
      (opsRaw + 48#64) le pad err1 lkenv R_env rawBase envPin extInv H1 R A F_ops m1) ∧
    (r ≠ 0#64 → LiveExprIn H1 r (.sort .zero) ∧
      AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc rt envP
        envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64) le pad
        err1 lkenv R_env rawBase envPin extInv H1 (rcAdd1 R r) A F_ops m1)
  refine ⟨Q1, hΨAd (Or.inl ⟨rfl, rfl⟩)
    (akfCtx_adCheck_thmType_ok api ro hΨtcM hΨLe hB26 hHooksNe hCb0 hPins hRecs hEqEnv hPre0z
      htyL hRty hlp0 fun r err1 H1 m1 hMs1 hT1 hF1 => ⟨err1, H1, hMs1, hF1, hT1⟩),
    fun sortE m1 ⟨err1, H1, hMs1, hF1, hT1⟩ => ?_⟩
  by_cases hs0 : sortE = 0#64
  · subst hs0
    obtain ⟨Ro1, hmo1, _⟩ := kfs_ctx_opsUpdErr (err1 := err1) hOps48 (hF1 rfl)
    refine ⟨err1, _, by fperm hmo1, ?_⟩
    rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)]; simp only [↓reduceIte]
    exact hErr _ m1 (by by_cases he : err1 ≠ 0#32 <;> simp [he])
  obtain ⟨hSortL, hPre1⟩ := hT1 hs0
  obtain ⟨Ro1, hmo1, _⟩ := kfs_ctx_opsUpdErr (err1 := err1) hOps48 hPre1
  refine ⟨err1, _, by fperm hmo1, ?_⟩
  by_cases herr1 : err1 ≠ 0#32
  · rw [ite_eq_left (Or.inl herr1), ite_eq_left hs0]
    exact kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF
      (fun h1 h2 h3 h4 h5 => akf_cacheInv_mono_on h1 h2 h3 h4 h5) hPre1 fun _ m1' _ _ _ => by
        simp only [↓reduceIte]; exact hErr _ m1' (by rw [ite_eq_left herr1]; exact herr1)
  have herr10 : err1 = 0#32 := Decidable.of_not_not herr1; subst herr10
  rw [ite_eq_right (by simp [hs0])]; simp only [Bool.true_eq_false, ↓reduceIte]
  -- **CALL 2 (`lk_sf_v2_ad_ensure_sort(sortE, ty)`)**
  have hRs1 : RcReachMs R_env (rcAdd1 R sortE) H1 sortE :=
    TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
  obtain ⟨Rop2, hmop2, hUpd2⟩ := kfs_ctx_opsUpdErr (err1 := 0#32) hOps48 hPre1
  refine ⟨pES, ctxRaw, 0#32, _, by fperm hmop2, fun mw2 hmw2 => ?_⟩
  have hPre1z := hUpd2 mw2 (by fperm hmw2)
  let Q2 : Post [i64] := fun (ens, ()) m2 => ∃ err2 H2, MsStep R_env (rcAdd1 R sortE) H1 H2 ∧
    (ens = 0#64 → KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel
      (opsRaw + 48#64) le pad err2 lkenv R_env rawBase envPin extInv H2
        (rcAdd1 R sortE) A F_ops m2) ∧
    (ens ≠ 0#64 → ens = sortE ∧ LiveExprIn H2 ens (.sort .zero) ∧
      AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc rt envP
        envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64) le pad
        err2 lkenv R_env rawBase envPin extInv H2 (rcAdd1 (rcAdd1 R sortE) ens) A F_ops m2)
  refine ⟨Q2, hΨAd (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (akfCtx_adEnsureSort_prop_ok (extInv := extInv) api ro hΨtcM hΨLe (by omega) hExtM hExtF hPre1z
      hSortL hRs1 fun ens err2 H2 m2 hMs2 hT2 hF2 => ⟨err2, H2, hMs2, hF2, hT2⟩),
    fun ens m2 ⟨err2, H2, hMs2, hF2, hT2⟩ => ?_⟩
  by_cases he2 : ens = 0#64
  · subst he2
    obtain ⟨Ro2, hmo2, _⟩ := kfs_ctx_opsUpdErr (err1 := err2) hOps48 (hF2 rfl)
    refine ⟨err2, _, by fperm hmo2, ?_⟩
    rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)]
    exact kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF (fun _ _ _ _ _ => trivial) (hF2 rfl)
      fun _ m2' _ _ _ => hErr _ m2' (by by_cases he : err2 ≠ 0#32 <;> simp [he])
  obtain ⟨_, _, hPre2⟩ := hT2 he2
  obtain ⟨Ro2, hmo2, _⟩ := kfs_ctx_opsUpdErr (err1 := err2) hOps48 hPre2
  refine ⟨err2, _, by fperm hmo2, ?_⟩
  by_cases herr2 : err2 ≠ 0#32
  · rw [ite_eq_left (Or.inl herr2), ite_eq_left he2]
    refine kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF
      (fun h1 h2 h3 h4 h5 => akf_cacheInv_mono_on h1 h2 h3 h4 h5) hPre2 fun _ m2a _ hPre2a _ => ?_
    exact kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF
      (fun h1 h2 h3 h4 h5 => akf_cacheInv_mono_on h1 h2 h3 h4 h5) hPre2a fun _ m2b _ _ _ =>
        hErr _ m2b (by rw [ite_eq_left herr2]; exact herr2)
  have herr20 : err2 = 0#32 := Decidable.of_not_not herr2; subst herr20
  rw [ite_eq_right (by simp [he2])]
  refine kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF
    (fun h1 h2 h3 h4 h5 => akf_cacheInv_mono_on h1 h2 h3 h4 h5) hPre2 fun H3 m3 hMs3 hPre3 _ => ?_
  refine kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF
    (fun h1 h2 h3 h4 h5 => akf_cacheInv_mono_on h1 h2 h3 h4 h5) hPre3 fun H4 m4 hMs4 hPre4 _ => ?_
  have hMs14 : MsStep R_env R H1 H4 :=
    kfs_ctx_msStep_trans_add1 hPre1 (msStep_weaken_add1 (kfs_ctx_msStep_trans hPre1 hMs2 hMs3)) hMs4
  exact hOk H4 m4 (kfs_ctx_msStep_trans hPre hMs1 hMs14) hNotFound hPre4

private theorem kfs_trackB_checkValHasType
    {semL2 semL2P : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b)) (hΨtcM : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hB20 : minFloor + 20 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt envP envVer stRaw ctxRaw opsRaw hooks mrd fuel cvP nmP lpP tyP valP : BitVec 64}
    {pChk pES pIP pDE pAI : BitVec 64} {le pad : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase rawOuter : AllocMap} {envPin : Mem 64 → Prop}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag} {F_outer F_rest : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {claimRet : Nat}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : UnivTcFullCicBase.TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hOpsNe : opsRaw ≠ 0#64) (hOps48 : opsRaw + 48#64 ≠ 0#64) (hlp1 : lpP = 1#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, envPin mEnv →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat →
        UnivAddDeclOwned.LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hPre : AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc rt
      envP envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64)
      le pad 0#32 lkenv R_env rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A
      (cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest) m)
    (hcCv : LkTwoZoneCtor H LkPersistMap.empty cvP 0 [nmP, lpP, tyP] [])
    (htyL : LiveExprIn H tyP ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      claimRet))) (hRty : RcReachMs R_env R H tyP)
    (hvalL : LiveExprIn H valP (akfThmVal claimRet)) (hRval : RcReachMs R_env R H valP)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ m',
      IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap claimRet)) (.sort .zero) →
      Q (true, 0#32, ()) m') :
    v2LeanCheckValHasTypeSpec Ψ_ad (rt, envP, cvP, valP, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  let extInv := SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
    nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  let F_ops : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ F_rest
  have hExtM : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  dsimp only [v2LeanCheckValHasTypeSpec]
  rw [ite_eq_right (not_or.mpr ⟨hPre.2.2.1, not_or.mpr ⟨hPre.2.2.2.1,
    not_or.mpr ⟨hcCv.1, by rw [hcCv.2.1]; decide⟩⟩⟩), ite_eq_right hOpsNe]
  obtain ⟨Ro0, hmo0, _⟩ := kfs_ctx_opsUpdErr (err1 := 0#32) hOps48 hPre
  refine ⟨pChk, pDE, _, by fperm hmo0, ?_⟩
  by_cases hfn : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn]
  refine akfs_ctx_exprStruct_ok hExtF hPre hvalL hRval fun e1s m6a hPre6a => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he1s : e1s ≠ 0#32
  · rw [ite_eq_left he1s]; simp only [↓reduceIte]; exact hErr e1s m6a he1s
  rw [ite_eq_right he1s]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine akfs_ctx_noMVarFVar_ok hPre6a hvalL fun e1v => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he1v : e1v ≠ 0#32
  · rw [ite_eq_left he1v]; simp only [↓reduceIte]; exact hErr e1v m6a he1v
  rw [ite_eq_right he1v]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine akfs_ctx_noLooseBVars_ok hPre6a hvalL fun e2v => ?_
  dsimp only [lkExpVoidCps, lkCps, lkExpectOkRcSpec]
  by_cases he2v : e2v ≠ 0#32
  · rw [ite_eq_left he2v]; simp only [↓reduceIte]; exact hErr e2v m6a he2v
  rw [ite_eq_right he2v]; simp only [Bool.true_eq_false, ↓reduceIte]
  obtain ⟨H_real6, hinv6, _, _, _, hCtor6⟩ := kfs_ctx_liveHeapInv hPre6a
  obtain ⟨_, _, _, _, _, hmCv6⟩ := liveCtor_sep hinv6 (hCtor6 _ _ _ _ hcCv)
  rw [array64_cons, array64_cons, array64_cons, array64_nil] at hmCv6
  dsimp only [lkCps, lkFieldGetSpec]
  refine ⟨lpP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 1 * 8) = cvP + 8#64 + 8 by rw [BitVec.add_assoc]; rfl]
    fperm hmCv6, ?_⟩
  refine ⟨tyP, _, by
    rw [show cvP + BitVec.ofNat 64 (8 + 2 * 8) = cvP + 8#64 + 8 + 8 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    fperm hmCv6, ?_⟩
  -- **CALL 4 (`lk_sf_v2_ad_check(val, [])`)**
  dsimp only [lkExpValCps, lkCps, v2TcExprCallSpec]
  obtain ⟨Rop4, hmop4, hUpd4⟩ := kfs_ctx_opsUpdErr (err1 := 0#32) hOps48 hPre6a
  refine ⟨pChk, ctxRaw, 0#32, _, by rw [BitVec.add_zero]; fperm hmop4, fun mw4 hmw4 => ?_⟩
  have hPre6z := hUpd4 mw4 (by rw [BitVec.add_zero] at hmw4; fperm hmw4)
  have hlp0 : LiveLpsIn H lpP [] := by rw [hlp1]; rfl
  let Q4 : Post [i64] := fun (valTy, ()) m7 => ∃ err4 H6, MsStep R_env R H H6 ∧
    (valTy = 0#64 → KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel
      (opsRaw + 48#64) le pad err4 lkenv R_env rawBase envPin extInv H6 R A F_ops m7) ∧
    (valTy ≠ 0#64 → LiveExprIn H6 valTy (akfValTy claimRet) ∧
      AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc rt envP
        envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64) le pad
        err4 lkenv R_env rawBase envPin extInv H6 (rcAdd1 R valTy) A F_ops m7)
  refine ⟨Q4, hΨAd (Or.inl ⟨rfl, rfl⟩)
    (akfCtx_adCheck_thmVal_ok api ro hΨtcM hΨLe (by omega) hHooksNe hCb0 hPins hRecs hEqEnv
      hPre6z hvalL hRval hlp0 fun valTy err4 H6 m7 hMs6 hT6 hF6 => ⟨err4, H6, hMs6, hF6, hT6⟩),
    fun valTy m7 ⟨err4, H6, hMs6, hF6, hT6⟩ => ?_⟩
  by_cases hv0 : valTy = 0#64
  · subst hv0
    obtain ⟨Ro4, hmo4, _⟩ := kfs_ctx_opsUpdErr (err1 := err4) hOps48 (hF6 rfl)
    refine ⟨err4, _, by fperm hmo4, ?_⟩
    rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide)]; simp only [↓reduceIte]
    exact hErr _ m7 (by by_cases he : err4 ≠ 0#32 <;> simp [he])
  obtain ⟨hvtL, hPre7⟩ := hT6 hv0
  obtain ⟨Ro4, hmo4, _⟩ := kfs_ctx_opsUpdErr (err1 := err4) hOps48 hPre7
  refine ⟨err4, _, by fperm hmo4, ?_⟩
  by_cases herr4 : err4 ≠ 0#32
  · rw [ite_eq_left (Or.inl herr4), ite_eq_left hv0]
    exact kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF
      (fun h1 h2 h3 h4 h5 => akf_cacheInv_mono_on h1 h2 h3 h4 h5) hPre7 fun _ m7' _ _ _ => by
        simp only [↓reduceIte]; exact hErr _ m7' (by rw [ite_eq_left herr4]; exact herr4)
  have herr40 : err4 = 0#32 := Decidable.of_not_not herr4; subst herr40
  rw [ite_eq_right (by simp [hv0])]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hty6 : LiveExprIn H6 tyP ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
    pinWorkCap claimRet)) := liveExprIn_msStep hMs6 hRty htyL
  have hRty6 : RcReachMs R_env (rcAdd1 R valTy) H6 tyP :=
    UnivTcTotalTermBase.rcReachMs_add1 (kfs_ctx_rcReachMs_step hPre hMs6 hRty)
  have hRvt6 : RcReachMs R_env (rcAdd1 R valTy) H6 valTy :=
    TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
  -- **CALL 5 (`lk_sf_v2_ad_is_def_eq(valTy, ty)` — REAL LIVE KISSAT MODE-V HIT!!)**
  dsimp only [lkExpBoolCps, lkCps, lkTcIsDefEqExtSpec]
  obtain ⟨Rop5, hmop5, hUpd5⟩ := kfs_ctx_opsUpdErr (err1 := 0#32) hOps48 hPre7
  refine ⟨pDE, ctxRaw, 0#32, _, by fperm hmop5, fun mw5 hmw5 => ?_⟩
  have hPre7z := hUpd5 mw5 (by fperm hmw5)
  let Q5 : Post [i32] := fun (res, ()) m8 => ∃ err5 H7, MsStep R_env (rcAdd1 R valTy) H6 H7 ∧
    (res = 1#32 →
      IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
        (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap claimRet)) (.sort .zero) ∧
      AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc rt envP
        envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64) le pad
        err5 lkenv R_env rawBase (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins) extInv
        H7 (rcAdd1 R valTy) A F_ops m8) ∧
    (res ≠ 1#32 → res = 0#32 ∧
      KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel (opsRaw + 48#64)
        le pad err5 lkenv R_env rawBase (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins)
        extInv H7 (rcAdd1 R valTy) A F_ops m8)
  refine ⟨Q5, hΨAd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    (akfCtx_adIsDefEq_valTy_thmType_liveHit_ok (okV := fun _ => True) api apiP ro Ψ_in Ψ_tc Ψ1b
      hΨinM hΨtcM hΨLe hΨNb hCkM hDqM hB20 hFit hStub hTr hmE hBP hHooksNe hCb0
      hCbBind hEnvPin hEnvProbe hPinsEq hEvEq hPins hRecs hEqEnv hPre7z hvtL hty6 hRvt6 hRty6
      fun res err5 H7 m8 hMs7 hT7 hF7 => ⟨err5, H7, hMs7, hT7, hF7⟩),
    fun res m8 ⟨err5, H7, _, hT7, hF7⟩ => ?_⟩
  by_cases hr5 : res = 1#32
  · subst hr5; obtain ⟨hDefEq, hPre8⟩ := hT7 rfl
    obtain ⟨Ro5, hmo5, _⟩ := kfs_ctx_opsUpdErr (err1 := err5) hOps48 hPre8
    refine ⟨err5, _, by fperm hmo5, ?_⟩
    by_cases herr5 : err5 ≠ 0#32
    · rw [ite_eq_left herr5]; simp only [↓reduceIte]
      exact kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF
        (fun h1 h2 h3 h4 h5 => akf_cacheInv_mono_on h1 h2 h3 h4 h5) hPre8
        fun _ m8' _ _ _ => hErr err5 m8' herr5
    have herr50 : err5 = 0#32 := Decidable.of_not_not herr5; subst herr50
    rw [ite_eq_right (by decide)]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF
      (fun h1 h2 h3 h4 h5 => akf_cacheInv_mono_on h1 h2 h3 h4 h5) hPre8
      fun _ m9 _ _ _ => hOk m9 hDefEq
  · obtain ⟨hres0, hGen8⟩ := hF7 hr5; subst hres0
    obtain ⟨Ro5, hmo5, _⟩ := kfs_ctx_opsUpdErr (err1 := err5) hOps48 hGen8
    refine ⟨err5, _, by fperm hmo5, ?_⟩
    by_cases herr5 : err5 ≠ 0#32
    · rw [ite_eq_left herr5]; simp only [↓reduceIte]
      exact kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF (fun _ _ _ _ _ => trivial) hGen8
        fun _ m8' _ _ _ => hErr err5 m8' herr5
    · rw [ite_eq_right herr5]; simp only [Bool.true_eq_false, ↓reduceIte, ne_eq,
        not_true_eq_false, decide_false]
      exact kfs_ctx_dec_gen (extInv := extInv) hExtM hExtF (fun _ _ _ _ _ => trivial) hGen8
        fun _ m8' _ _ _ => hErr 3#32 m8' (by decide)

/-! ## 3. Zero-`hStore` Real Compiled `lk_env_add_decl` (`.thmDecl`) With LIVE Kissat HIT -/

private theorem kfs_lift_bud_to_castMeta {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet :
    Nat}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {cs : UnivTcCicEnvWpInv.SfTcCaches}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hCache : AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
      lkenv H cs) :
    ∃ budSubC budC : VBudget,
      TrEnvCastB (fun k => k ≤ 8) budSubC budC env oc lkenv ∧
      UnivTcFullCicBase.TcCastMeta (fun k => k ≤ 8) budC env oc lkenv ∧
      V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet
        budC env ∧
      KfEqEnvOk budC lkenv ∧
      AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap budC env oc lkenv H cs
        := by
  have hIB8 : UnivTcFullCicBase.InBoundWf (fun k => k ≤ 8) :=
    ⟨Nat.zero_le 8, by decide, fun hle hb => Nat.le_trans hle hb⟩
  obtain ⟨budSubC, budC, hBC, hBD, _, hwfC, hmEC⟩ :=
    tcCastMeta_of_wfStd3CastB (lkenv := lkenv) hIB8 hTr.wf_cast
  have hNat := hRecs.2.1; have hBa := hRecs.2.2.1; have hWp := hRecs.2.2.2.1
  have hWpC : UnivV2PinDynSem.VEnvHasNativeBinWpRec0 budC env
      (Spec.trStrLit "bv_solve_bytes_buf".toUTF8.data.toList)
      (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap := by
    obtain ⟨recU, recTy, recLs, hrl, hrc, hri, hrz, hro⟩ := hWp.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨hWp.1, hWp.2.1, hWp.2.2.1, hWp.2.2.2.1, hWp.2.2.2.2.1, hWp.2.2.2.2.2.1,
      hBC _ _ hWp.2.2.2.2.2.2.1, hBC _ _ hWp.2.2.2.2.2.2.2.1, hBC _ _ hWp.2.2.2.2.2.2.2.2.1,
      hBD _ _ hWp.2.2.2.2.2.2.2.2.2.1, hBC _ _ hWp.2.2.2.2.2.2.2.2.2.2.1,
      hBC _ _ hWp.2.2.2.2.2.2.2.2.2.2.2.1, ⟨recU, recTy, recLs, hrl, hrc, hri, hrz, hBC _ _ hro⟩⟩
  refine ⟨budSubC, budC, ⟨hwfC, hTr.consts_tr, hTr.quot_tr, hTr.defns_tr⟩, hmEC,
    ⟨UnivMetaCicCore.stdStringPreludeOk_mono hBC hRecs.1,
     ⟨hNat.1, hNat.2.1, hNat.2.2.1, hNat.2.2.2.1, hNat.2.2.2.2.1, hNat.2.2.2.2.2.1,
      hBC _ _ hNat.2.2.2.2.2.2.1, hBC _ _ hNat.2.2.2.2.2.2.2.1, hBC _ _ hNat.2.2.2.2.2.2.2.2.1,
      hBC _ _ hNat.2.2.2.2.2.2.2.2.2.1, hBD _ _ hNat.2.2.2.2.2.2.2.2.2.2.1,
      hBD _ _ hNat.2.2.2.2.2.2.2.2.2.2.2⟩,
     ⟨hBa.1, hBa.2.1, hBa.2.2.1, hBa.2.2.2.1, hBa.2.2.2.2.1,
      hBC _ _ hBa.2.2.2.2.2.1, hBC _ _ hBa.2.2.2.2.2.2.1, hBC _ _ hBa.2.2.2.2.2.2.2.1,
      hBC _ _ hBa.2.2.2.2.2.2.2.2.1, hBD _ _ hBa.2.2.2.2.2.2.2.2.2⟩,
     hWpC, hBD _ _ hRecs.2.2.2.2⟩,
    ⟨hEqEnv.1, hEqEnv.2.1, hBC _ _ hEqEnv.2.2.1, hBC _ _ hEqEnv.2.2.2⟩,
    ⟨hCache.1, hCache.2.1, hCache.2.2.1, hCache.2.2.2.1, fun ent hent hst => by
      obtain ⟨aE, bE, a', b', T, ha, hb, hta, htb, hde⟩ := hCache.2.2.2.2 ent hent hst
      exact ⟨aE, bE, a', b', T, ha, hb, hta, htb,
        Spec.TcEnvMetaCastInv.isDefEqCastB_mono_env (Spec.VEnv.le_refl _)
          (fun c us _ h => hBC c us h) (fun df us _ h => hBD df us h) id hde⟩⟩⟩

private theorem kfs_step4_storeConst
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64,
      NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {H1 H6 : LkHeapMap} {ext6 : AllocMap} {ex6 hBag6 rest_i : Bag}
    {ed_i ed6 : LkDecodeEnvData} {td6 : LkDecodeTcStateData} {err6 : BitVec 32}
    {thmNm : LkName} {claimRet : Nat} {m7 : Mem 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hHook : RespectsStdHooks
      (.thm (lkNameToVName thmNm) 0 ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap claimRet)) (akfThmValV claimRet)))
    (hMatch1 : qi_envMatches H1 ed_i lkenv)
    (hci0 : LiveCInfoIn H1 dP (.thmInfo ((akfThm (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap thmNm claimRet)))) (hrtD : 0 < rest_i dP)
    (hEd06 : ed6.bag = ed_i.bag ∧ ed6.es = ed_i.es ∧ ed6.slots = ed_i.slots ∧
      ed6.tl = ed_i.tl ∧ ed6.ver = ed_i.ver ∧ (ed6.qi &&& 1#32) = (ed_i.qi &&& 1#32))
    (hle06 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed_i.bag rest_i))) H1 H6)
    (hNotFound : lkenv.find? thmNm = none)
    (hDefEq : IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
      (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
        claimRet)) (.sort .zero))
    (hRun6 : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest_i F_out H6 ext6 ex6 hBag6 ed6 td6 0#32 err6 m7) :
    lkEnvStoreConstSpec sfEnvAddConstLocalSpec (fun _ _ _ _ => False)
      sfEnvUpdateCleanSingleGenSpec (rt, 0#64, envRaw, dP, 1#32, ()) m7
      (fun (ok, e, ()) m4 => (if ok = true then 0#32 else e) = 0#32 →
        claimRet = stubRet ∧
        (claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
        ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False) ∧
        ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv)
          (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          lkenv.addConst (.thmInfo (akfThm (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet)) = some lkenv' ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet) ∧
          VEnvContainsDecl env' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet) ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H6 :=
    hle06.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hci6 : LiveCInfoIn H6 dP (.thmInfo ((akfThm (encodeBytes progBytes) (encodeBytes fuelBytes)
    pinWorkCap thmNm claimRet))) :=
    liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hrtD) hci0
  have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by
    rw [hEd06.2.2.2.2.2]; exact hMatch1.1
  have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd06.2.2.2.1]; exact hMatch1.2.1
  let addrs : Env.InductiveCicBridge.LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hWf6 : sfOpsDenEnvFramedWf rt addrs opsRaw H1 (Eq dP) emp
      (SfScratchOwned (sfScratchOwn rt) []) false m7 envRaw lkenv := by
    rcases gfNi_run_to_wf (Roots := Eq dP) hAddrs (fun _ h => h ▸ hrtD) hle06 hEd06.2.2.1
      hQi6 hTl6 hMatch1.2.2.1 hMatch1.2.2.2 hRun6 with
      ⟨H0, e0, p0, F0, es0, c0, l0, tm0, v0, u0, q0, tl0, sl0, h1, _, h3, h4⟩
    exact ⟨H0, e0, p0, F0, es0, c0, l0, tm0, v0, u0, q0, tl0, sl0, h1, (fun _ h => nomatch h),
      h3, h4⟩
  have hKmF : KeepMetaOnFrame rt emp (SfScratchOwned (sfScratchOwn rt) []) :=
    fun _ _ _ _ _ _ h => nomatch h
  have hStoreLoc := v2NonInd_storeConst0_walk_wf (ci := .thmInfo (akfThm (encodeBytes progBytes)
      (encodeBytes fuelBytes) pinWorkCap thmNm claimRet))
    (Roots := Eq dP)
    (Q2 := fun (ok, e, ()) m4 => (if ok = true then 0#32 else e) = 0#32 →
      claimRet = stubRet ∧
      (claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
      ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False) ∧
      ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv)
        (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
        lkenv.addConst (.thmInfo (akfThm (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap thmNm claimRet)) = some lkenv' ∧
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
        EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
        LkEnvContainsDecl lkenv' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap thmNm claimRet) ∧
        VEnvContainsDecl env' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
          pinWorkCap thmNm claimRet) ∧
        (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
    hKmF hci0 rfl hWf6 hNotFound (fun e _ he _ h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd _ => by
      intro _
      rcases hDen' with ⟨H4, _, _, F4, es4, c4, l4, t4, v4, u4, q4, tl4, sl4, _, _, hC4, _⟩
      have hCore4 : (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ _) m4 :=
        sep_mono (P := SfEnvLiveCoreAt rt H4 envRaw lkenv' es4 c4 l4 t4 v4 u4 q4 tl4 sl4)
          (fun _ hx => ⟨es4, c4, l4, t4, v4, u4, q4, tl4, sl4, hx⟩) (by fperm hC4)
      have hCic := akfThm_addConst_fullCic hFit hStub hTr hFresh hPins hRecs hEqEnv hHook hAdd
        hDefEq
      exact ⟨hCic.1, hCic.2.1, hCic.2.2.1, _, _, _, lkenv', H4, _, hAdd,
        hCic.2.2.2.1, hCic.2.2.2.2.1, hCic.2.2.2.2.2.1, hCic.2.2.2.2.2.2.1,
        hCic.2.2.2.2.2.2.2.1, hCic.2.2.2.2.2.2.2.2, hCore4⟩)
    (gfNi_storeConst0_true (fun _ h => by cases h) hci6 (TwoZoneReach.root hrtD) hRun6)
  dsimp only [sfEnvStoreConstLocalSpec, lkEnvStoreConstSpec, lkCps] at hStoreLoc ⊢
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hStoreLoc ⊢
  exact hStoreLoc

private def kfsThmSpec
    (S_cv : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_ip : Spec [i64, i64, i64, i32, i64] [.bool, .bool, i32])
    (S_vt : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store0 : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt0, pool0, env0, decl0, check0, ops0, ()) m Q _ =>
    if rt0 = 0#64 ∨ env0 = 0#64 ∨ decl0 = 0#64 ∨ isTaggedScalar decl0 = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl0, ()) (fun (k, ()) m0 =>
      if k ≠ 2#32 then Q (false, 13#32, ()) m0
      else lkCps (lkFieldGetSpec 0) (decl0, ()) (fun (tv, ()) m1 =>
        if check0 ≠ 0#32 then
          if ops0 = 0#64 then Q (false, 13#32, ()) m1
          else ∃ propFn Rp, (cell64 (ops0 + 16#64) propFn ⋆ Rp) m1 ∧
            if propFn = 0#64 then Q (false, 13#32, ()) m1
            else lkCps lkCtorGetSpec (tv, 0#32, ()) (fun (cval, ()) m2 =>
              lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) m3 =>
                lkCps (lkFieldGetSpec 1) (tv, ()) (fun (val, ()) m4 =>
                  lkExpVoidCps S_cv (rt0, pool0, env0, cval, 1#32, ops0, ())
                    (fun e m5 => Q (false, e, ()) m5)
                    (fun m5 => lkExpBoolCps S_ip (rt0, ops0, env0, 1#32, ty, ())
                      (fun e m6 => Q (false, e, ()) m6)
                      (fun isP m6 =>
                        if isP = false then Q (false, 12#32, ()) m6
                        else lkExpVoidCps S_vt (rt0, env0, cval, val, 1#32, ops0, ())
                          (fun e m7 => Q (false, e, ()) m7)
                          (fun m7 =>
                            lkCps S_store0 (rt0, pool0, env0, decl0, check0, ()) Q m7) m6)
                      m5) m4) m3) m2) m1
        else lkCps S_store0 (rt0, pool0, env0, decl0, check0, ()) Q m1) m0) m

private theorem kfsThmSpec_mono
    {S_cv S_vt : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_ip : Spec [i64, i64, i64, i32, i64] [.bool, .bool, i32]}
    {S_store0 : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_cv) (hIpM : SpecMono S_ip)
    (hVtM : SpecMono S_vt) (hStM : SpecMono S_store0) :
    SpecMono (kfsThmSpec S_cv S_ip S_vt S_store0) := by
  rintro ⟨rt0, pool0, env0, decl0, check0, ops0, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [kfsThmSpec] at h ⊢
  by_cases h0 : rt0 = 0#64 ∨ env0 = 0#64 ∨ decl0 = 0#64 ∨ isTaggedScalar decl0 = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢
  refine Env.QuotProofs.lkCps_mono (S := lkObjTagSpec)
    (fun _ _ _ _ _ _ h' hi' => lkCinfoKindSpec_mono h' hi') h fun ⟨k, ⟨⟩⟩ m0 h0 => ?_
  dsimp only at h0 ⊢
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h0 ⊢; exact hi _ _ h0
  rw [ite_eq_right hk] at h0 ⊢
  refine Env.QuotProofs.lkCps_mono (Env.QuotProofs.lkFieldGetSpec_mono 0) h0
    fun ⟨tv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hchk : check0 ≠ 0#32
  · rw [ite_eq_left hchk] at h1 ⊢
    by_cases hops : ops0 = 0#64; · rw [ite_eq_left hops] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right hops] at h1 ⊢; rcases h1 with ⟨pf, Rp, hmp, hbr⟩
    refine ⟨pf, Rp, hmp, ?_⟩
    by_cases hpf : pf = 0#64; · rw [ite_eq_left hpf] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right hpf] at hbr ⊢
    refine Env.QuotProofs.lkCps_mono (S := lkCtorGetSpec)
      (fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩) hbr fun ⟨cval, ⟨⟩⟩ _ h =>
      Env.QuotProofs.lkCps_mono (Env.QuotProofs.lkFieldGetSpec_mono 2) h fun ⟨ty, ⟨⟩⟩ _ h =>
      Env.QuotProofs.lkCps_mono (Env.QuotProofs.lkFieldGetSpec_mono 1) h fun ⟨val, ⟨⟩⟩ _ h =>
      Env.QuotProofs.lkExpVoidCps_mono hCvM h (fun _ _ => hi _ _) fun _ h =>
      Env.AddDeclProofs.lkExpBoolCps_mono hIpM h (fun _ _ => hi _ _) fun isP _ h => by
        cases isP; · simp only [↓reduceIte] at h ⊢; exact hi _ _ h
        · simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢
          exact Env.QuotProofs.lkExpVoidCps_mono hVtM h (fun _ _ => hi _ _)
            fun _ h => Env.QuotProofs.lkCps_mono hStM h hi
  · rw [ite_eq_right hchk] at h1 ⊢; exact Env.QuotProofs.lkCps_mono hStM h1 hi

public section

/-- **ZERO-`hStore`, ZERO-`hToCic`, ZERO-`hTc4`, ZERO-`hmE` Live Kissat `lk_env_add_decl`
(`.thmDecl`) Soundness (`akf_addDecl_thm_liveKissat_noStore_sound`):**
conjoins Track A (`v2AdAlignRunMem` via `kfSafe_ad4_align_pin`) and Track B (`AkfCtxPreInv` via
`akfCtx_ad*` firing MR 228's arbitrary-circuit LIVE `bv_solve_bytes_buf` HIT at unrestricted
`kf = 128`) at `lean__check_constant_val`, `lean__add_decl_tc_is_prop`, and
`lean__check_val_has_type`, then discharges `lean__env_store_const` (`lk_env_add_const` +
`lk_env_update_clean_single`) directly on Track A to produce `SfEnvLiveCore rt H4 envRaw lkenv'`
+ Full-CIC theorem soundness! -/
theorem akf_addDecl_thm_liveKissat_noStore_sound
    {semL2 semL2P : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b)) (hΨtcM : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    {progBytes fuelBytes : List UInt8} {pinWorkCap stubRet : Nat}
    (hFit : progBytes.length + fuelBytes.length + pinWorkCap ≤ qbe3MaxBytes)
    (hStub : ∀ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin
        (ByteArray.mk progBytes.toArray) (ByteArray.mk fuelBytes.toArray) pinWorkCap rc →
      rc.toNat = stubRet)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH dP : BitVec 64} {cCap oCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {thmNm : LkName} {claimRet : Nat} {m3 : Mem 64}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hCb0 : pCb ≠ 0#64) (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2 (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) → Ψ_ad p as bs xs m0 Q0 X0)
    (hPinsEq : mvM.pins =
      ((kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap stubRet).map fun p
        => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecsArb (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap stubRet))
    (hPinCache : (ed_i.qi &&& 0x100#32) = 0#32 ∨ UnivV2PinRoDecode.LkEnvPinsMatch lkenv mvM.pins)
    (hRecs : V2ArbKissatPinnedEnvRecsOk (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
      stubRet bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hHook : RespectsStdHooks
      (.thm (lkNameToVName thmNm) 0 ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes)
        pinWorkCap claimRet)) (akfThmValV claimRet)))
    (hExEd : ∀ q, 0 < ed_i.bag q → 0 < ex_i q)
    (hClEd : UnivV2AccelTcPlugRo.LkMpzAllocClosedOn H1 (rcSupp ed_i.bag))
    (hTdVer : td_i.envVer = lkTcEnvVerTag envRaw ed_i.ver)
    (hCache : AkfCacheInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap bud env oc
      lkenv H1 (lkDecodeTcToSfCaches td_i))
    (hMatch1 : qi_envMatches H1 ed_i lkenv)
    (hDecl1 : LiveDeclIn H1 dP ((akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
      pinWorkCap thmNm claimRet))) (hrtD : 0 < rest_i dP)
    (hRun3 :
      let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
        cCap oCap pes mvM rawOuter F_outer
      let F_out : Mem 64 → Prop :=
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, dP, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 → claimRet = stubRet ∧
        (claimRet = 20 → ∀ e, BVProg.parse progBytes = some e → e.Unsat) ∧
        ((∃ e, BVProg.parse progBytes = some e ∧ ¬ e.Unsat) → claimRet = 20 → False) ∧
        ∃ (budSub' bud' : VBudget) (env' : Spec.VEnv) (lkenv' : LkEnv)
          (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          lkenv.addConst (.thmInfo (akfThm (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet)) = some lkenv' ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet) ∧
          VEnvContainsDecl env' (akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes)
            pinWorkCap thmNm claimRet) ∧ (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let Γ17 := foldFnEnv ro Ψ_ad Γ0 kfsPreThmFns
  let S_store0 := lkEnvStoreConstSpec sfEnvAddConstLocalSpec (fun _ _ _ _ => False)
    sfEnvUpdateCleanSingleGenSpec
  obtain ⟨hCv17, hIp17, hVt17, hSto17, hConj17, hLiftAd⟩ :=
    kfs_preThm_bundle ro Ψ_ad hxb hL1 hΨAdM hΨAdA hM0 hA0
  let S_cv : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] := fun xs m Q _ =>
    Γ17 "lean__check_constant_val" [i64, i64, i64, i64, i32, i64] [.bool, i32] xs m Q
      (fun _ _ _ _ => False)
  let S_ip : Spec [i64, i64, i64, i32, i64] [.bool, .bool, i32] := fun xs m Q _ =>
    Γ17 "lean__add_decl_tc_is_prop" [i64, i64, i64, i32, i64] [.bool, .bool, i32] xs m Q
      (fun _ _ _ _ => False)
  let S_vt : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] := fun xs m Q _ =>
    Γ17 "lean__check_val_has_type" [i64, i64, i64, i64, i32, i64] [.bool, i32] xs m Q
      (fun _ _ _ _ => False)
  have hM17 := UnivV2IndObsBase.v2Obs_foldFnEnv_postMono (ro := ro) (Ψ := Ψ_ad) hM0 kfsPreThmFns
  have hCvM : SpecMono S_cv := fun x m Q1 Q2 _ _ h hi => hM17 _ _ _ x m Q1 Q2 _ hi h
  have hIpM : SpecMono S_ip := fun x m Q1 Q2 _ _ h hi => hM17 _ _ _ x m Q1 Q2 _ hi h
  have hVtM : SpecMono S_vt := fun x m Q1 Q2 _ _ h hi => hM17 _ _ _ x m Q1 Q2 _ hi h
  have hStM : SpecMono S_store0 := by
    rintro ⟨rt0, pl0, e0, d0, isN, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [S_store0, lkEnvStoreConstSpec] at h ⊢
    by_cases hn : isN ≠ 0#32
    · rw [ite_eq_left hn] at h ⊢
      refine Env.QuotProofs.lkCps_mono sfEnvAddConstLocalSpec_mono h fun ⟨rc, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢; by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h1 ⊢; exact hi _ _ h1
      · rw [ite_eq_right hrc, ite_eq_left hn] at h1 ⊢
        exact Env.QuotProofs.lkCps_mono sfEnvUpdateCleanSingleGenSpec_mono h1 fun _ _ => hi _ _
    · rw [ite_eq_right hn] at h; exact False.elim h
  have hndRt := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hL17 : ∀ {g as bs} {S : Spec as bs},
      (sfCanonΓL1 lkSfRtLiveMod RoState.empty).Has g S → g ∉ kfsPreThmFns.map Fn.name →
      Γ17.Has g S := fun h hnin xs m Q X hs => by
    dsimp only [Γ17]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb _ _ _ _ _ _ _ _ (hL1 _ _ _ xs m Q X (h xs m Q X hs))
  let S_thm := kfsThmSpec S_cv S_ip S_vt S_store0
  have hThmM : SpecMono S_thm := kfsThmSpec_mono hCvM hIpM hVtM hStM
  have hAdHas := hLiftAd S_thm hThmM fun ⟨rt0, pl0, e0, d0, ch0, op0, ⟨⟩⟩ m Q X hs =>
    kfs_lean_add_thm_split_wp ro Γ17 Ψ_ad S_cv S_ip S_vt S_store0 hCvM hIpM hVtM hStM
      (hL17 (FullWpL1Env.sfCanonΓL1_has_ctor_get RoState.empty hndRt) (by decide))
      (hL17 (FullWpL1Env.sfCanonΓL1_has_cval_type RoState.empty hndRt) (by decide))
      (hL17 (UnivDeclStepTotalSafeEnvBase.sfCanonΓL1_has_thm_val_value RoState.empty hndRt)
        (by decide))
      (hL17 (FullWpL1Env.sfCanonΓL1_has_decl_kind RoState.empty hndRt) (by decide))
      (hL17 (FullWpL1Env.sfCanonΓL1_has_decl_val RoState.empty hndRt) (by decide)) hSto17
      (fun x m0 Q0 X0 h => foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h)
      (fun x m0 Q0 X0 h => foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h)
      (fun x m0 Q0 X0 h => foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ _ h)
      rt0 pl0 e0 d0 ch0 op0 m Q X hs
  apply hAdHas
  -- Unpack `(akfThmDecl (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm claimRet)`
  -- in `H1` + pack `AkfCtxPreInv` ONCE at `m3`!
  let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
    cCap oCap pes mvM rawOuter F_outer
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have hInv3 := gfNi_run_liveHeapInv hRun3
  have hHooksNe : blk + 400#64 ≠ 0#64 :=
    let ⟨_, hHk, _, _⟩ := hRun3.2.2.2.2.2.2.2; hHk.1.2.2.2.2.1
  have hOpsNe : opsRaw ≠ 0#64 := hRun3.2.2.1
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := hRun3.2.2.2.1
  have hHkM : ∀ {HA HB extA hB mH}, LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH := fun hle ⟨hM, hC, hO⟩ =>
    ⟨kfMvBlkMem_mono hle (fun _ _ _ h => h) (fun _ _ _ h => h) hM, hC, hO⟩
  have hTc4 := kfSafe_ad4_align_pin (rt := rt) (blk := blk) (envRaw := envRaw) (stRaw := stRaw)
    (pAI := pAI) (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl)
    (ev := ev) (csH := csH) (pes := pes) (mvM := mvM) (rawOuter := rawOuter) (F_outer := F_outer)
    api apiP ro Ψ_in Ψ_tc Ψ1b Ψ_ad hnd hΨinM hΨtcM hΨLe hΨNb hCkM hDqM hB hBP hCb0 hc40 hcFit
    ho56 hoFit hCbBind hΨAd
  obtain ⟨budSubC, budC, hTrC, hmEC, hRecsC, hEqEnvC, hCacheC⟩ :=
    kfs_lift_bud_to_castMeta hTr hRecs hEqEnv hCache
  obtain ⟨rawBase, A_co, H_sub, mSl, hCtx3, hLiftEx, hLiftNm, hLiftCt⟩ :=
    akfs_pack_ctxPre_from_runMem ro hc40 hcFit ho56 hoFit hExEd hClEd hPinCache hTdVer hCacheC
      hMatch1 hRun3
  rcases hDecl1 with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
  obtain ⟨np0, lp0, tp0, hcvC0, hnm0, hlps0, hty0⟩ := hcv
  have hlp1 : lp0 = 1#64 := hlps0
  have hcv0 : ((akfThm (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap thmNm
    claimRet)).toConstantVal.Realizes H1 LkPersistMap.empty cvp :=
    ⟨np0, lp0, tp0, hcvC0, hnm0, hlps0, hty0⟩
  have hRvp : HeapReach H1 (fun q => 0 < rest_i q) vp :=
    TwoZoneReach.step (TwoZoneReach.root hrtD) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H1 (fun q => 0 < rest_i q) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H1 (fun q => 0 < rest_i q) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRnp : HeapReach H1 (fun q => 0 < rest_i q) np0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC0, List.mem_cons_self⟩)
  have hRtp : HeapReach H1 (fun q => 0 < rest_i q) tp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC0,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  obtain ⟨hcCvB, hRcvB⟩ := hLiftCt cvp 0 [np0, lp0, tp0] [] hcvC0 hRcv
  have hnmB := hLiftNm np0 thmNm hnm0 hRnp
  obtain ⟨htyB, hRtyB⟩ := hLiftEx tp0 ((akfThmType (encodeBytes progBytes) (encodeBytes fuelBytes)
    pinWorkCap claimRet)) hty0 hRtp
  obtain ⟨hvalB, hRvalB⟩ := hLiftEx valp (akfThmVal claimRet) hval hRval
  let envPin : Mem 64 → Prop := fun mE =>
    dl_envPin ed_i envRaw mE ∧ lkEnvCovPinsCacheSound lkenv envRaw pins np pes mvM.pins mE
  have hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envRaw es ⋆ cell64 (envRaw + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv → slots.length = cap.toNat →
        UnivAddDeclOwned.LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot) :=
    fun _ hPin => kfCtx_dlEnvPin_to_probeWf hRun3.2.2.2.2.1 hPin.1
  have hEnvPin : ∀ mEnv, envPin mEnv →
      lkEnvCovPinsCacheSound lkenv envRaw pins np pes mvM.pins mEnv := fun _ h => h.2
  -- Walk `lk_env_add_decl` → `lean__add_decl` → `lean__add_thm` (`S_thm`)
  dsimp only [lkCWrapVoidSpec, lkCps, lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun3.1, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1, hc0.1⟩⟩)]
  refine v2NonInd_liveCtor_objTag hInv3 hc0 (by decide) ?_
  simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, show (2#32 : BitVec 32) ≠ 0#32 by decide,
    show (2#32 : BitVec 32) ≠ 1#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
  dsimp only [S_thm, kfsThmSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun3.1, not_or.mpr ⟨hRun3.2.2.2.2.1.1.1,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine v2NonInd_liveCtor_objTag hInv3 hc0 (by decide) ?_
  rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
  refine v2NonInd_liveCtor_fieldGet hInv3 hc0 0 (by simp) ?_
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hOpsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨pIP, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hip0 : pIP = 0#64
  · rw [ite_eq_left hip0]; intro h0; cases h0
  rw [ite_eq_right hip0]
  refine v2NonInd_liveCtor_ctorGet0 hInv3 hc1 ?_
  refine v2NonInd_liveCtor_fieldGet hInv3 hcvC0 2 (by simp) ?_
  refine v2NonInd_liveCtor_fieldGet hInv3 hc1 1 (by simp) ?_
  have hB26 : minFloor + 26 * stepCost ≤ maxB := by
    have h1 : 26 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; omega
    have := Nat.mul_le_mul_right stepCost h1; omega
  have hB22 : minFloor + 22 * stepCost ≤ maxB := by omega
  -- **STEP 1: Conjoin Track A + Track B at `lean__check_constant_val`**
  let Q1A : Post [.bool, i32] := fun (ok1, e1, ()) m5 =>
    (ok1 = false ∧ e1 ≠ 0#32) ∨ ok1 = true ∧ ∃ H5 ext5 ex5 hBag5 ed5 td5 err5,
      (ed5.bag = ed_i.bag ∧ ed5.es = ed_i.es ∧ ed5.slots = ed_i.slots ∧ ed5.tl = ed_i.tl ∧
       ed5.ver = ed_i.ver ∧ (ed5.qi &&& 1#32) = (ed_i.qi &&& 1#32)) ∧
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed_i.bag rest_i))) H1 H5 ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest_i F_out H5 ext5 ex5 hBag5 ed5 td5 0#32 err5 m5
  let edUnit : Bag := fun q => if 0 < ed_i.bag q then 1 else 0
  let restAll := bagAdd edUnit (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)
  let extInv := SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
    (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64)
    pins np nbTbl (blk + 624#64) rsl ev csH pExec ed_i.bag
    pes mvM restAll rawOuter (F_outer ⋆ Eq mSl) 0#32
  let F_ops : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
    (cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
     region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
  let Q1B : Post [.bool, i32] := fun (ok1, e1, ()) m5 =>
    (ok1 = false ∧ e1 ≠ 0#32) ∨
    ∃ H4b, MsStep ed_i.bag rest_i (lkHeapMaskTwoZone H_sub) H4b ∧ lkenv.find? thmNm = none ∧
      AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap budC env oc rt envRaw
        ed_i.ver stRaw ctxRaw (blk + 400#64) 64#64 128#64
        (opsRaw + 48#64) 0#32 0#32 0#32 lkenv ed_i.bag rawBase envPin extInv H4b
        rest_i A_co F_ops m5
  dsimp only [lkExpVoidCps]
  refine hCvM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hConj17
      (hCv17 _ m3 Q1A _ (kfs_trackA_checkCval Ψ_ad hHkM
        (fun he hRe hlp hRlp hR hC => hTc4.1 he hRe hlp hRlp hR hC)
        (fun hse hRse hoe hR hC => hTc4.2.1 hse hRse hoe hR hC)
        hOpsNe hcv0 hRcv hRun3 (fun e _ he => Or.inl ⟨rfl, he⟩)
        fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 hEd5 hle5 hRun5 =>
          Or.inr ⟨rfl, H5, ext5, ex5, hBag5, ed5, td5, err5, hEd5, hle5, hRun5⟩))
      (hCv17 _ m3 Q1B _ (kfs_trackB_checkCval api ro Ψ_tc Ψ1b Ψ_ad hΨtcM hΨLe hB26 hHooksNe hCb0
        hOpsNe hOps48 hlp1 hΨAd hEnvProbe hPins hRecsC hEqEnvC hCtx3 hcCvB hnmB htyB hRtyB
        (fun e _ he => Or.inl ⟨rfl, he⟩) fun H4b _ hMs4 hNF hCtx5 =>
          Or.inr ⟨H4b, hMs4, hNF, hCtx5⟩)))
    fun ⟨ok1, e1, ⟨⟩⟩ m5 ⟨hA5, hB5⟩ => ?_
  cases ok1
  · simp only [↓reduceIte]; rcases hA5 with ⟨_, he⟩ | ⟨hbad, _⟩
    · intro h0; exact absurd h0 he
    · cases hbad
  simp only [Bool.true_eq_false, ↓reduceIte]
  rcases hA5 with ⟨hbad, _⟩ | ⟨_, H5, ext5, ex5, hBag5, ed5, td5, err5, hEd5, hle5, hRun5⟩
  · cases hbad
  rcases hB5 with ⟨hbad, _⟩ | ⟨H4b, hMs4, hNotFound, hCtx5⟩
  · cases hbad
  -- **STEP 2: Conjoin Track A + Track B at `lean__add_decl_tc_is_prop`**
  have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H5 :=
    hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty5A := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRtp hty0
  have hRtp5A := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
    (fun _ hq => TwoZoneReach.root hq) tp0 hRtp
  have hty5B := liveExprIn_msStep hMs4 hRtyB htyB
  have hRty5B := kfs_ctx_rcReachMs_step hCtx3 hMs4 hRtyB
  have hExtM : ∀ {HA HB R0 A0 m0}, LkHeapLeOn (HeapReach HA (rcSupp R0)) HA HB →
      extInv HA R0 A0 m0 → extInv HB R0 A0 m0 := fun hle h => khd_extInv_mono hle h
  have hExtF : ∀ {HA R0 A0 m0}, extInv HA R0 A0 m0 → LkExtFramed A0 (Eq m0) :=
    fun h => khd_extInv_framed h
  let Q2A : Post [.bool, .bool, i32] := fun (ok2, isP, e2, ()) m6 =>
    (ok2 = false ∧ e2 ≠ 0#32) ∨ ok2 = true ∧ ∃ H5b ext5b ex5b hBag5b ed5b td5b err5b,
      (ed5b.bag = ed5.bag ∧ ed5b.es = ed5.es ∧ ed5b.slots = ed5.slots ∧ ed5b.tl = ed5.tl ∧
       ed5b.ver = ed5.ver ∧ (ed5b.qi &&& 1#32) = (ed5.qi &&& 1#32)) ∧
      LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd ed5.bag rest_i))) H5 H5b ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest_i F_out H5b ext5b ex5b hBag5b ed5b td5b 0#32 err5b m6
  let Q2B : Post [.bool, .bool, i32] := fun (ok2, isP, e2, ()) m6 =>
    (ok2 = false ∨ isP = false) ∨ ∃ H5bB, MsStep ed_i.bag rest_i H4b H5bB ∧
      AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap budC env oc rt envRaw
        ed_i.ver stRaw ctxRaw (blk + 400#64) 64#64 128#64
        (opsRaw + 48#64) 0#32 0#32 0#32 lkenv ed_i.bag rawBase envPin extInv
        H5bB rest_i A_co F_ops m6
  dsimp only [lkExpBoolCps]
  refine hIpM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hConj17 (hIp17 _ m5 Q2A _ (by
        obtain ⟨Rops5, hmOps5, hSet5⟩ := gfNi_run_ops_cells hRun5
        refine ⟨pIP, ctxRaw, err5, _, by unfold lkAddDeclTcOpsMem at hmOps5; fperm hmOps5,
          fun mw5 hmw5 => ?_⟩
        have hRun5w := hSet5 mw5 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw5)
        refine ⟨_, hTc4.2.2.1 hty5A hRtp5A hRun5w
          (QA := fun (ipRes, ()) m5b => ∃ H5b ext5b ex5b hBag5b ed5b td5b err5b,
            (ed5b.bag = ed5.bag ∧ ed5b.es = ed5.es ∧ ed5b.slots = ed5.slots ∧ ed5b.tl = ed5.tl ∧
             ed5b.ver = ed5.ver ∧ (ed5b.qi &&& 1#32) = (ed5.qi &&& 1#32)) ∧
            LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd ed5.bag rest_i))) H5 H5b ∧
            v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
              HookInv rest_i F_out H5b ext5b ex5b hBag5b ed5b td5b 0#32 err5b m5b)
          (fun r H5b ext5b ex5b hBag5b ed5b td5b err5b m5b a b d =>
            ⟨H5b, ext5b, ex5b, hBag5b, ed5b, td5b, err5b, a, b, d⟩),
          fun ipRes m5b ⟨H5b, ext5b, ex5b, hBag5b, ed5b, td5b, err5b, hEd5b, hle5b, hRun5b⟩ => ?_⟩
        obtain ⟨Rops5b, hmOps5b, _⟩ := gfNi_run_ops_cells hRun5b
        refine ⟨err5b, _, by unfold lkAddDeclTcOpsMem at hmOps5b; fperm hmOps5b, ?_⟩
        by_cases herr : err5b ≠ 0#32
        · rw [ite_eq_left herr]; exact Or.inl ⟨rfl, herr⟩
        · rw [ite_eq_right herr]
          exact Or.inr ⟨rfl, H5b, ext5b, ex5b, hBag5b, ed5b, td5b, err5b, hEd5b, hle5b, hRun5b⟩))
      (hIp17 _ m5 Q2B _ (by
        obtain ⟨Rop3, hmop3, hUpd3⟩ := kfs_ctx_opsUpdErr (err1 := 0#32) hOps48 hCtx5
        refine ⟨pIP, ctxRaw, 0#32, _, by fperm hmop3, fun mw3 hmw3 => ?_⟩
        have hCtx5z := hUpd3 mw3 (by fperm hmw3)
        refine ⟨_, hΨAd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          (akfCtx_adIsProp_thmType_ok (extInv := extInv) api ro hΨtcM hΨLe hB22 hExtM hExtF hPins
            hEqEnvC hCtx5z hty5B hRty5B
            (Q := fun (ipRes, ()) m5b => ∃ err3 H5b, MsStep ed_i.bag rest_i H4b H5b ∧
              (ipRes = 1#32 → AkfCtxPreInv (encodeBytes progBytes) (encodeBytes fuelBytes)
                pinWorkCap budC env oc rt envRaw ed_i.ver stRaw ctxRaw (blk + 400#64)
                64#64 128#64 (opsRaw + 48#64) 0#32 0#32 err3 lkenv ed_i.bag rawBase
                envPin extInv H5b rest_i A_co F_ops m5b) ∧
              (ipRes ≠ 1#32 → ipRes = 0#32 ∧ KfCtxGenPreInv (fun _ _ => True) rt envRaw ed_i.ver
                stRaw ctxRaw (blk + 400#64) 64#64 128#64 (opsRaw + 48#64) 0#32 0#32 err3 lkenv
                ed_i.bag rawBase envPin extInv H5b rest_i A_co F_ops m5b))
            fun res err3 H5b m5b hMs5b hT5b hF5b => ⟨err3, H5b, hMs5b, hT5b, hF5b⟩),
          fun ipRes m5b ⟨err3, H5b, hMs5b, hT5b, hF5b⟩ => ?_⟩
        by_cases hr1 : ipRes = 1#32
        · subst hr1
          obtain ⟨Ro3, hmo3, _⟩ := kfs_ctx_opsUpdErr (err1 := err3) hOps48 (hT5b rfl)
          refine ⟨err3, _, by fperm hmo3, ?_⟩
          by_cases herr : err3 ≠ 0#32
          · rw [ite_eq_left herr]; exact Or.inl (Or.inl rfl)
          · have he0 : err3 = 0#32 := Decidable.of_not_not herr; subst he0
            rw [ite_eq_right (by decide)]; exact Or.inr ⟨H5b, hMs5b, hT5b rfl⟩
        · obtain ⟨h0, hG⟩ := hF5b hr1; subst h0
          obtain ⟨Ro3, hmo3, _⟩ := kfs_ctx_opsUpdErr (err1 := err3) hOps48 hG
          refine ⟨err3, _, by fperm hmo3, ?_⟩
          by_cases herr : err3 ≠ 0#32
          · rw [ite_eq_left herr]; exact Or.inl (Or.inl rfl)
          · rw [ite_eq_right herr]; exact Or.inl (Or.inr rfl))))
    fun ⟨ok2, isP, e2, ⟨⟩⟩ m6 ⟨hA6, hB6⟩ => ?_
  cases ok2
  · simp only [↓reduceIte]; rcases hA6 with ⟨_, he⟩ | ⟨hbad, _⟩
    · intro h0; exact absurd h0 he
    · cases hbad
  simp only [Bool.true_eq_false, ↓reduceIte]
  cases isP
  · simp only [↓reduceIte]; intro h0; exact absurd h0 (by decide)
  simp only [Bool.true_eq_false, ↓reduceIte]
  rcases hA6 with ⟨hbad, _⟩ | ⟨_, H5b, ext5b, ex5b, hBag5b, ed5b, td5b, err5b, hEd5b, hle5b, hRun5b⟩
  · cases hbad
  rcases hB6 with (h1 | h2) | ⟨H5bB, hMs5bB, hCtx6⟩
  · cases h1
  · cases h2
  -- **STEP 3: Conjoin Track A + Track B at `lean__check_val_has_type` (LIVE KISSAT HIT!!)**
  have hEd05b : ed5b.bag = ed_i.bag ∧ ed5b.es = ed_i.es ∧ ed5b.slots = ed_i.slots ∧
      ed5b.tl = ed_i.tl ∧ ed5b.ver = ed_i.ver ∧ (ed5b.qi &&& 1#32) = (ed_i.qi &&& 1#32) :=
    ⟨hEd5b.1.trans hEd5.1, hEd5b.2.1.trans hEd5.2.1, hEd5b.2.2.1.trans hEd5.2.2.1,
     hEd5b.2.2.2.1.trans hEd5.2.2.2.1, hEd5b.2.2.2.2.1.trans hEd5.2.2.2.2.1,
     hEd5b.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
  have hle05b : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed_i.bag rest_i))) H1 H5b :=
    gfNi_le_trans hle5 (hEd5.1 ▸ hle5b)
  have hleR5b : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest_i q)) H1 H5b :=
    hle05b.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hcv5b := liveCValIn_mono_on hleR5b (heapClosed_reach _ _) hRcv hcv0
  have hval5b := liveExprIn_mono_on hleR5b (heapClosed_reach _ _) hRval hval
  have hRcv5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
    (fun _ hq => TwoZoneReach.root hq) cvp hRcv
  have hRval5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
    (fun _ hq => TwoZoneReach.root hq) valp hRval
  have hMs05bB := kfs_ctx_msStep_trans hCtx3 hMs4 hMs5bB
  have hcCv5bB : LkTwoZoneCtor H5bB LkPersistMap.empty cvp 0 [np0, lp0, tp0] [] := by
    rcases hcCvB with ⟨a1, a2, ⟨ob, hob, ht, ho, hp⟩ | ⟨_, hpe, _⟩⟩
    · obtain ⟨ob', hob', hp', ht', ho', _⟩ := hMs05bB cvp ob hRcvB hob
      exact ⟨a1, a2, Or.inl ⟨ob', hob', by rw [ht', ht], by rw [ho', ho], by rw [hp', hp]⟩⟩
    · cases hpe
  have hty5bB := liveExprIn_msStep hMs05bB hRtyB htyB
  have hRty5bB := kfs_ctx_rcReachMs_step hCtx3 hMs05bB hRtyB
  have hval5bB := liveExprIn_msStep hMs05bB hRvalB hvalB
  have hRval5bB := kfs_ctx_rcReachMs_step hCtx3 hMs05bB hRvalB
  let Q3A : Post [.bool, i32] := fun (ok3, e3, ()) m7 =>
    (ok3 = false ∧ e3 ≠ 0#32) ∨ ok3 = true ∧ ∃ H6 ext6 ex6 hBag6 ed6 td6 err6,
      (ed6.bag = ed5b.bag ∧ ed6.es = ed5b.es ∧ ed6.slots = ed5b.slots ∧ ed6.tl = ed5b.tl ∧
       ed6.ver = ed5b.ver ∧ (ed6.qi &&& 1#32) = (ed5b.qi &&& 1#32)) ∧
      LkHeapLeOn (HeapReach H5b (rcSupp (bagAdd ed5b.bag rest_i))) H5b H6 ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest_i F_out H6 ext6 ex6 hBag6 ed6 td6 0#32 err6 m7
  let Q3B : Post [.bool, i32] := fun (ok3, e3, ()) _ =>
    (ok3 = false ∧ e3 ≠ 0#32) ∨ IsDefEqCastB (fun k => k ≤ 8) budC env oc 0 (fun _ => 0) []
      (akfValTyV claimRet) ((akfThmTypeV (encodeBytes progBytes) (encodeBytes fuelBytes) pinWorkCap
        claimRet)) (.sort .zero)
  refine hVtM _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) (hConj17
      (hVt17 _ m6 Q3A _ (kfs_trackA_checkValHasType Ψ_ad hHkM
        (fun he hRe hlp hRlp hR hC => hTc4.1 he hRe hlp hRlp hR hC)
        (fun ht hRt hs hRs hR hC => hTc4.2.2.2 ht hRt hs hRs hR hC)
        hOpsNe hcv5b hRcv5b hval5b hRval5b hRun5b (fun e _ he => Or.inl ⟨rfl, he⟩)
        fun H6 ext6 ex6 hBag6 ed6 td6 err6 m7 hEd6 hle6 hRun6 =>
          Or.inr ⟨rfl, H6, ext6, ex6, hBag6, ed6, td6, err6, hEd6, hle6, hRun6⟩))
      (hVt17 _ m6 Q3B _ (kfs_trackB_checkValHasType api apiP ro Ψ_in Ψ_tc Ψ1b Ψ_ad
        hΨinM hΨtcM hΨLe hΨNb hCkM hDqM (by omega) hBP hFit hStub hTrC hmEC hHooksNe hCb0 hOpsNe
          hOps48 hlp1
        hCbBind hΨAd hEnvPin hEnvProbe hPinsEq hEvEq hPins hRecsC hEqEnvC hCtx6 hcCv5bB
        hty5bB hRty5bB hval5bB hRval5bB (fun e _ he => Or.inl ⟨rfl, he⟩) fun _ hDefEq =>
          Or.inr hDefEq)))
    fun ⟨ok3, e3, ⟨⟩⟩ m7 ⟨hA7, hB7⟩ => ?_
  cases ok3
  · simp only [↓reduceIte]; rcases hA7 with ⟨_, he⟩ | ⟨hbad, _⟩
    · intro h0; exact absurd h0 he
    · cases hbad
  simp only [Bool.true_eq_false, ↓reduceIte]
  rcases hA7 with ⟨hbad, _⟩ | ⟨_, H6, ext6, ex6, hBag6, ed6, td6, err6, hEd6, hle6, hRun6⟩
  · cases hbad
  rcases hB7 with ⟨hbad, _⟩ | hDefEq
  · cases hbad
  -- **STEP 4: Discharge `lean__env_store_const` on Track A (`ZERO hStore`!) + Full-CIC Soundness!**
  have hEd06 : ed6.bag = ed_i.bag ∧ ed6.es = ed_i.es ∧ ed6.slots = ed_i.slots ∧
      ed6.tl = ed_i.tl ∧ ed6.ver = ed_i.ver ∧ (ed6.qi &&& 1#32) = (ed_i.qi &&& 1#32) :=
    ⟨hEd6.1.trans hEd05b.1, hEd6.2.1.trans hEd05b.2.1, hEd6.2.2.1.trans hEd05b.2.2.1,
     hEd6.2.2.2.1.trans hEd05b.2.2.2.1, hEd6.2.2.2.2.1.trans hEd05b.2.2.2.2.1,
     hEd6.2.2.2.2.2.trans hEd05b.2.2.2.2.2⟩
  exact kfs_step4_storeConst hFit hStub hTrC hFresh hPins hRecsC hEqEnvC hHook hMatch1
    ⟨vp, hc0, cvp, valp, ap, hc1, hcv0, hval, hall⟩ hrtD hEd06
    (gfNi_le_trans hle05b (hEd05b.1 ▸ hle6)) hNotFound hDefEq hRun6

end

#assert_std3 akf_addDecl_thm_liveKissat_noStore_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksStep
