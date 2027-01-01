/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksAlign
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksCtx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundPlainAddDecl
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeHelpers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeStore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2Lctx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAlignBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arbitrary-Circuit Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 12a:
  `AkfCtxPreInv` Check Helpers & `v2AdAlignRunMem → AkfCtxPreInv` Packer
  (`SingleFile/UnivV2ArbCircuitDeclHooksPack`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Provides the `AkfCtxPreInv`-specialized check & packing helpers (reusing `kfs_ctx_msStep_trans*`,
`kfs_ctx_rcReachMs_step`, `kfs_ctx_liveHeapInv`, `kfs_ctx_dec_gen`, `kfs_ctx_opsUpdErr`,
`kfs_lean_add_thm_split_wp`, `kfsPreThmFns`, and `kfs_preThm_bundle` verbatim from
`UnivV2ArbCircuitDeclHooksPack`):
1. `aakfs_ctx_checkName_thm_ok`, `aakfs_ctx_exprStruct_ok`, `aakfs_ctx_noMVarFVar_ok`,
   `aakfs_ctx_noLooseBVars_ok`,
2. `aakfs_pack_ctxPre_from_runMem`: packs `v2AdAlignRunMem` (with `kfMvBlkHookInv`) into
   `AkfCtxPreInv` for arbitrary `(progNat fuelNat workCap : Nat)`!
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
    throwError "SingleFile.UnivV2ArbCircuitDeclHooksPack leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksPack

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (lkCps)
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api FullWpL3Plain
open NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (sfModeVRootsBag)
open UnivAddDeclOwned (LkEnvProbeWf)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpBase (lkEnvEntryToSlot lkEnvEntriesMem_eq_slots)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc lkEnvLiveMemVerCov)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase (RcReachMs sfMemSafeCachesWf_extFramed)
open UnivTcTotalTermEnv (AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (lkHeapReachPart lkHeapStrictSub_to_mpzOnReach allocMapUnion_none_iff)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveNameIn_mask_iff
  rcReachMs_mask_iff)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase (sfV2AdBridge_extFramed_pre)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2HeapInv_add_scalar v2HeapInv_strictSub)
open UnivV2SimpleIndSafeSpecs (v2ExprCheckStructSpec v2TcCacheBufs)
open UnivDeclStepTotalSafeEnvBase (lkEnvFindSlot_none_not_in)
open UnivDeclStepTotalSafeAddDeclBase (lkCheckNameLocalSpec)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2LoopAlignDriverLoopStepBase (dl_envPin dl_ed_split_pin dl_tc_cacheBufs_mem
  dl_tc_mem_base dl_cell64_base dl_ctx_to_region40 dl_ops_to_region56 dl_reg_join)
open UnivV2GfNonIndCloseWalk
open UnivV2KissatMvNonIndQuotCheck (qi_envMatches)
open UnivV2KissatSoundCbRecog (SfNativeBinTableExactMem)
open UnivV2KissatSoundCb (SfV2KissatSoundExtInv)
open UnivV2LiveKissatDeclHooksSafe
open UnivV2LiveKissatDeclHooksSafeAd4 (kfMvBlkHookInv)
open UnivV2LiveKissatDeclHooksCtx (KfCtxGenPreInv)
open UnivV2LiveKissatDeclHooksStepBase (kfs_ctx_liveHeapInv)
open UnivV2ArbCircuitDeclHooksBase
open UnivV2ArbCircuitDeclHooksCtx
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. `KfCtxGenPreInv` Runtime Helpers -/

private theorem sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (h : (P ⋆ Q) m) (hp : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp h
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hp m1 h1)

private theorem kfs_payWf {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  obtain ⟨_, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hZP
  rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _, _⟩
  exact fun p o hp => (hcore p o (Or.inl hp)).2.2.2.2.2.1


public theorem akfs_ctx_checkName_thm_ok {progNat fuelNat workCap bud env oc}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {nmPtr : BitVec 64} {thmNm : LkName} {m : Mem 64} {Q : Post [i32]}
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat → LkEnvProbeWf (slots.map lkEnvEntryToSlot))
    (hPre : AkfCtxPreInv progNat fuelNat workCap bud env oc rt envP envVer stRaw ctxRaw hooks mrd
      fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (hnm : LiveNameIn H nmPtr thmNm)
    (hQ : ∀ rc, (rc = 0#32 → lkenv.find? thmNm = none) → Q (rc, ()) m) :
    lkCheckNameLocalSpec (0#64, envP, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  rcases hPre with ⟨_, _, _, henvNe, _, mCtxOps, _, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext,
    A_ext, ngPfx, ngIdx, pfxNm, hHeq, _, _, _, _, _, _, hmEnv, hPinE, _, hSub, _, _, _, _,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, _, _, _, hm0⟩
  have hAlg : LkAlgHeapInvLe 0 H_real (fun p =>
      ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
      rcFull R_env R p) := ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, _⟩ :=
    UnivV2AccelTcPlugRo.plug_twoZoneExt_split_goodMpz hAlg (by fperm hm0)
  obtain ⟨mRestSp, hmSp'⟩ : ∃ Rsp, (Eq mObjOk ⋆ Eq mObjBad ⋆ Rsp) m := ⟨_, by fperm hmSp⟩
  have hUpOf : ∀ {q : BitVec 64} {qn : LkName}, LiveNameIn H_real q qn →
      Env.ProofsUpstreamBase.UpNameAt m q qn :=
    fun hq => UnivV2AccelTcPlugRo.plug_liveName_to_upNameAt hRoOk hBad hmpzLe hmSp' hq
  have hnmR : LiveNameIn H_real nmPtr thmNm :=
    liveNameIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub)
      (liveNameIn_mask_iff.mp (hHeq ▸ hnm))
  have hUpQ := hUpOf hnmR
  dsimp only [lkCheckNameLocalSpec, Env.QuotProofs.lkCps, TypeChecker.EngineWpState.lkCps,
    lkSfEnvContainsLocalSpec, lkSfEnvFindLocalSpec]
  rw [ite_eq_right (fun h => h.elim henvNe hUpQ.ne_zero),
    ite_eq_right (fun h => h.elim henvNe hUpQ.ne_zero)]
  rcases hmEnv.1 with ⟨_, es, cap, len, tomb, ver, upGen, qi, tl, slots, _, _, hsl, hcn,
    hsnd, hcmp, hmE⟩
  have hmFull := sep_mono (P := Eq mEnv) (fun _ h => h ▸ hmE) (by fperm hm0 : (Eq mEnv ⋆ _) m)
  unfold lkEnvStructMem at hmFull
  refine ⟨es, cap, _, by fperm hmFull, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc]; rw [ite_eq_right hloc.1] at hmE hmFull
    have hPow : (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
      unfold lkEnvStructMem at hmE; exact hmEnv.2.2 cap _ (by fperm hmE) hloc.1
    have hPwf : LkEnvProbeWf (slots.map lkEnvEntryToSlot) := by
      unfold lkEnvStructMem at hmE; exact hEnvProbe mEnv hPinE es cap slots _ (by fperm hmE) hsl
    rw [lkEnvEntriesMem_eq_slots] at hmFull
    let mslots := slots.map lkEnvEntryToSlot
    let kns : Nat → Option LkName := fun i =>
      if h : i < slots.length then
        if hst : (slots[i].state &&& 3#64) = 1#64 then
          some (hsnd slots[i] (List.getElem_mem h) hst).2.2.choose
        else none
      else none
    have hMeta : LkEnvSlotsMeta m mslots kns := by
      intro i hi hst
      have hi' : i < slots.length := by simpa [mslots] using hi
      have hst' : (slots[i].state &&& 3#64) = 1#64 := by simpa [mslots, lkEnvEntryToSlot] using hst
      obtain ⟨_, hnmI, _, _, _, _⟩ := (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
      have hUpI := hUpOf hnmI
      exact ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose, by simp [kns, hi', hst'],
        by simpa [mslots, lkEnvEntryToSlot] using hUpI.ne_zero,
        by simpa [mslots, lkEnvEntryToSlot] using hUpI⟩
    refine ⟨mslots, kns, thmNm, _, hPow.1, hPow.2, by simp [mslots, hsl], by fperm hmFull, hUpQ,
      hMeta, ?_⟩
    cases hfs : lkEnvFindSlot mslots kns thmNm.hash thmNm (cap - 1#64)
        (thmNm.hash &&& (cap - 1#64)) cap.toNat with
    | some j =>
      dsimp only
      obtain ⟨hj, hstj, _, _⟩ := UnivTcCicEnvWpBase.lkEnvFindSlot_some_props mslots kns
        thmNm.hash thmNm (cap - 1#64) cap.toNat (thmNm.hash &&& (cap - 1#64)) j hfs
      have hj' : j < slots.length := by simpa [mslots] using hj
      have hstj' : (slots[j].state &&& 3#64) = 1#64 := by
        simpa [mslots, lkEnvEntryToSlot] using hstj
      obtain ⟨_, _, _, ci, _, _, hciL, _, _⟩ := hsnd slots[j] (List.getElem_mem hj') hstj'
      have hciNe : slots[j].cinfo ≠ 0#64 := by
        cases ci <;> rcases hciL with ⟨_, hc, _⟩ <;> exact hc.1
      have hciNe' : mslots[j]!.cinfo ≠ 0#64 := by
        rw [getElem!_pos mslots j hj]; simpa [mslots, lkEnvEntryToSlot] using hciNe
      rw [ite_eq_left hciNe', ite_eq_left (by decide)]; exact hQ 2#32 fun h => by cases h
    | none =>
      dsimp only; rw [ite_eq_right (by decide)]
      refine hQ 0#32 fun _ => ?_
      cases hfnd : lkenv.find? thmNm with
      | none => rfl
      | some ci0 =>
        exfalso; obtain ⟨ent0, hent0, hst0, hnm0, _, _⟩ := hcmp thmNm ci0 hfnd
        have hNo := lkEnvFindSlot_none_not_in hloc.1 hPow.1 (by simp [hsl]) hPwf
          (fun s hs hst => by
            obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hs
            have hst' : (ent.state &&& 3#64) = 1#64 := by simpa [lkEnvEntryToSlot] using hst
            obtain ⟨_, _, nm', _, hnm', hh', _, _, _⟩ := hsnd ent hent hst'
            exact ⟨nm', by simpa [lkEnvEntryToSlot] using hnm',
              by simpa [lkEnvEntryToSlot] using hh'⟩)
          (fun i hi hst => by
            have hi' : i < slots.length := by simpa [mslots] using hi
            have hst' : (slots[i].state &&& 3#64) = 1#64 := by
              simpa [mslots, lkEnvEntryToSlot] using hst
            obtain ⟨_, hnmI, _, _, _, _⟩ :=
              (hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose_spec
            exact ⟨(hsnd slots[i] (List.getElem_mem hi') hst').2.2.choose,
              by simp [kns, hi', hst'], by simpa [mslots, lkEnvEntryToSlot] using hnmI⟩)
          hwf hfs (lkEnvEntryToSlot ent0) (List.mem_map.mpr ⟨ent0, hent0, rfl⟩)
          (by simpa [lkEnvEntryToSlot] using hst0)
        exact hNo (by simpa [lkEnvEntryToSlot] using hnm0)
  · rw [ite_eq_right hloc, ite_eq_right (by decide)]
    refine hQ 0#32 fun _ => ?_
    cases hfnd : lkenv.find? thmNm with
    | none => rfl
    | some ci0 =>
      exfalso; obtain ⟨ent0, hent0, _, _, _, _⟩ := hcmp thmNm ci0 hfnd
      have hpos : 0 < cap.toNat := by rw [← hsl]; exact List.length_pos_of_mem hent0
      have hc0 : cap ≠ 0#64 := fun h => by rw [h] at hpos; simp at hpos
      exact hloc ⟨hc0, hcn hc0⟩

public theorem akfs_ctx_exprStruct_ok {progNat fuelNat workCap bud env oc}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPre : AkfCtxPreInv progNat fuelNat workCap bud env oc rt envP envVer stRaw ctxRaw hooks mrd
      fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (he : LiveExprIn H e eE) (hRe : RcReachMs R_env R H e)
    (hQ : ∀ rc m', AkfCtxPreInv progNat fuelNat workCap bud env oc rt envP envVer stRaw ctxRaw hooks
      mrd fuel outErr le pad
      oldErr lkenv R_env rawBase envPin extInv H R A F m' → Q (rc, ()) m') :
    v2ExprCheckStructSpec (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hPre with ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, hCache, hmCO, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm0⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot : BitVec 64 → Nat := fun p =>
    ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) + rcFull R_env R p
  have hv2 : v2HeapInv H_real R_tot :=
    ⟨⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩, lkHeapStrictSub_to_mpzOnReach hSub hmpzLe⟩
  have heR : LiveExprIn H_real e eE :=
    liveExprIn_mono (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub)
      (liveExprIn_mask_iff.mp (hHeq ▸ he))
  have hReR : HeapReach H_real (rcSupp R_tot) e :=
    heapReach_mono_root (fun q hq => by dsimp only [rcSupp, R_tot] at hq ⊢; omega) e
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _)
        (UnivMpzBoundLeBase.lkHeapStrictSub_le hSub).to_on (fun _ h => TwoZoneReach.root h) e
        (rcReachMs_mask_iff.mp (hHeq ▸ hRe)))
  have hFr := sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64) (envP := envP)
    (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx) (R_rest := emp)
    hRaw (extFramed hmExt) hcsWf hFrA
  refine ⟨H_real, allocMapUnion A_base A, R_tot, eE,
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps,
    hv2, heR, hReR, (fun q c hq mx hmx => hFr q c hq mx (by fperm hmx)), by fperm hm0,
    fun rc m' hm' => hQ rc m' ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr, mCtxOps, mF, mExt, mEnv, H_sub,
      H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, hHeq, hCache, hmCO, hmF, hAF, hFrA,
      hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz,
      hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, by fperm hm'⟩⟩

public theorem akfs_ctx_noMVarFVar_ok {progNat fuelNat workCap bud env oc}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hPre : AkfCtxPreInv progNat fuelNat workCap bud env oc rt envP envVer stRaw ctxRaw hooks mrd
      fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (he : LiveExprIn H e eE) (hQ : ∀ rc, Q (rc, ()) m) :
    lkCheckNoMVarNoFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨H_real, hinv, hEx, _, _, _⟩ := kfs_ctx_liveHeapInv hPre
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data hinv (hEx _ _ he)
  dsimp only [lkCheckNoMVarNoFVarSpec]
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left h0]; exact hQ _
  rw [ite_eq_right h0]; refine ⟨hdr, _, by fperm hda, ?_⟩
  by_cases h2 : hdr.tag.setWidth 32 = 2#32; · rw [ite_eq_left h2]; exact hQ _
  rw [ite_eq_right h2]
  by_cases h11 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h11]; exact hQ _
  rw [ite_eq_right h11]
  by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8; · rw [ite_eq_left hcs]; exact hQ _
  rw [ite_eq_right hcs]; exact ⟨eE.data, _, by fperm hda, hQ _⟩

public theorem akfs_ctx_noLooseBVars_ok {progNat fuelNat workCap bud env oc}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hPre : AkfCtxPreInv progNat fuelNat workCap bud env oc rt envP envVer stRaw ctxRaw hooks mrd
      fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (he : LiveExprIn H e eE) (hQ : ∀ rc, Q (rc, ()) m) :
    lkCheckNoLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨H_real, hinv, hEx, _, _, _⟩ := kfs_ctx_liveHeapInv hPre
  obtain ⟨hdr, R0, hda⟩ := lkLiveHeapInv_extract_expr_data hinv (hEx _ _ he)
  dsimp only [lkCheckNoLooseBVarsSpec]
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true; · rw [ite_eq_left h0]; exact hQ _
  rw [ite_eq_right h0]; refine ⟨hdr, _, by fperm hda, ?_⟩
  by_cases h2 : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h2]; exact hQ _
  rw [ite_eq_right h2]
  by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8; · rw [ite_eq_left hcs]; exact hQ _
  rw [ite_eq_right hcs]; exact ⟨eE.data, _, by fperm hda, hQ _⟩


private theorem kfs_ed_to_lkEnvLiveMemVerCov {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {rest : Bag} {lkenv lkenv0 : LkEnv} {mEnv : Mem 64}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hPin : dl_envPin ed envRaw mEnv)
    (hmEnv0 : lkEnvLiveMemVerCov H (bagAdd ed.bag rest) envRaw ed.ver lkenv0 mEnv)
    (hMatch : qi_envMatches H ed lkenv) :
    lkEnvLiveMemVerCov H (bagAdd ed.bag rest) envRaw ed.ver lkenv mEnv ∧
    (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) := by
  let slotVals : List LkEnvEntryVal := ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩
  have hMapBack : slotVals.map lkEnvEntryToSlot = ed.slots := by
    simp only [slotVals, List.map_map]; exact List.map_id' _
  rcases hPin with ⟨qi0, ug0, hQi0, hmPin⟩
  have hQi : ((qi0 &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hQi0]; exact hMatch.1
  have hSlLen : slotVals.length = ed.cap.toNat := by
    simp only [slotVals, List.length_map]
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.1.2.1 hes).1, (hEnv.1.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.1.2.2 hes).2.2.2.2.2.2.1
  have hCapIff : ed.es = 0#64 ↔ ed.cap = 0#64 :=
    ⟨fun h => (hEnv.1.2.1 h).1, fun hc => Classical.byContradiction fun hne => by
      have hpos := (hEnv.1.2.2 hne).1; rw [hc] at hpos; simp at hpos⟩
  have hBagSlot : ∀ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 →
      0 < ed.bag s.name ∧ 0 < ed.bag s.cinfo := by
    have go : ∀ (xs : List LkEnvSlot) (s : LkEnvSlot), s ∈ xs → (s.state &&& 3#64) = 1#64 →
        0 < bagOfEnvSlots xs s.name ∧ 0 < bagOfEnvSlots xs s.cinfo := by
      intro xs s; induction xs with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro h hst; rcases List.mem_cons.mp h with rfl | htl
        · unfold bagOfEnvSlots; rw [ite_eq_left hst]
          dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega
        · obtain ⟨a, b⟩ := ih htl hst; unfold bagOfEnvSlots
          by_cases hx : (x.state &&& 3#64) = 1#64
          · rw [ite_eq_left hx]; dsimp only [bagAdd]; omega
          · rw [ite_eq_right hx]; exact ⟨a, b⟩
    exact fun s hs hst => go ed.slots s hs hst
  have hSnd : ∀ ent ∈ slotVals, (ent.state &&& 3#64) = 1#64 →
      HeapReach H (rcSupp (bagAdd ed.bag rest)) ent.name ∧
      HeapReach H (rcSupp (bagAdd ed.bag rest)) ent.cinfo ∧
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
    obtain ⟨hn, hc⟩ := hBagSlot s hs hst
    exact ⟨TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega),
      TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega), hMatch.2.2.1 s hs hst⟩
  have hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slotVals, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci := by
    intro nm ci hfd
    obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hMatch.2.2.2 nm ci hfd
    exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map.mpr ⟨s, hs, rfl⟩, hst, hnm, hh, hci⟩
  have hmCov : (lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs qi0 ed.tl ⋆
      cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) ug0 ⋆
      (if ed.cap = 0#64 then emp else lkEnvEntriesMem ed.es slotVals)) mEnv := by
    by_cases hc0 : ed.cap = 0#64
    · have hes0 := hCapIff.mpr hc0
      rw [ite_eq_left hc0, hes0]; rw [hes0, ite_eq_left rfl] at hmPin
      unfold lkEnvFullMem at hmPin; fperm hmPin
    · rw [ite_eq_right hc0, lkEnvEntriesMem_eq_slots, hMapBack]
      rw [ite_eq_right (mt hCapIff.mp hc0)] at hmPin
      unfold lkEnvFullMem at hmPin; fperm hmPin
  have hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 := by
    intro nm rv hfd; obtain ⟨s, hs, hst, _, _, hci⟩ := hMatch.2.2.2 nm (.recInfo rv) hfd
    exact hEnv.2 s rv hs hst hci
  exact ⟨⟨⟨hEnv.1.1, ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ug0, qi0, ed.tl, slotVals, hQi,
    hMatch.2.1, hSlLen, fun hc h0 => hc (hCapIff.mp h0), hSnd, hCmp, hmCov⟩, hmEnv0.2⟩, hRecAr⟩

private theorem kfs_allocFramed_ctxOps {ctxRaw opsRaw stRaw hooks pChk pES pIP pDE pAI : BitVec 64}
    {cCap oCap : Nat} {le errSlot : BitVec 32} {A_co : AllocMap} {mCO : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hA : ∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap))
    (hmCO : (lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) mCO) :
    AllocFramedIn A_co mCO ∧ LkExtFramed A_co (Eq mCO) := by
  have hmReg : (region ctxRaw cCap ⋆ region opsRaw oCap) mCO := by
    have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32)
      (fun _ h => dl_ctx_to_region40 h) (by fperm hmCO)
    have h2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32)
      (fun _ h => dl_ops_to_region56 h) (by fperm h1)
    have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
    rw [show 40 + (cCap - 40) = cCap by omega] at h3
    have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
    rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
  obtain ⟨mC, mO, huCO, hdCO, hC, hO⟩ := sep_iff.mp hmReg
  have hMemC : ∀ i, i < cCap → ctxRaw + BitVec.ofNat 64 i ∈ mC := fun i hi =>
    (UnivAddDeclIndWpBase.region_mem_iff hC _).mpr ⟨i, hi, rfl⟩
  have hMemO : ∀ i, i < oCap → opsRaw + BitVec.ofNat 64 i ∈ mO := fun i hi =>
    (UnivAddDeclIndWpBase.region_mem_iff hO _).mpr ⟨i, hi, rfl⟩
  have hDisjCO : ∀ i j, i < cCap → j < oCap →
      ctxRaw + BitVec.ofNat 64 i ≠ opsRaw + BitVec.ofNat 64 j := fun i j hi hj heq => by
    have h1 := hMemC i hi; have h2 := hMemO j hj; rw [heq] at h1
    have := ExtHashMap.mem_inter_iff.mpr ⟨h1, h2⟩
    rw [← ExtHashMap.inter_eq, hdCO] at this; exact ExtHashMap.not_mem_empty this
  have hAF : AllocFramedIn A_co mCO := fun q c hq => by
    rcases hA q c hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by omega, by omega, fun i hi => by
        rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hMemC i hi),
        fun q' c' hne hq' i j hi hj => ?_⟩
      rcases hA q' c' hq' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact hDisjCO i j hi hj
    · refine ⟨by omega, by omega, fun i hi => by
        rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hMemO i hi),
        fun q' c' hne hq' i j hi hj => ?_⟩
      rcases hA q' c' hq' with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact fun heq => hDisjCO j i hj hi heq.symm
      · exact absurd rfl hne
  exact ⟨hAF, UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAF⟩

private theorem kfs_tcBufs_sub_ext {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {mT : Mem 64}
    (hmT : td.mem (H, ext) stRaw rt pool envRaw mT) :
    ∀ p cp, v2TcCacheBufs td p = some cp → ext p = some cp := by
  unfold LkDecodeTcStateData.mem at hmT
  obtain ⟨mc0, mR0, _, _, hmc0, hmR0⟩ :=
    sep_iff.mp (by fperm hmT : (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ _) mT)
  obtain ⟨mc1, mR1, _, _, hmc1, hmR1⟩ :=
    sep_iff.mp (by fperm hmR0 : (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) mR0)
  obtain ⟨mc2, mR2, _, _, hmc2, hmR2⟩ :=
    sep_iff.mp (by fperm hmR1 : (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) mR1)
  obtain ⟨mc3, mR3, _, _, hmc3, hmR3⟩ :=
    sep_iff.mp (by fperm hmR2 : (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) mR2)
  obtain ⟨mc4, mR4, _, _, hmc4, hmR4⟩ :=
    sep_iff.mp (by fperm hmR3 : (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) mR3)
  obtain ⟨ms0, mR5, _, _, hms0, hmR5⟩ :=
    sep_iff.mp (by fperm hmR4 : (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) mR4)
  obtain ⟨ms1, _, _, _, hms1, _⟩ :=
    sep_iff.mp (by fperm hmR5 : (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) mR5)
  have hMapExt : ∀ {dm : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
      dm.mem (H, ext) p mx → dm.es ≠ 0#64 → ∀ c, dm.tokEs = some c → ext dm.es = some c := by
    intro dm p mx hD hne c ht; unfold LkDecodeExprMapData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  have hPsetExt : ∀ {dp : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
      dp.mem (H, ext) p mx → dp.es ≠ 0#64 → ∀ c, dp.tokEs = some c → ext dp.es = some c := by
    intro dp p mx hD hne c ht; unfold LkDecodeExprPsetData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  have hStep : ∀ (am : AllocMap) (x : BitVec 64) (tok : Option Nat),
      (∀ y cy, am y = some cy → ext y = some cy) →
      (x ≠ 0#64 → ∀ cx, tok = some cx → ext x = some cx) →
      ∀ y cy, (if x = 0#64 then am else
        match tok with | some v => AllocMap.insert am x v | none => am) y = some cy →
      ext y = some cy := fun am x tok hA hX y cy hy => by
    by_cases hx : x = 0#64
    · rw [ite_eq_left hx] at hy; exact hA y cy hy
    · rw [ite_eq_right hx] at hy; cases ht : tok with
      | none => rw [ht] at hy; exact hA y cy hy
      | some vx =>
        rw [ht] at hy; dsimp only at hy
        by_cases hyx : y = x
        · subst hyx; rw [AllocMap.insert_self] at hy; cases Option.some.inj hy; exact hX hx cy ht
        · rw [AllocMap.insert_ne _ hyx] at hy; exact hA y cy hy
  intro p cp hp; unfold v2TcCacheBufs at hp
  exact hStep _ td.s1.es td.s1.tokEs
    (hStep _ td.s0.es td.s0.tokEs
      (hStep _ td.c4.es td.c4.tokEs
        (hStep _ td.c3.es td.c3.tokEs
          (hStep _ td.c2.es td.c2.tokEs
            (hStep _ td.c1.es td.c1.tokEs
              (hStep AllocMap.empty td.c0.es td.c0.tokEs (fun _ _ h => by cases h)
                (hMapExt hmc0)) (hMapExt hmc1)) (hMapExt hmc2)) (hMapExt hmc3))
          (hMapExt hmc4)) (hPsetExt hms0)) (hPsetExt hms1) p cp hp

private theorem kfs_pack_extEq
    {rt envRaw stRaw ctxRaw opsRaw : BitVec 64} {cCap oCap : Nat}
    {H1 : LkHeapMap} {extCO rawOuter : AllocMap} {ed_i : LkDecodeEnvData}
    {td_i mvTc : LkDecodeTcStateData} {cs tcCs : UnivTcCicEnvWpInv.SfTcCaches}
    {mH mCtxOps m3 : Mem 64} {R_co : Mem 64 → Prop}
    (hCtxE : extCO ctxRaw = some cCap) (hOpsE : extCO opsRaw = some oCap)
    (hROext : ∀ q c, rawOuter q = some c → extCO q = some c)
    (hTdSub : ∀ q c, v2TcCacheBufs td_i q = some c → extCO q = some c)
    (hMvSub : ∀ q c, v2TcCacheBufs mvTc q = some c → extCO q = some c)
    (hBufEq : cs.bufLive = v2TcCacheBufs td_i) (hMvBufEq : tcCs.bufLive = v2TcCacheBufs mvTc)
    (hExtH : ∀ q c, extCO q = some c → q ∈ mH → v2TcCacheBufs mvTc q = some c ∨ rawOuter q = some c)
    (hSp : ∀ q c, extCO q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) ∨
      v2TcCacheBufs td_i q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF))
    (hDisjEC : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ cs.bufLive p = none)
    (hDisjBA : ∀ p,
      allocMapUnion (fun q => if q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es)
        then extCO q else none) (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) cs.bufLive) p =
        none ∨
      (if p = ctxRaw ∨ p = opsRaw then extCO p else none) = none)
    (hmRegCO : (region ctxRaw cCap ⋆ region opsRaw oCap) mCtxOps)
    (hmCO_sep : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ Eq mCtxOps ⋆ R_co) m3)
    (hSlackIn : ∀ q,
      (∀ mF, (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) mF →
        q ∈ mF) → q ∈ mCtxOps) :
    let rawBase : AllocMap := fun q =>
      if q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) then extCO q else none
    let A_ext : AllocMap := allocMapUnion tcCs.bufLive rawOuter
    let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then extCO q else none
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co = extCO := by
  intro rawBase A_ext A_co
  funext q
  by_cases h1 : q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es)
  · cases hq : extCO q with
    | some c =>
      have hr : rawBase q = some c := by dsimp only [rawBase]; rw [ite_eq_left h1]; exact hq
      simp [allocMapUnion, hr]
    | none =>
      have hr : rawBase q = none := by dsimp only [rawBase]; rw [ite_eq_left h1]; exact hq
      have htc : tcCs.bufLive q = none := by
        cases h : tcCs.bufLive q with
        | none => rfl
        | some cb => have hE := hMvSub q cb (hMvBufEq ▸ h); rw [hq] at hE; cases hE
      have hro : rawOuter q = none := by
        cases h : rawOuter q with
        | none => rfl
        | some cr => have := hROext q cr h; rw [hq] at this; cases this
      have hcs : cs.bufLive q = none := by
        cases h : cs.bufLive q with
        | none => rfl
        | some cb => have hE := hTdSub q cb (hBufEq ▸ h); rw [hq] at hE; cases hE
      have hco : A_co q = none := by dsimp only [A_co]; split; · exact hq
                                     · rfl
      simp [allocMapUnion, A_ext, hr, htc, hro, hcs, hco]
  · have hr : rawBase q = none := by dsimp only [rawBase]; rw [ite_eq_right h1]
    by_cases h2 : q = ctxRaw ∨ q = opsRaw
    · cases hq : extCO q with
      | some c =>
        have hco : A_co q = some c := by dsimp only [A_co]; rw [ite_eq_left h2]; exact hq
        have hba := (hDisjBA q).resolve_right (by dsimp only [A_co] at hco; rw [hco]; simp)
        change (match allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) q with
          | some x => some x | none => A_co q) = some c; rw [hba, hco]
      | none =>
        exfalso; rcases h2 with rfl | rfl
        · rw [hCtxE] at hq; cases hq
        · rw [hOpsE] at hq; cases hq
    · have hco : A_co q = none := by dsimp only [A_co]; rw [ite_eq_right h2]
      cases hq : extCO q with
      | some c =>
        rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hTb | hHm | rfl | rfl | hOut
        · exact absurd (Or.inl rfl) h1
        · exact absurd (Or.inr (Or.inl rfl)) h1
        · exact absurd (Or.inr (Or.inr ⟨hne, rfl⟩)) h1
        · have hcs : cs.bufLive q = some c := hBufEq.symm ▸ hTb
          have hae : A_ext q = none := (hDisjEC q).resolve_right (by rw [hcs]; simp)
          simp [allocMapUnion, hr, hae, hcs]
        · rcases hExtH q c hq hHm with hMb | hRo
          · have htc : tcCs.bufLive q = some c := hMvBufEq.symm ▸ hMb
            simp [allocMapUnion, A_ext, hr, htc]
          · cases htc : tcCs.bufLive q with
            | some cb =>
              have hE := hMvSub q cb (hMvBufEq ▸ htc)
              rw [hq] at hE; cases Option.some.inj hE; simp [allocMapUnion, A_ext, hr, htc]
            | none => simp [allocMapUnion, A_ext, hr, htc, hRo]
        · exact absurd (Or.inl rfl) h2
        · exact absurd (Or.inr rfl) h2
        · exfalso
          have hqCO := hSlackIn q hOut
          obtain ⟨mC, mO, huCO, _, hC, hO⟩ := sep_iff.mp hmRegCO
          rw [← huCO, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqCO
          have hmReg3 := sep_mono (P := Eq mCtxOps) (fun _ hx => hx ▸ hmRegCO)
            (by fperm hmCO_sep :
              (Eq mCtxOps ⋆ (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ R_co)) m3)
          rcases hqCO with hqC | hqO
          · exact h2 (Or.inl (UnivV2LoopAlignDriverLoopStepBase.dl_live_in_region_eq
              (by fperm hmReg3) hCtxE hq ⟨mC, hC, hqC⟩).1)
          · exact h2 (Or.inr (UnivV2LoopAlignDriverLoopStepBase.dl_live_in_region_eq
              (by fperm hmReg3) hOpsE hq ⟨mO, hO, hqO⟩).1)
      | none =>
        have htc : tcCs.bufLive q = none := by
          cases h : tcCs.bufLive q with
          | none => rfl
          | some cb => have hE := hMvSub q cb (hMvBufEq ▸ h); rw [hq] at hE; cases hE
        have hro : rawOuter q = none := by
          cases h : rawOuter q with
          | none => rfl
          | some cr => have := hROext q cr h; rw [hq] at this; cases this
        have hcs : cs.bufLive q = none := by
          cases h : cs.bufLive q with
          | none => rfl
          | some cb => have hE := hTdSub q cb (hBufEq ▸ h); rw [hq] at hE; cases hE
        simp [allocMapUnion, A_ext, hr, htc, hro, hcs, hco]

public theorem akfs_pack_ctxPre_from_runMem
    (ro : RoState) {progNat fuelNat workCap bud env oc lkenv}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {m3 : Mem 64}
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hExEd : ∀ q, 0 < ed_i.bag q → 0 < ex_i q)
    (hClEd : UnivV2AccelTcPlugRo.LkMpzAllocClosedOn H1 (rcSupp ed_i.bag))
    (hPinCache : (ed_i.qi &&& 0x100#32) = 0#32 ∨ UnivV2PinRoDecode.LkEnvPinsMatch lkenv mvM.pins)
    (hTdVer : td_i.envVer = lkTcEnvVerTag envRaw ed_i.ver)
    (hCache : AkfCacheInv progNat fuelNat workCap bud env oc lkenv H1 (lkDecodeTcToSfCaches td_i))
    (hMatch1 : qi_envMatches H1 ed_i lkenv)
    (hRun3 :
      let HookInv := kfMvBlkHookInv ro rt blk pCb pExec nbTbl pins np rsl ev csH ctxRaw opsRaw
        cCap oCap pes mvM rawOuter F_outer
      let F_out : Mem 64 → Prop :=
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv rest_i F_out H1 extCO ex_i hBag_i ed_i td_i 0#32 0#32 m3) :
    let F_ops : Mem 64 → Prop :=
      cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
      (cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
       region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
    let edUnit : Bag := fun q => if 0 < ed_i.bag q then 1 else 0
    let restAll : Bag := bagAdd edUnit (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)
    ∃ (rawBase A_co : AllocMap) (H_sub : LkHeapMap) (mSl : Mem 64),
      let extInv := SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
        (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64)
        pins np nbTbl (blk + 624#64) rsl ev csH pExec ed_i.bag
        pes mvM restAll rawOuter (F_outer ⋆ Eq mSl) 0#32
      AkfCtxPreInv progNat fuelNat workCap bud env oc rt envRaw ed_i.ver stRaw ctxRaw (blk + 400#64)
        64#64 128#64
        (opsRaw + 48#64) 0#32 0#32 0#32 lkenv ed_i.bag rawBase
        (fun mE => dl_envPin ed_i envRaw mE ∧
          UnivV2KissatSoundCbExec.lkEnvCovPinsCacheSound lkenv envRaw pins np pes mvM.pins mE)
        extInv (lkHeapMaskTwoZone H_sub) rest_i A_co F_ops m3 ∧
      (∀ p e, LiveExprIn H1 p e → HeapReach H1 (fun q => 0 < rest_i q) p →
        LiveExprIn (lkHeapMaskTwoZone H_sub) p e ∧
        RcReachMs ed_i.bag rest_i (lkHeapMaskTwoZone H_sub) p) ∧
      (∀ p n, LiveNameIn H1 p n → HeapReach H1 (fun q => 0 < rest_i q) p →
        LiveNameIn (lkHeapMaskTwoZone H_sub) p n) ∧
      (∀ p t objs sc, LkTwoZoneCtor H1 LkPersistMap.empty p t objs sc →
        HeapReach H1 (fun q => 0 < rest_i q) p →
        LkTwoZoneCtor (lkHeapMaskTwoZone H_sub) LkPersistMap.empty p t objs sc ∧
        RcReachMs ed_i.bag rest_i (lkHeapMaskTwoZone H_sub) p) := by
  rcases hRun3 with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH,
    ⟨⟨hBlkNe, h216, h248, h296, h400, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL,
      hTblNe, hFrO, hROext, hNoMd, hCl, hDen, hCsD,
      mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, hExtH, hMvTc, hmH⟩, hCtxE, hOpsE⟩,
    hSp, hm⟩
  obtain ⟨mEd, mRemEd, huEd, hdEd, hmEd, hmRemEd⟩ := sep_iff.mp (by fperm hm :
    (ed_i.mem (H1, extCO) envRaw ⋆ _) m3)
  obtain ⟨lkenv0, mEnv, mSl, huES, hdES, hmEnv0, hPin0, hmSl, _, hEnvIn, hEsIn⟩ :=
    dl_ed_split_pin (rest := bagEmpty) hInv.1.1 hEnv hmEd
  have hBagEmptyR : bagAdd ed_i.bag bagEmpty = ed_i.bag := by funext q; simp [bagAdd, bagEmpty]
  rw [hBagEmptyR] at hmEnv0
  obtain ⟨hmEnv, hRecAr⟩ := kfs_ed_to_lkEnvLiveMemVerCov (rest := bagEmpty) hEnv hPin0
    (hBagEmptyR.symm ▸ hmEnv0) hMatch1
  rw [hBagEmptyR] at hmEnv
  let rawBase : AllocMap := fun q =>
    if q = stRaw ∨ q = envRaw ∨ (ed_i.es ≠ 0#64 ∧ q = ed_i.es) then extCO q else none
  let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then extCO q else none
  have hAcoSpec : ∀ q c, A_co q = some c → (q = ctxRaw ∧ c = cCap) ∨ (q = opsRaw ∧ c = oCap) := by
    intro q c hq; dsimp only [A_co] at hq; split at hq
    · rename_i hc; rcases hc with rfl | rfl
      · dsimp only at hCtxE; rw [hCtxE] at hq; exact Or.inl ⟨rfl, (Option.some.inj hq).symm⟩
      · dsimp only at hOpsE; rw [hOpsE] at hq; exact Or.inr ⟨rfl, (Option.some.inj hq).symm⟩
    · cases hq
  have hmUnp : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ Eq mEnv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
      array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mSl ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) m3 := by
    have h1 := sep_iff.mpr ⟨mEd, mRemEd, huEd, hdEd, sep_iff.mpr ⟨mEnv, mSl, huES, hdES, rfl, rfl⟩,
      hmRemEd⟩
    have h2 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH) (by fperm h1)
    fperm h2
  obtain ⟨mTd, mR0, hu0, hd0, hmTd, hmR0⟩ := sep_iff.mp (by fperm hmUnp :
    (td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ _) m3)
  obtain ⟨mMv, mR1, hu1, hd1, hmMv, hmR1⟩ := sep_iff.mp (by fperm hmR0 :
    (mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ _) mR0)
  obtain ⟨mCtxOps, mR2, hu2, hd2, hmCtxOpsRaw, hmR2⟩ := sep_iff.mp (by fperm hmR1 :
    ((lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56)) ⋆ _) mR1)
  obtain ⟨hAFco, hFrAco⟩ := kfs_allocFramed_ctxOps hc40 hcFit ho56 hoFit hAcoSpec hmCtxOpsRaw
  let F_ops : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
    (cell (t := i32) (opsRaw + 52#64) 0#32 ⋆
     region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
  obtain ⟨mOps, mCO1, huOps, hdOps, hmOps, hmCO1⟩ := sep_iff.mp (by
    unfold lkAddDeclTcOpsMem at hmCtxOpsRaw; fperm hmCtxOpsRaw : (F_ops ⋆ _) mCtxOps)
  have hmCtxOps : (sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆ Eq mOps ⋆
      (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) 0#32)) mCtxOps := by
    rw [ite_eq_right hops48]
    have h0 := sep_iff.mpr ⟨mOps, mCO1, huOps, hdOps, rfl, hmCO1⟩
    unfold lkSfCtxMem at h0; unfold sfCtxMem; fperm h0
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc.1 hmTd
  obtain ⟨hMvCsWf, hMvBufEq, hMvRcCs, hmMvCs⟩ := sfSafeTcInv_to_sfTcCaches hMvTc.1 hmMv
  let cs := lkDecodeTcToSfCaches td_i
  let R_pin := bagAdd td_i.s0.bag td_i.s1.bag
  let tcCs := lkDecodeTcToSfCaches mvTc
  let R_pinMv := bagAdd mvTc.s0.bag mvTc.s1.bag
  let mvRoots := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
  let edUnit : Bag := fun q => if 0 < ed_i.bag q then 1 else 0
  let restAll : Bag := bagAdd edUnit mvRoots
  let ex0 : Bag := fun q => ex_i q - edUnit q
  let R_ext : BitVec 64 → Nat := bagAdd ex0
    (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pinMv p + rcUnit mvTc.ngPfx p)
      restAll)
  let R_loc : BitVec 64 → Nat := fun p =>
    (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit td_i.ngPfx p) + R_ext p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull ed_i.bag rest_i p
  have hInvTot : v2HeapInv H1 R_tot := by
    have h2 := v2HeapInv_add_scalar (s := 1#64)
      (v2HeapInv_add_scalar (s := 1#64) hInv (Or.inr (by decide))) (Or.inr (by decide))
    refine v2HeapInv_weaken (fun p => ?_) h2
    have h1 := hRcCs p; have h2p := hMvRcCs p
    have hExP : edUnit p ≤ ex_i p := by
      dsimp only [edUnit]; split; · exact hExEd p (by assumption)
      · exact Nat.zero_le _
    dsimp only [R_tot, R_loc, R_ext, ex0, cs, R_pin, tcCs, R_pinMv, restAll, mvRoots,
      bagAdd, rcAdd1, rcUnit, rcFull] at h1 h2p ⊢
    by_cases hp1 : p = 1#64
    · subst hp1; simp only [↓reduceIte] at h1 h2p ⊢; omega
    · simp only [hp1, ↓reduceIte] at h1 h2p ⊢; omega
  have hClAll : UnivV2AccelTcPlugRo.LkMpzAllocClosedOn H1 (rcSupp restAll) := by
    obtain ⟨S1, hR1, hC1, hT1⟩ := hClEd
    obtain ⟨S2, hR2, hC2, hT2⟩ := hCl
    refine ⟨fun p => S1 p ∨ S2 p, fun p hp => ?_, fun p hp => ?_, fun q hq => ?_⟩
    · rcases hp with h1 | h2
      · exact heapReach_mono_root (fun x hx => by
          dsimp only [rcSupp, restAll, edUnit, bagAdd] at hx ⊢
          rw [ite_eq_left hx]; omega) p (hR1 p h1)
      · exact heapReach_mono_root (fun x hx => by
          dsimp only [rcSupp, restAll, mvRoots, bagAdd] at hx ⊢; omega) p (hR2 p h2)
    · rcases hp with h1 | h2
      · obtain ⟨o, ho, hma, hE⟩ := hC1 p h1
        exact ⟨o, ho, hma, fun q hq => (hE q hq).imp_right fun h => h.imp_right Or.inl⟩
      · obtain ⟨o, ho, hma, hE⟩ := hC2 p h2
        exact ⟨o, ho, hma, fun q hq => (hE q hq).imp_right fun h => h.imp_right Or.inr⟩
    · have hOr : rcSupp ed_i.bag q ∨ rcSupp mvRoots q := by
        dsimp only [rcSupp, restAll, edUnit, mvRoots, bagAdd] at hq ⊢
        by_cases h1 : 0 < ed_i.bag q
        · exact Or.inl h1
        · rw [ite_eq_right h1] at hq; exact Or.inr (by omega)
      rcases hOr with h1 | h2
      · exact (hT1 q h1).imp_right fun h => h.imp_right Or.inl
      · exact (hT2 q h2).imp_right fun h => h.imp_right Or.inr
  let H_sub := lkHeapReachPart H1 (rcSupp R_tot)
  have hSub := v2HeapInv_strictSub hInvTot
  let A_ext := allocMapUnion tcCs.bufLive rawOuter
  have hSepNotBoth : ∀ {P1 P2 R : Mem 64 → Prop} {p : BitVec 64},
      (P1 ⋆ P2 ⋆ R) m3 → (∀ mA, P1 mA → p ∈ mA) → (∀ mB, P2 mB → p ∈ mB) → False := by
    intro P1 P2 R p h hp1 hp2
    obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp h
    obtain ⟨mA, mB, _, hd1, hA, hB⟩ := sep_iff.mp h12
    have hmem : p ∈ mA.inter mB := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hp1 mA hA, hp2 mB hB⟩
    rw [hd1] at hmem; exact ExtHashMap.not_mem_empty hmem
  have hInBase : ∀ {p c}, rawBase p = some c →
      ∀ mA, (td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mEnv) mA → p ∈ mA := by
    intro p c hp mA hmA; dsimp only [rawBase] at hp; split at hp
    · rename_i hc; rcases hc with rfl | rfl | ⟨hne, rfl⟩
      · exact sep_mem_of_left hmA fun _ hT => dl_tc_mem_base hT
      · exact sep_mem_of_left (by fperm hmA : (Eq mEnv ⋆ _) mA) fun _ he => he ▸ hEnvIn
      · exact sep_mem_of_left (by fperm hmA : (Eq mEnv ⋆ _) mA) fun _ he => he ▸ hEsIn hne
    · cases hp
  have hInTdBuf : ∀ {p c}, cs.bufLive p = some c →
      ∀ mA, td_i.mem (H1, extCO) stRaw rt 0#64 envRaw mA → p ∈ mA := fun hp _ hT =>
    dl_tc_cacheBufs_mem hTc.1 (hBufEq ▸ hp) hT
  have hInExt : ∀ {p c}, A_ext p = some c →
      ∀ mA, (mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ F_outer) mA → p ∈ mA := by
    intro p c hp mA hmA; dsimp only [A_ext, allocMapUnion] at hp
    cases hmb : tcCs.bufLive p with
    | some cb =>
      exact sep_mem_of_left hmA fun _ hM => dl_tc_cacheBufs_mem hMvTc.1 (hMvBufEq ▸ hmb) hM
    | none =>
      rw [hmb] at hp
      exact sep_mem_of_left (by fperm hmA : (F_outer ⋆ _) mA) fun _ hF => hFrO p c hp _ hF
  have hInCO : ∀ {p c}, A_co p = some c → ∀ mA, Eq mCtxOps mA → p ∈ mA := fun {p c} hp _ he =>
    hFrAco p c hp _ he
  have hDisjRE : ∀ p, rawBase p = none ∨ A_ext p = none := fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some _ =>
      cases he : A_ext p with
      | none => exact Or.inr rfl
      | some _ =>
        exact False.elim (hSepNotBoth (P1 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mEnv)
          (P2 := mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ F_outer)
          (by fperm hmUnp) (hInBase hr) (hInExt he))
  have hDisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none := fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some _ =>
      cases hc : cs.bufLive p with
      | none => exact Or.inr rfl
      | some c2 =>
        dsimp only [rawBase] at hr; split at hr
        · rename_i hc0; rcases hc0 with rfl | rfl | ⟨hne, rfl⟩
          · exfalso
            obtain ⟨mCell, mCs, _, hd0, hCell, hCs⟩ := sep_iff.mp (by fperm hmTdCs :
              (cell64 p rt ⋆ (cs.mem p ⋆ _)) mTd)
            have hm0 : p ∈ mCell.inter mCs := by
              rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
              exact ⟨dl_cell64_base hCell, sep_mem_of_left hCs
                (sfMemSafeCachesWf_extFramed (st := p) hCsWf p c2 hc)⟩
            rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
          · exact False.elim (hSepNotBoth
              (P1 := Eq mEnv) (P2 := td_i.mem (H1, extCO) stRaw rt 0#64 p)
              (by fperm hmUnp) (fun _ he => he ▸ hEnvIn) (hInTdBuf hc))
          · exact False.elim (hSepNotBoth
              (P1 := Eq mEnv) (P2 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw)
              (by fperm hmUnp) (fun _ he => he ▸ hEsIn hne) (hInTdBuf hc))
        · cases hr
  have hDisjEC : ∀ p, A_ext p = none ∨ cs.bufLive p = none := fun p => by
    cases he : A_ext p with
    | none => exact Or.inl rfl
    | some _ =>
      cases hc : cs.bufLive p with
      | none => exact Or.inr rfl
      | some _ =>
        exact False.elim (hSepNotBoth (P1 := mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ F_outer)
          (P2 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw)
          (by fperm hmUnp) (hInExt he) (hInTdBuf hc))
  have hDisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨
      A_co p = none := fun p => by
    cases ha : A_co p with
    | none => exact Or.inr rfl
    | some _ =>
      left; simp only [allocMapUnion_none_iff]
      refine ⟨?_, ?_, ?_⟩
      · cases hr : rawBase p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mEnv) (P2 := Eq mCtxOps)
            (by have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd,
                  sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv,
                    sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩; fperm h0)
            (hInBase hr) (hInCO ha))
      · cases he : A_ext p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := mvTc.mem (H1, extCO) blk rt 0#64 mvEnv ⋆ F_outer) (P2 := Eq mCtxOps)
            (by have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd,
                  sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv,
                    sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩; fperm h0)
            (hInExt he) (hInCO ha))
      · cases hc : cs.bufLive p with
        | none => rfl
        | some _ =>
          exact False.elim (hSepNotBoth
            (P1 := td_i.mem (H1, extCO) stRaw rt 0#64 envRaw) (P2 := Eq mCtxOps)
            (by have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd,
                  sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv,
                    sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩; fperm h0)
            (hInTdBuf hc) (hInCO ha))
  have hmRegCO : (region ctxRaw cCap ⋆ region opsRaw oCap) mCtxOps := by
    have ha := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32)
      (fun _ h => dl_ctx_to_region40 h) (by fperm hmCtxOpsRaw)
    have hb := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)
      (fun _ h => dl_ops_to_region56 h) (by fperm ha)
    have hc := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm hb)
    rw [show 40 + (cCap - 40) = cCap by omega] at hc
    have hd := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm hc)
    rw [show 56 + (oCap - 56) = oCap by omega] at hd; fperm hd
  have hExtEq : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co =
      extCO :=
    kfs_pack_extEq (rt := rt) (envRaw := envRaw) (stRaw := stRaw) (ctxRaw := ctxRaw)
      (opsRaw := opsRaw) hCtxE hOpsE hROext (kfs_tcBufs_sub_ext hmTd)
      (kfs_tcBufs_sub_ext hmMv) hBufEq hMvBufEq hExtH hSp hDisjEC hDisjBA hmRegCO
      (by have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hmTd, sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMv,
              sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩; fperm h0)
      fun q hOut => by
        obtain ⟨mF, _, _, _, hmF, _⟩ := sep_iff.mp (by fperm hmUnp :
          ((region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆ _) m3)
        have hqF := hOut mF hmF
        obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmF
        rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF
        rcases hqF with hqC | hqO
        · exact sep_mem_of_left
            (by fperm hmCtxOpsRaw : (region (ctxRaw + 40#64) (cCap - 40) ⋆ _) mCtxOps)
            fun _ hx => (UnivAddDeclIndWpBase.region_mem_iff hx q).mpr
              ((UnivAddDeclIndWpBase.region_mem_iff hCs q).mp hqC)
        · exact sep_mem_of_left
            (by fperm hmCtxOpsRaw : (region (opsRaw + 56#64) (oCap - 56) ⋆ _) mCtxOps)
            fun _ hx => (UnivAddDeclIndWpBase.region_mem_iff hx q).mpr
              ((UnivAddDeclIndWpBase.region_mem_iff hOs q).mp hqO)
  have hmExtAll : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td_i.ngPfx td_i.ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆ Eq mEnv ⋆ Eq mCtxOps ⋆
      (cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv ⋆
       lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆ tcCs.mem blk ⋆
       cell64 (blk + 208#64) mvTc.envVer ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
         0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
       array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mSl)) m3 := by
    have h0 := sep_iff.mpr ⟨mTd, mR0, hu0, hd0, hTdVer ▸ hmTdCs,
      sep_iff.mpr ⟨mMv, mR1, hu1, hd1, hmMvCs, sep_iff.mpr ⟨mCtxOps, mR2, hu2, hd2, rfl, hmR2⟩⟩⟩
    fperm h0
  obtain ⟨mExt, mRestExt, huExt, hdExt, hmExt0, hmRestExt⟩ := sep_iff.mp (by fperm hmExtAll :
    ((cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv ⋆
      lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆ tcCs.mem blk ⋆
      cell64 (blk + 208#64) mvTc.envVer ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
      array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mSl) ⋆ _) m3)
  obtain ⟨pfxNm, hPfxDen⟩ := hTc.1.2.2.1
  obtain ⟨mvPfxNm, hMvPfxDen⟩ := hMvTc.1.2.2.1
  have hFrO' : LkExtFramed rawOuter (F_outer ⋆ Eq mSl) := fun q c hq mx hmx =>
    sep_mem_of_left hmx fun _ hF => hFrO q c hq _ hF
  have hExtInv : SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk
      (blk + 216#64) (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64)
      pins np nbTbl (blk + 624#64) rsl ev csH pExec ed_i.bag
      pes mvM restAll rawOuter (F_outer ⋆ Eq mSl) 0#32 H1 R_ext A_ext mExt :=
    ⟨hFrO', (fun q hq => by dsimp only [restAll, edUnit, bagAdd]; rw [ite_eq_left hq]; omega),
     hClAll, hNoMd, ex0, hits, misses, rej, mvEnv, mvTc.envVer, tcCs, R_pinMv, mvTc.ngPfx,
     mvTc.ngIdx, mvPfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
     nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, rfl,
     h608, hBlkNe, h216, h248, h296, h448, h504, hPinsNe, hNp1, hNpLe, hPesL, hTblNe, h624,
     hMvCsWf, hMvPfxDen.2, hMvTc.2, hDen, hCsD,
     (fun q hq => by dsimp only [restAll, mvRoots, bagAdd]; omega), by fperm hmExt0⟩
  have hRawEnv : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv := fun q c hq => by
    dsimp only [rawBase] at hq; split at hq
    · rename_i hc; rcases hc with rfl | rfl | ⟨hne, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr hEnvIn
      · exact Or.inr (hEsIn hne)
    · cases hq
  have hmFinal : (LkTwoZoneExtInv rt H1 LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A_co) ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td_i.ngPfx td_i.ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed_i.ver) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps) m3 := by
    rw [hExtEq]; have h0 := sep_iff.mpr ⟨mExt, mRestExt, huExt, hdExt, rfl, hmRestExt⟩; fperm h0
  have hPinCacheM : UnivV2KissatSoundCbExec.lkEnvCovPinsCacheSound lkenv envRaw pins np pes
      mvM.pins mEnv := by
    rcases hPinCache with hUnc | hPm
    · intro qi _ R1 _ hQi _ hBit _ _ _
      have hQiEd : (cell (t := i32) (envRaw + 32#64) qi ⋆ (R1 ⋆ Eq mSl)) mEd := by
        have h0 := sep_iff.mpr ⟨mEnv, mSl, huES, hdES, hQi, rfl⟩; fperm h0
      have hEdQi : ∃ Rq, (cell (t := i32) (envRaw + 32#64) ed_i.qi ⋆ Rq) mEd := by
        unfold LkDecodeEnvData.mem at hmEd; by_cases hes : ed_i.es = 0#64
        · rw [ite_eq_left hes] at hmEd
          exact ⟨_, by unfold lkEnvFullMem lkEnvStructMem at hmEd; fperm hmEd.2.2⟩
        · rw [ite_eq_right hes] at hmEd; cases htk : ed_i.tokEs with
          | none => rw [htk] at hmEd; exact False.elim hmEd
          | some _ =>
            rw [htk] at hmEd
            exact ⟨_, by unfold lkEnvFullMem lkEnvStructMem at hmEd; fperm hmEd.2.2⟩
      obtain ⟨Rq, hRq⟩ := hEdQi
      have hEqQi : qi = ed_i.qi :=
        Option.some.inj ((loadVal_cell (t := i32) (by decide) hQiEd).symm.trans
          (loadVal_cell (t := i32) (by decide) hRq))
      exact absurd (hEqQi ▸ hUnc) hBit
    · exact fun _ _ _ _ _ _ _ _ _ _ => hPm
  have hPre : AkfCtxPreInv progNat fuelNat workCap bud env oc rt envRaw ed_i.ver stRaw ctxRaw (blk +
    400#64) 64#64 128#64 (opsRaw + 48#64) 0#32 0#32 0#32 lkenv ed_i.bag rawBase
      (fun mE => dl_envPin ed_i envRaw mE ∧
        UnivV2KissatSoundCbExec.lkEnvCovPinsCacheSound lkenv envRaw pins np pes mvM.pins mE)
      (SfV2KissatSoundExtInv ro rt 0#64 (blk + 400#64) pCb (blk + 608#64) blk (blk + 216#64)
        (blk + 248#64) (blk + 296#64) (blk + 448#64) (blk + 504#64) pins np nbTbl (blk + 624#64)
        rsl ev csH pExec ed_i.bag pes mvM restAll rawOuter (F_outer ⋆ Eq mSl) 0#32)
      (lkHeapMaskTwoZone H_sub) rest_i A_co F_ops m3 :=
    ⟨hctxNe, hTc.1.1, hrtNe, hEnv.1.1, hRecAr, mCtxOps, mOps, mExt, mEnv, H_sub, H1, cs, R_pin,
     R_ext, A_ext, td_i.ngPfx, td_i.ngIdx, pfxNm, rfl, hCache, hmCtxOps, hmOps, hAFco, hFrAco,
     hExtInv, hmEnv, ⟨hPin0, hPinCacheM⟩, hRawEnv, hSub, hDisjRE, hDisjRC, hDisjEC, hDisjBA,
     hInvTot.1.1, hInvTot.1.2.1, hInvTot.1.2.2.1, hInvTot.1.2.2.2.1, hInvTot.1.2.2.2.2.1,
     hInvTot.1.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.1, hInvTot.1.2.2.2.2.2.2.2, hCsWf,
     hPfxDen.2, hTc.2, hmFinal⟩
  have hSubRest : ∀ q, 0 < rest_i q → rcSupp R_tot q := fun q hq => by
    dsimp only [rcSupp, R_tot, rcFull]; omega
  have hSubLe : LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H_sub :=
    fun q o hq ho => ⟨o, hSub.2.2.2 q o hq ho, rfl, rfl, rfl, rfl⟩
  have hReachLift : ∀ {p}, HeapReach H1 (fun q => 0 < rest_i q) p →
      HeapReach H_sub (rcSupp (rcFull ed_i.bag rest_i)) p := fun hRp =>
    heapReach_mono_roots
      (fun q hq => by show 0 < rcFull ed_i.bag rest_i q; dsimp only [rcFull]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hSubLe
        (fun q hq => TwoZoneReach.root (hSubRest q hq)) _ hRp)
  refine ⟨rawBase, A_co, H_sub, mSl, hPre, ?_, ?_, ?_⟩
  · intro p e he hRp
    have hRtot := heapReach_mono_root hSubRest p hRp
    exact ⟨liveExprIn_mask_iff.mpr (liveExprIn_mono_on hSubLe (heapClosed_reach _ _) hRtot he),
      rcReachMs_mask_iff.mpr (hReachLift hRp)⟩
  · intro p n hn hRp
    have hRtot := heapReach_mono_root hSubRest p hRp
    exact liveNameIn_mask_iff.mpr (liveNameIn_mono_on hSubLe (heapClosed_reach _ _) hRtot hn)
  · intro p t objs sc hc hRp
    have hRtot := heapReach_mono_root hSubRest p hRp
    rcases hc with ⟨h1, h2, ⟨ob, hob, ht, ho, hp⟩ | ⟨_, hpe, _⟩⟩
    · exact ⟨UnivMpzBoundLeReach.lkTwoZoneCtor_mask_iff.mpr
        ⟨h1, h2, Or.inl ⟨ob, hSub.2.2.2 p ob hRtot hob, ht, ho, hp⟩⟩,
        rcReachMs_mask_iff.mpr (hReachLift hRp)⟩
    · cases hpe


#assert_std3 akfs_ctx_checkName_thm_ok
#assert_std3 akfs_ctx_exprStruct_ok
#assert_std3 akfs_ctx_noMVarFVar_ok
#assert_std3 akfs_ctx_noLooseBVars_ok
#assert_std3 akfs_pack_ctxPre_from_runMem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2ArbCircuitDeclHooksPack
