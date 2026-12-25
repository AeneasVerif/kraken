/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeaves
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpLoop
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Piece 2d: Mode-V Per-Declaration Aligned Total Safety
(`SingleFile/UnivV2LoopAlignDriverLoopStep`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `MultiHeapInv` live-block bounds & disjointness (`dl_live_bounds`, `dl_live_in_region_eq`),
   region ↔ struct conversions (`dl_region40_to_ctx`, `dl_region56_to_ops`,
   `dl_region64_to_envFull`), and `ctxRaw`/`opsRaw` deallocation (`dl_free_co_generic`).
2. `v2MvBlkMem` (Mode-V Kissat block + `pins` + `SfNativeBinTableMem` + outer frame `Eq mOut`)
   and `v2AlignMvDeclStepSafe`: full Mode-V per-declaration total memory safety for
   `lk_sf_v2_check_decl_hooks` with **ZERO `hTc4`, ZERO `hInd`, ZERO `hΓ1b`, ZERO
   `hCacheWfBridge`, ZERO `hJitExec`, ZERO `hCbMiss`, ZERO `hNb5Safe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStep

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open Kernel KernelV2 SimpleInductV2 Wp Wp2 NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpDecode FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivDeclStepTotalSafeAddDeclBase (lkTcAddInductiveExtSpec)
open UnivMpzBoundLeBase (allocMapUnion_none_iff)
open UnivAddDeclIndWpBase (region_mem_iff)
open UnivAddDeclIndWp (SfSupportedDecl)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivModeVTotalSafeBase hiding sfSafeEnvInv
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivSafeSnapTcTotalBase (sfSafeEnvInv_to_lkEnvLiveMemVerCov)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState (v2EnvRecArityOk v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivAddIndTotalSafeBase (lkDecodeTcStateData_preserve_on lkDecodeEnvData_preserve_on)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2CapstoneMemSafe (v2IndDispatch_of_wired86_Γ1b)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesBase UnivV2LoopAlignPostLeavesGuard
open UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverAd4 UnivV2LoopAlignDriverLoopStepBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverLoopStep leaked arch imports: {arch.toList}"


private theorem dl_mpzClosed_anti {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop}
    (hSub : ∀ q, S1 q → S2 q) (hcl : LkMpzAllocClosedOn H S2) : LkMpzAllocClosedOn H S1 := by
  obtain ⟨S_ok, _, hCl, hRt⟩ := hcl
  refine ⟨fun p => S_ok p ∧ HeapReach H S1 p, fun _ h => h.2, fun p ⟨hp, hr⟩ => ?_, fun q hq => ?_⟩
  · obtain ⟨o, hH, hM, hE⟩ := hCl p hp
    exact ⟨o, hH, hM, fun q hq =>
      (hE q hq).imp id (fun h => h.imp id (fun hok => ⟨hok, TwoZoneReach.step hr hq⟩))⟩
  · exact (hRt q (hSub q hq)).imp id (fun h => h.imp id (fun hok => ⟨hok, TwoZoneReach.root hq⟩))

private theorem dl_tcBufs_sub_ext {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {mT : Mem 64}
    (hmT : td.mem (H, ext) stRaw rt pool envRaw mT) :
    ∀ p cp, v2TcCacheBufs td p = some cp → ext p = some cp := by
  unfold LkDecodeTcStateData.mem at hmT
  obtain ⟨mc0, mR0, _, _, hmc0, hmR0⟩ := sep_iff.mp (by fperm hmT : (td.c0.mem (H,
    ext) (stRaw + 40#64) ⋆ _) mT)
  obtain ⟨mc1, mR1, _, _, hmc1, hmR1⟩ := sep_iff.mp (by fperm hmR0 : (td.c1.mem (H,
    ext) (stRaw + 64#64) ⋆ _) mR0)
  obtain ⟨mc2, mR2, _, _, hmc2, hmR2⟩ := sep_iff.mp (by fperm hmR1 : (td.c2.mem (H,
    ext) (stRaw + 88#64) ⋆ _) mR1)
  obtain ⟨mc3, mR3, _, _, hmc3, hmR3⟩ := sep_iff.mp (by fperm hmR2 : (td.c3.mem (H,
    ext) (stRaw + 112#64) ⋆ _) mR2)
  obtain ⟨mc4, mR4, _, _, hmc4, hmR4⟩ := sep_iff.mp (by fperm hmR3 : (td.c4.mem (H,
    ext) (stRaw + 136#64) ⋆ _) mR3)
  obtain ⟨ms0, mR5, _, _, hms0, hmR5⟩ := sep_iff.mp (by fperm hmR4 : (td.s0.mem (H,
    ext) (stRaw + 160#64) ⋆ _) mR4)
  obtain ⟨ms1, _, _, _, hms1, _⟩ := sep_iff.mp (by fperm hmR5 : (td.s1.mem (H,
    ext) (stRaw + 184#64) ⋆ _) mR5)
  have hMapExt : ∀ {dm : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
      dm.mem (H, ext) p mx → dm.es ≠ 0#64 → ∀ c, dm.tokEs = some c → ext dm.es = some c := by
    intro dm p mx hD hne c ht; unfold LkDecodeExprMapData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  have hPsetExt : ∀ {dp : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
      dp.mem (H, ext) p mx → dp.es ≠ 0#64 → ∀ c, dp.tokEs = some c → ext dp.es = some c := by
    intro dp p mx hD hne c ht; unfold LkDecodeExprPsetData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  intro p cp hp; unfold v2TcCacheBufs at hp
  have hStep : ∀ (am : AllocMap) (x : BitVec 64) (tok : Option Nat),
      (∀ y cy, am y = some cy → ext y = some cy) →
      (x ≠ 0#64 → ∀ cx, tok = some cx → ext x = some cx) →
      ∀ y cy, (if x = 0#64 then am else
        match tok with
        | some v => AllocMap.insert am x v
        | none => am)
        y = some cy → ext y = some cy := fun am x tok hA hX y cy hy => by
    by_cases hx : x = 0#64
    · rw [ite_eq_left hx] at hy; exact hA y cy hy
    · rw [ite_eq_right hx] at hy; cases ht : tok with
      | none => rw [ht] at hy; exact hA y cy hy
      | some vx =>
        rw [ht] at hy; dsimp only at hy
        by_cases hyx : y = x
        · subst hyx; rw [AllocMap.insert_self] at hy; cases hy; exact hX hx cy ht
        · rw [AllocMap.insert_ne _ hyx] at hy; exact hA y cy hy
  exact hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _
    (hStep _ _ _ (fun _ _ h => by simp [AllocMap.empty] at h)
      (hMapExt hmc0)) (hMapExt hmc1)) (hMapExt hmc2)) (hMapExt hmc3))
    (hMapExt hmc4)) (hPsetExt hms0)) (hPsetExt hms1) p cp hp

private theorem dl_mv_tc4_unpack {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap blkCap pinCap : Nat}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 extSE : AllocMap} {mTbl mOut mEd mSl : Mem 64}
    {rest R_ad' : Bag} {ed : LkDecodeEnvData} {H H' : LkHeapMap}
    {ext ext' : AllocMap} {ex' : Bag} {mvEnv' : BitVec 64}
    {td' mvTc' : LkDecodeTcStateData} {le errOut : BitVec 32} {m' : Mem 64}
    (h632 : 632 ≤ blkCap) (hFitB : blk.toNat + blkCap < 2 ^ 64)
    (hBlkE : ext blk = some blkCap) (hPin32 : np.toNat * 32 ≤ pinCap)
    (hFitP : pins.toNat + pinCap < 2 ^ 64) (hPinE : ext pins = some pinCap)
    (hOutE : ∀ q c, q ∈ mOut → ext0 q = some c → ext q = some c)
    (hCtxE : ext ctxRaw = some cCap) (hOpsE : ext opsRaw = some oCap)
    (hSE : ∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → ext q = some c)
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hmEd : ed.mem (H, ext) envRaw mEd)
    (hmSl : (if ed.es = 0#64 then emp
      else match ed.tokEs with
           | some allocSz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) allocSz
           | none => fun _ => False) mSl)
    (hleER : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H')
    (hRun' :
      let mvRoots : Bag := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
      let rawBase : AllocMap := fun q =>
        if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext q else none
      let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then ext q else none
      let rawOuter : AllocMap := fun q => if q = blk ∨ q = pins ∨ q ∈ mOut then ext q else none
      let F_outer : Mem 64 → Prop :=
        region (blk + 632#64) (blkCap - 632) ⋆
        region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
        Eq mOut ⋆ Eq mSl
      v2DrvMvCtxRunMemUnsync ro rt blk envRaw ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        pCb pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM (bagAdd ed.bag rest) R_ad'
        mvRoots rawBase rawOuter A_co mTbl (dl_envPin ed envRaw) F_outer H' ext' ex' mvEnv' td'
        mvTc' le errOut m') :
    let mvRoots : Bag := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
    let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mH =>
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
      (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c)
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    ∃ ed' : LkDecodeEnvData,
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv (bagAdd R_ad' rest) F_out H' ext' ex' (bagAdd mvTc'.bag mvRoots) ed' td' le
        errOut m' := by
  intro mvRoots HookInv F_out
  let rawBase : AllocMap := fun q =>
    if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext q else none
  let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then ext q else none
  let rawOuter : AllocMap := fun q => if q = blk ∨ q = pins ∨ q ∈ mOut then ext q else none
  let F_outer : Mem 64 → Prop :=
    region (blk + 632#64) (blkCap - 632) ⋆
    region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
    Eq mOut ⋆ Eq mSl
  rcases hRun' with ⟨_, hctxNe, hopsNe, _, hrtNe, _, hops48, _, _, _, _,
    hBlkNe, h216, h248, h296, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe,
    _, hTc', hMvTc', _, _, hCl', hDen', hCsD', _, hInv', hExt'Eq, hDisjRE', hDisjRC',
    hDisjEC', hDisjBA', mEnv', hits', misses', rej', t0', t1', t2', t3', t4', t5', t6',
    u8', u9', u10', u11', u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl',
    nbRsv', _, hPin', _, hm'⟩
  have hKeepBase : ∀ q c, rawBase q = some c → ext' q = some c := fun q c hq => by
    rw [hExt'Eq]; dsimp only [allocMapUnion]; dsimp only [rawBase] at hq; rw [hq]
  have hKeepOuter : ∀ q c, rawOuter q = some c → ext' q = some c := fun q c hq => by
    have h1 : rawBase q = none := (hDisjRE' q).resolve_right (by
      dsimp only [allocMapUnion]; cases v2TcCacheBufs mvTc' q <;> simp [rawOuter, hq])
    have hSubMv' : ∀ p cp, v2TcCacheBufs mvTc' p = some cp →
        ∀ m1, mvTc'.mem (H', ext') blk rt 0#64 mvEnv' m1 → p ∈ m1 := fun p cp hp _ hM =>
      dl_tc_cacheBufs_mem hMvTc'.1 hp hM
    rw [hExt'Eq]; dsimp only [allocMapUnion]
    dsimp only [rawBase] at h1; rw [h1]
    cases hmb : v2TcCacheBufs mvTc' q with
    | none => dsimp only [rawOuter] at hq; rw [hq]
    | some cb =>
      -- Impossible: `q ∈ {blk, pins} ∪ mOut` cannot be a cache buffer of `mvTc'`!
      exfalso
      dsimp only [rawOuter] at hq; split at hq
      · rename_i hcond; rcases hcond with rfl | rfl | hO
        · obtain ⟨mM, _, _, _, hM, _⟩ := sep_iff.mp (by fperm hm' :
            (mvTc'.mem (H', ext') q rt 0#64 mvEnv' ⋆ _) m')
          obtain ⟨hCsW, hBufEq, _, hmCs⟩ :=
            UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hMvTc'.1 hM
          have hC := UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := q) hCsW q cb
            (by rw [hBufEq]; exact hmb)
          obtain ⟨mCell, mCs, _, hd0, hCell, hCs⟩ := sep_iff.mp (by fperm hmCs :
            (cell64 q rt ⋆ ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches mvTc').mem q ⋆ _)) mM)
          have hm0 : q ∈ mCell.inter mCs := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
            exact ⟨dl_cell64_base hCell, sep_mem_of_left hCs hC⟩
          rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
        · obtain ⟨mM, mR, _, hd0, hM, hR⟩ := sep_iff.mp (by fperm hm' :
            (mvTc'.mem (H', ext') blk rt 0#64 mvEnv' ⋆ (univPinArrayMem q pes ⋆ _)) m')
          have hm0 : q ∈ mM.inter mR := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
            exact ⟨hSubMv' q cb hmb mM hM,
              sep_mem_of_left hR fun _ hP => dl_pins_base (by omega) hP⟩
          rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
        · obtain ⟨mM, mR, _, hd0, hM, hR⟩ := sep_iff.mp (by fperm hm' :
            (mvTc'.mem (H', ext') blk rt 0#64 mvEnv' ⋆ (Eq mOut ⋆ _)) m')
          have hm0 : q ∈ mM.inter mR := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
            exact ⟨hSubMv' q cb hmb mM hM, sep_mem_of_left hR fun _ he => he ▸ hO⟩
          rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
      · cases hq
  have hKeepCO : ∀ q c, A_co q = some c → ext' q = some c := fun q c hq => by
    have h1 : allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc')
        rawOuter) (v2TcCacheBufs td')) q = none :=
      (hDisjBA' q).resolve_right (by dsimp only [A_co] at hq ⊢; rw [hq]; simp)
    rw [hExt'Eq]; dsimp only [allocMapUnion]
    change (match allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc')
        rawOuter) (v2TcCacheBufs td')) q with | some c => some c | none => A_co q) = some c
    rw [h1, hq]
  have hleEd : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H' :=
    hleER.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  obtain ⟨mEd', mRestEd', huEd', hdEd', hmEd0', hmRestEd'⟩ := sep_iff.mp (by
    fperm hm' : ((Eq mEnv' ⋆ Eq mSl) ⋆ _) m')
  obtain ⟨ed', hBagEd', hEsEd', hEnv', hMemEd'⟩ := dl_envPin_repack hInv'.1.1 hleEd
    (fun hne c hc => hKeepBase ed.es c (by simp [rawBase, hne, hc])) hEnv hmEd hPin'
    (sep_mono_r (fun _ he => he ▸ hmSl) hmEd0')
  obtain ⟨mH', mRestH', huH', hdH', hmH', hmRestH'⟩ := sep_iff.mp (by
    have hAcc : UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem = lkSfV2AccelCtxMem := rfl
    rw [hAcc] at hmRestEd'
    fperm hmRestEd' :
    ((mvTc'.mem (H', ext') blk rt 0#64 mvEnv' ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits' misses' rej' ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8' u9' u10' u11' u12' ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0' nb1' nb2' nb3' nb4' nb5' nb6' ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd' nbFl' nbRsv' ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆
      region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      Eq mOut) ⋆
     (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
      td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errOut 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56))) mRestEd')
  have hSp' : ∀ q c, ext' q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
      v2TcCacheBufs td' q = some c ∨ q ∈ mH' ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := by
    intro q c hq; rw [hExt'Eq] at hq
    change allocMapUnion (allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc')
      rawOuter) (v2TcCacheBufs td'))) A_co q = some c at hq
    unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      dsimp only [rawBase] at hr; split at hr
      · rename_i hcond; rcases hcond with rfl | rfl | ⟨hne, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨hEsEd' ▸ hne, hEsEd'.symm⟩))
      · cases hr
    | none =>
      rw [hr] at hq
      cases hmb : v2TcCacheBufs mvTc' q with
      | some cb =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (sep_mem_of_left (by fperm hmH' : (mvTc'.mem (H', ext') blk rt 0#64 mvEnv' ⋆ _) mH')
            fun _ hM => dl_tc_cacheBufs_mem hMvTc'.1 hmb hM)))))
      | none =>
        rw [hmb] at hq
        cases ho : rawOuter q with
        | some co =>
          dsimp only [rawOuter] at ho; split at ho
          · rename_i hcond; rcases hcond with rfl | rfl | hO
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (sep_mem_of_left (by fperm hmH' : (mvTc'.mem (H', ext') q rt 0#64 mvEnv' ⋆ _) mH')
                  fun _ hM => dl_tc_mem_base hM)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (sep_mem_of_left (by fperm hmH' : (univPinArrayMem q pes ⋆ _) mH')
                  fun _ hP => dl_pins_base (by omega) hP)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (sep_mem_of_left (by fperm hmH' : (Eq mOut ⋆ _) mH')
                  fun _ he => he ▸ hO)))))
          · cases ho
        | none =>
          rw [ho] at hq
          cases htd : v2TcCacheBufs td' q with
          | some ct =>
            rw [htd] at hq; have hEqc := Option.some.inj hq; subst hEqc
            exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | none =>
            rw [htd] at hq; dsimp only [A_co] at hq; split at hq
            · rename_i hcond; rcases hcond with rfl | rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            · cases hq
  have hInvOut : v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag
      (bagAdd (bagAdd mvTc'.bag mvRoots) (bagAdd R_ad' rest))))) :=
    v2HeapInv_weaken (fun q => by
      rw [hBagEd']; dsimp only [mvRoots]; unfold rcFull bagAdd; dsimp only; omega) hInv'
  refine ⟨ed', hrtNe, hctxNe, hopsNe, hops48, hEnv', hTc', hInvOut, mH',
    ⟨⟨hBlkNe, h216, h248, h296, h448, h504, h608, h624, h632, hFitB,
      hKeepOuter blk blkCap (by simp [rawOuter, hBlkE]),
      hPinsNe, hNp1, hNpLe, hPesL, hPin32, hFitP,
      hKeepOuter pins pinCap (by simp [rawOuter, hPinE]), hTblNe,
      fun q c hO h0 => hKeepOuter q c (by simp [rawOuter, hO, hOutE q c hO h0]),
      hCl', hDen', hCsD', mvEnv', mvTc', hits', misses', rej', t0', t1', t2', t3', t4', t5', t6',
      u8', u9', u10', u11', u12', nb0', nb1', nb2', nb3', nb4', nb5', nb6', nbMrd', nbFl',
      nbRsv', rfl, hMvTc', hmH'⟩,
     hKeepCO ctxRaw cCap (by simp [A_co, hCtxE]),
     hKeepCO opsRaw oCap (by simp [A_co, hOpsE]),
     fun q c hq h0 => hKeepBase q c (by
       dsimp only [rawBase]; rw [ite_eq_left (hq.imp id Or.inl)]; exact hSE q c hq h0)⟩,
    hSp', ?_⟩
  have h1 := sep_iff.mpr ⟨mEd', mRestEd', huEd', hdEd', hMemEd',
    sep_iff.mpr ⟨mH', mRestH', huH', hdH', rfl, hmRestH'⟩⟩
  dsimp only [F_out]; fperm h1

private theorem dl_mv_tc4_pack {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {ext0 extSE : AllocMap} {mTbl mOut : Mem 64}
    {rest ex hBag : Bag} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {m : Mem 64}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hRun :
      let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mH =>
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
          st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
        (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c)
      let F_out : Mem 64 → Prop :=
        region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m) :
    let mvRoots : Bag := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
    let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mH =>
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
      (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c)
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
      ∃ (lkenv : LkEnv) (rawBase rawOuter A_co : AllocMap) (mvEnv : BitVec 64)
        (mvTc : LkDecodeTcStateData) (mSl : Mem 64),
        let F_outer : Mem 64 → Prop :=
          region (blk + 632#64) (blkCap - 632) ⋆
          region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
          Eq mOut ⋆ Eq mSl
        v2DrvMvCtxRunMemUnsync ro rt blk envRaw ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          pCb pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM (bagAdd ed.bag rest) bagEmpty
          mvRoots rawBase rawOuter A_co mTbl (dl_envPin ed envRaw) F_outer H ext ex mvEnv td mvTc le
          errSlot m ∧
        (∀ (R_ad' : Bag) (H' : LkHeapMap) (ext' : AllocMap) (ex' : Bag) (mvEnv' : BitVec 64)
            (td' mvTc' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
          v2DrvMvCtxRunMemUnsync ro rt blk envRaw ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
            pCb pExec nbTbl pins np rsl ev csH cCap oCap lkenv pes mvM (bagAdd ed.bag rest) R_ad'
            mvRoots rawBase rawOuter A_co mTbl (dl_envPin ed envRaw) F_outer H' ext' ex' mvEnv' td'
            mvTc' le errOut m' →
          ∃ ed' : LkDecodeEnvData,
            v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
              HookInv (bagAdd R_ad' rest) F_out H' ext' ex' (bagAdd mvTc'.bag mvRoots) ed' td' le
              errOut m') := by
  intro mvRoots HookInv F_out
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH,
    ⟨⟨hBlkNe, h216, h248, h296, h448, h504, h608, h624, h632, hFitB, hBlkE, hPinsNe, hNp1, hNpLe,
      hPesL, hPin32, hFitP, hPinE, hTblNe, hOutE, hCl, hDen, hCsD,
      mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, hMvTc, hmH⟩, hCtxE, hOpsE, hSE⟩,
    hSp, hm⟩
  obtain ⟨mEd, mRemEd, huEd, hdEd, hmEd, hmRemEd⟩ := sep_iff.mp (by fperm hm :
    (ed.mem (H, ext) envRaw ⋆ _) m)
  obtain ⟨lkenv, mEnv, mSl, huES, hdES, hmEnv, hPin0, hmSl, hRecAr, hEnvIn, hEsIn⟩ :=
    dl_ed_split_pin (rest := rest) hInv.1.1 hEnv hmEd
  have hPartH := dl_mvBlk_ext_partition h632 hFitB hBlkE hNpLe hPesL hPin32 hFitP hPinE
    (by fperm hm) hmH
  let rawBase : AllocMap := fun q =>
    if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext q else none
  let A_co : AllocMap := fun q => if q = ctxRaw ∨ q = opsRaw then ext q else none
  let rawOuter : AllocMap := fun q => if q = blk ∨ q = pins ∨ q ∈ mOut then ext q else none
  let F_outer : Mem 64 → Prop :=
    region (blk + 632#64) (blkCap - 632) ⋆
    region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
    Eq mOut ⋆ Eq mSl
  -- Extract spatial disjointness between `stRaw/envRaw/ed.es`, `td` caches, `mvTc` caches,
  -- `blk/pins/mOut`, and `ctxRaw/opsRaw`!
  have hmUnp : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
      Eq mEnv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆
      univPinArrayMem pins pes ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56) ⋆ F_outer) m := by
    have h1 := sep_iff.mpr ⟨mEd, mRemEd, huEd, hdEd, sep_iff.mpr ⟨mEnv, mSl, huES, hdES, rfl, rfl⟩,
      hmRemEd⟩
    have h2 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH) (by fperm h1)
    dsimp only [F_out, F_outer] at h2 ⊢; fperm h2
  -- Disjointness helper: two separated predicates cannot both contain `p`!
  have hSepNotBoth : ∀ {P1 P2 R : Mem 64 → Prop} {p : BitVec 64},
      (P1 ⋆ P2 ⋆ R) m → (∀ m1, P1 m1 → p ∈ m1) → (∀ m2, P2 m2 → p ∈ m2) → False := by
    intro P1 P2 R p h hp1 hp2
    obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp h
    obtain ⟨m1, m2, _, hd1, h1, h2⟩ := sep_iff.mp h12
    have hmem : p ∈ m1.inter m2 := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hp1 m1 h1, hp2 m2 h2⟩
    rw [hd1] at hmem; exact ExtHashMap.not_mem_empty hmem
  have hInBase : ∀ {p c}, rawBase p = some c →
      ∀ m1, (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mEnv) m1 → p ∈ m1 := by
    intro p c hp m1 hm1; dsimp only [rawBase] at hp
    split at hp
    · rename_i hcond; rcases hcond with rfl | rfl | ⟨hne, rfl⟩
      · exact sep_mem_of_left hm1 fun _ hT => dl_tc_mem_base hT
      · exact sep_mem_of_left (by fperm hm1 : (Eq mEnv ⋆ _) m1) fun _ he => he ▸ hEnvIn
      · exact sep_mem_of_left (by fperm hm1 : (Eq mEnv ⋆ _) m1) fun _ he => he ▸ hEsIn hne
    · cases hp
  have hInTdBuf : ∀ {p c}, v2TcCacheBufs td p = some c →
      ∀ m1, td.mem (H, ext) stRaw rt 0#64 envRaw m1 → p ∈ m1 := fun hp _ hT =>
    dl_tc_cacheBufs_mem hTc.1 hp hT
  have hInMvBuf : ∀ {p c}, v2TcCacheBufs mvTc p = some c →
      ∀ m1, mvTc.mem (H, ext) blk rt 0#64 mvEnv m1 → p ∈ m1 := fun hp _ hM =>
    dl_tc_cacheBufs_mem hMvTc.1 hp hM
  have hInOuter : ∀ {p c}, rawOuter p = some c →
      ∀ m1, (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes ⋆ Eq mOut) m1 →
        p ∈ m1 := by
    intro p c hp m1 hm1; dsimp only [rawOuter] at hp
    split at hp
    · rename_i hcond; rcases hcond with rfl | rfl | hO
      · exact sep_mem_of_left (by fperm hm1 : (mvTc.mem (H, ext) p rt 0#64 mvEnv ⋆ _) m1)
          fun _ hM => dl_tc_mem_base hM
      · exact sep_mem_of_left (by fperm hm1 : (univPinArrayMem p pes ⋆ _) m1)
          fun _ hP => dl_pins_base (by omega) hP
      · exact sep_mem_of_left (by fperm hm1 : (Eq mOut ⋆ _) m1) fun _ he => he ▸ hO
    · cases hp
  have hInCO : ∀ {p c}, A_co p = some c →
      ∀ m1, (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32) m1 → p ∈ m1 := by
    intro p c hp m1 hm1; dsimp only [A_co] at hp
    split at hp
    · rename_i hcond; rcases hcond with rfl | rfl
      · exact sep_mem_of_left hm1 fun _ hC => by
          unfold lkSfCtxMem at hC
          exact sep_mem_of_left (by fperm hC : (cell64 p stRaw ⋆ _) _) fun _ hc => dl_cell64_base hc
      · exact sep_mem_of_left (by fperm hm1 : (lkAddDeclTcOpsMem p _ _ _ _ _ _ _ _ ⋆
          _) m1) fun _ hO => by
          unfold lkAddDeclTcOpsMem at hO
          exact sep_mem_of_left (by fperm hO : (cell64 p pChk ⋆ _) _) fun _ hc => dl_cell64_base hc
    · cases hp
  -- Note: `v2TcCacheBufs td p = some c` implies `p ≠ stRaw` (cache buffers are disjoint from
  -- `cell64 stRaw rt`!),
  -- and `p ∉ mEnv` (disjoint from `td.mem`)!
  have hDisjRC : ∀ p, rawBase p = none ∨ v2TcCacheBufs td p = none := fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases hc : v2TcCacheBufs td p with
      | none => exact Or.inr rfl
      | some c2 =>
        dsimp only [rawBase] at hr; split at hr
        · rename_i hcond; rcases hcond with rfl | rfl | ⟨hne, rfl⟩
          -- `v2TcCacheBufs td stRaw = some c2` is impossible because cache buffers are separated
          -- from `cell64 stRaw rt`!
          ·
            exfalso
            obtain ⟨mTd, _, _, _, hTd, _⟩ := sep_iff.mp (by fperm hmUnp :
              (td.mem (H, ext) p rt 0#64 envRaw ⋆ _) m)
            obtain ⟨hCsW, hBufEq, _, hmCs⟩ :=
              UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc.1 hTd
            have hC := UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := p) hCsW p c2
              (by rw [hBufEq]; exact hc)
            obtain ⟨mCell, mCs, _, hd0, hCell, hCs⟩ := sep_iff.mp (by fperm hmCs :
              (cell64 p rt ⋆ ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem p ⋆ _)) mTd)
            have h1 := dl_cell64_base hCell
            have h2 := sep_mem_of_left hCs hC
            have hm0 : p ∈ mCell.inter mCs := by
              rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩
            rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
          · exact False.elim (hSepNotBoth (P1 := Eq mEnv) (P2 := td.mem (H, ext) stRaw rt 0#64 p)
              (by fperm hmUnp) (fun _ he => he ▸ hEnvIn) (hInTdBuf hc))
          · exact False.elim (hSepNotBoth (P1 := Eq mEnv) (P2 := td.mem (H,
              ext) stRaw rt 0#64 envRaw)
              (by fperm hmUnp) (fun _ he => he ▸ hEsIn hne) (hInTdBuf hc))
        · cases hr
  have hDisjRE : ∀ p, rawBase p = none ∨ allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none :=
    fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases hm1 : allocMapUnion (v2TcCacheBufs mvTc) rawOuter p with
      | none => exact Or.inr rfl
      | some c2 =>
        exfalso; unfold allocMapUnion at hm1
        cases hmb : v2TcCacheBufs mvTc p with
        | some cb =>
          exact hSepNotBoth (by fperm hmUnp :
            ((td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mEnv) ⋆
              mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) m) (hInBase hr) (hInMvBuf hmb)
        | none =>
          rw [hmb] at hm1
          exact hSepNotBoth (by fperm hmUnp :
            ((td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mEnv) ⋆
              (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes ⋆ Eq mOut) ⋆ _) m)
            (hInBase hr) (hInOuter hm1)
  have hDisjEC : ∀ p, allocMapUnion (v2TcCacheBufs mvTc) rawOuter p = none ∨
    v2TcCacheBufs td p = none := fun p => by
    cases hm1 : allocMapUnion (v2TcCacheBufs mvTc) rawOuter p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases hc : v2TcCacheBufs td p with
      | none => exact Or.inr rfl
      | some c2 =>
        exfalso; unfold allocMapUnion at hm1
        cases hmb : v2TcCacheBufs mvTc p with
        | some cb =>
          exact hSepNotBoth (by fperm hmUnp) (hInMvBuf hmb) (hInTdBuf hc)
        | none =>
          rw [hmb] at hm1
          exact hSepNotBoth (by fperm hmUnp :
            ((mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes ⋆ Eq mOut) ⋆
              td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m) (hInOuter hm1) (hInTdBuf hc)
  have hDisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc)
      rawOuter) (v2TcCacheBufs td)) p = none ∨ A_co p = none := fun p => by
    cases ha : A_co p with
    | none => exact Or.inr rfl
    | some ca =>
      left; simp only [allocMapUnion_none_iff]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · cases hr : rawBase p with
        | none => rfl
        | some cr =>
          exact False.elim (hSepNotBoth (by fperm hmUnp :
            ((td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mEnv) ⋆
              (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
               lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32) ⋆ _) m)
            (hInBase hr) (hInCO ha))
      · cases hmb : v2TcCacheBufs mvTc p with
        | none => rfl
        | some cb =>
          exact False.elim (hSepNotBoth (by fperm hmUnp :
            (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
              (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
               lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32) ⋆ _) m)
            (hInMvBuf hmb) (hInCO ha))
      · cases ho : rawOuter p with
        | none => rfl
        | some co =>
          exact False.elim (hSepNotBoth (by fperm hmUnp :
            ((mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes ⋆ Eq mOut) ⋆
              (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
               lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32) ⋆ _) m)
            (hInOuter ho) (hInCO ha))
      · cases hc : v2TcCacheBufs td p with
        | none => rfl
        | some cc =>
          exact False.elim (hSepNotBoth (by fperm hmUnp :
            (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
              (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
               lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32) ⋆ _) m)
            (hInTdBuf hc) (hInCO ha))
  have hSubTd : ∀ q c, v2TcCacheBufs td q = some c → ext q = some c := by
    obtain ⟨mTd, _, _, _, hTd, _⟩ := sep_iff.mp (by fperm hmUnp :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
    exact dl_tcBufs_sub_ext hTd
  have hSubMv : ∀ q c, v2TcCacheBufs mvTc q = some c → ext q = some c := by
    obtain ⟨mMv, _, _, _, hMv, _⟩ := sep_iff.mp (by fperm hmUnp :
      (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) m)
    exact dl_tcBufs_sub_ext hMv
  have hExtEq : ext = allocMapUnion (allocMapUnion rawBase
      (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc) rawOuter) (v2TcCacheBufs td))) A_co := by
    funext q
    cases hq : ext q with
    | none =>
      symm; simp only [allocMapUnion_none_iff]
      refine ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · dsimp only [rawBase]; split <;> simp [hq]
      · cases h : v2TcCacheBufs mvTc q with
        | none => rfl | some c => rw [hSubMv q c h] at hq; cases hq
      · dsimp only [rawOuter]; split <;> simp [hq]
      · cases h : v2TcCacheBufs td q with
        | none => rfl | some c => rw [hSubTd q c h] at hq; cases hq
      · dsimp only [A_co]; split <;> simp [hq]
    | some c =>
      have hLHS : ∀ (a b : Option Nat), a = some c ∨ (a = none ∧ b = some c) →
          (match a with | some v => some v | none => b) = some c := by
        rintro _ _ (rfl | ⟨rfl, rfl⟩) <;> rfl
      have hCase : rawBase q = some c ∨ v2TcCacheBufs mvTc q = some c ∨ rawOuter q = some c ∨
          v2TcCacheBufs td q = some c ∨ A_co q = some c := by
        rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hT | hH | rfl | rfl | hF
        · exact Or.inl (by simp [rawBase, hq])
        · exact Or.inl (by simp [rawBase, hq])
        · exact Or.inl (by simp [rawBase, hne, hq])
        · exact Or.inr (Or.inr (Or.inr (Or.inl hT)))
        · rcases hPartH q c hq hH with rfl | rfl | hM | hO
          · exact Or.inr (Or.inr (Or.inl (by simp [rawOuter, hq])))
          · exact Or.inr (Or.inr (Or.inl (by simp [rawOuter, hq])))
          · exact Or.inr (Or.inl hM)
          · exact Or.inr (Or.inr (Or.inl (by simp [rawOuter, hO, hq])))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [A_co, hq]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [A_co, hq]))))
        · have hmReg0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
              (region ctxRaw cCap ⋆ region opsRaw oCap ⋆
                (ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH))) m := by
            have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32)
              (fun _ h => dl_ctx_to_region40 h) (by fperm hm)
            have h2 := sep_mono
              (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32)
              (fun _ h => dl_ops_to_region56 h) (by fperm h1)
            have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 :=
              cCap - 40) (by omega) (by fperm h2)
            rw [show 40 + (cCap - 40) = cCap by omega] at h3
            have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 :=
              oCap - 56) (by omega) (by fperm h3)
            rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
          obtain ⟨mF0, _, _, _, hmF0, _⟩ := sep_iff.mp (by fperm hm : (F_out ⋆ _) m)
          have hqF0 : q ∈ mF0 := hF mF0 hmF0
          obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmF0
          rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF0
          rcases hqF0 with hqC | hqO
          · obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp (by fperm hmReg0 : (region ctxRaw cCap ⋆ _) m)
            have hqInC : q ∈ mC := by
              have h0 := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
                (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hC)
              rw [sep_emp] at h0; obtain ⟨_, mCs', hu', _, _, hCs'⟩ := sep_iff.mp h0
              rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
              exact (region_mem_iff hCs' q).mpr ((region_mem_iff hCs q).mp hqC)
            have heq := (dl_live_in_region_eq hmReg0 hCtxE hq ⟨mC, hC, hqInC⟩).1
            exact Or.inr (Or.inr (Or.inr (Or.inr (by
              dsimp only [A_co]; rw [ite_eq_left (Or.inl heq)]; exact hq))))
          · obtain ⟨mO, _, _, _, hO, _⟩ := sep_iff.mp (by fperm hmReg0 : (region opsRaw oCap ⋆ _) m)
            have hqInO : q ∈ mO := by
              have h0 := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
                (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hO)
              rw [sep_emp] at h0; obtain ⟨_, mOs', hu', _, _, hOs'⟩ := sep_iff.mp h0
              rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
              exact (region_mem_iff hOs' q).mpr ((region_mem_iff hOs q).mp hqO)
            have heq := (dl_live_in_region_eq hmReg0 hOpsE hq ⟨mO, hO, hqInO⟩).1
            exact Or.inr (Or.inr (Or.inr (Or.inr (by
              dsimp only [A_co]; rw [ite_eq_left (Or.inr heq)]; exact hq))))
      symm
      rcases hCase with h1 | h2 | h3 | h4 | h5
      · unfold allocMapUnion; rw [h1]
      · have hr : rawBase q = none := (hDisjRE q).resolve_right (by simp [allocMapUnion, h2])
        unfold allocMapUnion; rw [hr, h2]
      · have hr : rawBase q = none := (hDisjRE q).resolve_right (by
          unfold allocMapUnion; cases v2TcCacheBufs mvTc q <;> simp [h3])
        unfold allocMapUnion
        cases hmb : v2TcCacheBufs mvTc q with
        | some cb =>
          have := Option.some.inj ((hSubMv q cb hmb).symm.trans hq); subst this; rw [hr]
        | none => rw [hr, h3]
      · have hr : rawBase q = none := (hDisjRC q).resolve_right (by rw [h4]; simp)
        have he : allocMapUnion (v2TcCacheBufs mvTc) rawOuter q = none :=
          (hDisjEC q).resolve_right (by rw [h4]; simp)
        simp only [allocMapUnion_none_iff] at he
        unfold allocMapUnion; rw [hr, he.1, he.2, h4]
      · have hb : allocMapUnion rawBase (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc)
            rawOuter) (v2TcCacheBufs td)) q = none :=
          (hDisjBA q).resolve_right (by rw [h5]; simp)
        simp only [allocMapUnion_none_iff] at hb
        simp only [allocMapUnion, hb.1, hb.2.1.1, hb.2.1.2, hb.2.2, h5]
  have hInvDrv : v2HeapInv H (bagAdd ex (bagAdd (bagAdd td.bag mvTc.bag)
      (bagAdd mvRoots (rcFull (bagAdd ed.bag rest) bagEmpty)))) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [mvRoots]; unfold bagAdd rcFull bagEmpty; dsimp only; omega) hInv
  refine ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, ?_, ?_⟩
  · refine ⟨hTbl, hctxNe, hopsNe, hTc.1.1, hrtNe, hEnv.1.1, hops48, hc40, hcFit, ho56, hoFit,
      hBlkNe, h216, h248, h296, h448, h504, h608, h624, hPinsNe, hNp1, hNpLe, hPesL, hTblNe,
      hRecAr, hTc, hMvTc, ?_, ?_, hCl, hDen, hCsD, fun _ h => h, hInvDrv, hExtEq, hDisjRE,
      hDisjRC, hDisjEC, hDisjBA, mEnv, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6,
      u8, u9, u10, u11, u12, nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
      hmEnv, hPin0, ?_, by
        have hAcc : UnivV2AccelTcSafeBase.lkSfV2AccelCtxMem = lkSfV2AccelCtxMem := rfl
        rw [hAcc]; fperm hmUnp⟩
    · intro q c hq; dsimp only [rawOuter] at hq; split at hq
      · rename_i hcond; rcases hcond with rfl | rfl | hO
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr fun mx hmx => by
            obtain ⟨_, h1⟩ : ∃ R, (Eq mOut ⋆ R) mx := ⟨_, by fperm hmx⟩
            exact sep_mem_of_left h1 fun _ he => he ▸ hO)
      · cases hq
    · intro q c hq; dsimp only [A_co] at hq; split at hq
      · rename_i hcond; rcases hcond with rfl | rfl
        · dsimp only at hCtxE; rw [hCtxE] at hq; cases hq; exact Or.inl ⟨rfl, rfl⟩
        · dsimp only at hOpsE; rw [hOpsE] at hq; cases hq; exact Or.inr ⟨rfl, rfl⟩
      · cases hq
    · intro q c hq; dsimp only [rawBase] at hq; split at hq
      · rename_i hcond; rcases hcond with rfl | rfl | ⟨hne, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr hEnvIn
        · exact Or.inr (hEsIn hne)
      · cases hq
  · exact fun R_ad' H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hRun' =>
      dl_mv_tc4_unpack h632 hFitB hBlkE hPin32 hFitP hPinE hOutE hCtxE hOpsE hSE hEnv hmEd hmSl
        hleER hRun'


private theorem dl_mv_tc4_safe
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {ext0 extSE : AllocMap} {mTbl mOut : Mem 64}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64) (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hΨAd : ∀ {g as bs p xs m Q X},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m Q (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m Q X) :
    let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mH =>
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
      (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c)
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    v2AdAlignTc4Safe Ψ_ad rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv bagEmpty F_out := by
  intro HookInv F_out
  let mvRoots : Bag := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
  -- Now discharge all 4 adapters in 6 lines each using `hPack` + `v2DrvMvCtx_4adapters_Γ1b_unsync`!
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rest e lp eV lpsV safety le errSlot H ext ex hBag ed td m Q _ he hRe hlp hRlp hRun hCont
    obtain ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, hDrv, hUnp⟩ :=
      dl_mv_tc4_pack hTbl hc40 hcFit ho56 hoFit hRun
    refine (v2DrvMvCtx_4adapters_Γ1b_unsync (R_env := bagAdd ed.bag rest) (rest := mvRoots)
      (rawBase := rawBase) (rawOuter := rawOuter) (A_co := A_co) (mTbl := mTbl)
      (envPin := dl_envPin ed envRaw) api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb
      hCkM hDqM (dl_envPin_closed ed envRaw) hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hΨAd).1
      he (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hRe)
      hlp (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRlp)
      hDrv fun r H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hLive hDrv' => ?_
    obtain ⟨ed', hRun'⟩ := hUnp _ H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hDrv'
    have hBagR : bagAdd (if r = 0#64 then bagEmpty else rcAdd1 bagEmpty r) rest =
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) := by
      funext q; by_cases hr : r = 0#64 <;> simp [hr, bagAdd, rcAdd1, bagEmpty, bagSingle]
    rw [hBagR] at hRun'
    exact hCont r H' ext' ex' _ ed' td' le errOut m'
      (hleER.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hLive hRun'
  · intro rest se oe seV safety le errSlot H ext ex hBag ed td m Q _ hse hRse hoe hRun hCont
    obtain ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, hDrv, hUnp⟩ :=
      dl_mv_tc4_pack hTbl hc40 hcFit ho56 hoFit hRun
    refine (v2DrvMvCtx_4adapters_Γ1b_unsync (R_env := bagAdd ed.bag rest) (rest := mvRoots)
      (rawBase := rawBase) (rawOuter := rawOuter) (A_co := A_co) (mTbl := mTbl)
      (envPin := dl_envPin ed envRaw) api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb
      hCkM hDqM (dl_envPin_closed ed envRaw) hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hΨAd).2.1
      hse (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hRse)
      (hoe.imp id fun ⟨hl, hr⟩ => ⟨hl, heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hr⟩)
      hDrv fun r H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hLive hDrv' => ?_
    obtain ⟨ed', hRun'⟩ := hUnp _ H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hDrv'
    have hBagR : bagAdd (if r = 0#64 then bagEmpty else rcAdd1 bagEmpty r) rest =
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) := by
      funext q; by_cases hr : r = 0#64 <;> simp [hr, bagAdd, rcAdd1, bagEmpty, bagSingle]
    rw [hBagR] at hRun'
    exact hCont r H' ext' ex' _ ed' td' le errOut m'
      (hleER.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hLive hRun'
  · intro rest ty tyV safety le errSlot H ext ex hBag ed td m Q _ hty hRty hRun hCont
    obtain ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, hDrv, hUnp⟩ :=
      dl_mv_tc4_pack hTbl hc40 hcFit ho56 hoFit hRun
    refine (v2DrvMvCtx_4adapters_Γ1b_unsync (R_env := bagAdd ed.bag rest) (rest := mvRoots)
      (rawBase := rawBase) (rawOuter := rawOuter) (A_co := A_co) (mTbl := mTbl)
      (envPin := dl_envPin ed envRaw) api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb
      hCkM hDqM (dl_envPin_closed ed envRaw) hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb
        hΨAd).2.2.1
      hty (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hRty)
      hDrv fun res H' ext' ex' mvEnv' td' mvTc' errOut m' _ hleER hDrv' => ?_
    obtain ⟨ed', hRun'⟩ := hUnp _ H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hDrv'
    have hBagR : bagAdd bagEmpty rest = rest := by funext q; simp [bagAdd, bagEmpty]
    rw [hBagR] at hRun'
    exact hCont res H' ext' ex' _ ed' td' le errOut m'
      (hleER.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRun'
  · intro rest t s tV sV safety le errSlot H ext ex hBag ed td m Q _ ht hRt hs hRs hRun hCont
    obtain ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, hDrv, hUnp⟩ :=
      dl_mv_tc4_pack hTbl hc40 hcFit ho56 hoFit hRun
    refine (v2DrvMvCtx_4adapters_Γ1b_unsync (R_env := bagAdd ed.bag rest) (rest := mvRoots)
      (rawBase := rawBase) (rawOuter := rawOuter) (A_co := A_co) (mTbl := mTbl)
      (envPin := dl_envPin ed envRaw) api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb
      hCkM hDqM (dl_envPin_closed ed envRaw) hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb
        hΨAd).2.2.2
      ht (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hRt)
      hs (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hRs)
      hDrv fun res H' ext' ex' mvEnv' td' mvTc' errOut m' _ hleER hDrv' => ?_
    obtain ⟨ed', hRun'⟩ := hUnp _ H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hDrv'
    have hBagR : bagAdd bagEmpty rest = rest := by funext q; simp [bagAdd, bagEmpty]
    rw [hBagR] at hRun'
    exact hCont res H' ext' ex' _ ed' td' le errOut m'
      (hleER.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRun'

private theorem dl_mv_ind_safe
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv)
    {rt blk envRaw stRaw declPtr ctxRaw opsRaw pChk pES pIP pDE pAI pCb pExec
     nbTbl pins np rsl ev csH : BitVec 64} {cCap oCap blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {ext0 extSE : AllocMap} {mOut : Mem 64}
    {d : LkDecl} {H : LkHeapMap} {ext : AllocMap} {rest ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hAINe : pAI ≠ 0#64) (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hΨAI : ∀ xs m0 Q0 X0,
      sfV2SimpleIndEnv ro Ψ_ind
        (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
        "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hDeclNe : declPtr ≠ 0#64) (hDecl : LiveDeclIn H declPtr d) (hrootD : 0 < rest declPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      (fun st hB mH =>
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
          st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
        (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c))
      rest (region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
      H ext ex hBag ed td le errSlot m) :
    let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mH =>
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        st hB mH ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
      (∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → st.2 q = some c)
    let F_out : Mem 64 → Prop :=
      region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
    lkTcAddInductiveExtSpec Ψ_ad (rt, opsRaw, 0#64, envRaw, declPtr, ()) m
      (fun (_ok, _err, ()) m' =>
        ∃ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
          (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (le' es' : BitVec 32),
          LkHeapLeOn (HeapReach H (rcSupp rest)) H H' ∧
          v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
            rest F_out H' ext' ex' hBag' ed' td' le' es' m')
      (fun _ _ _ _ => False) := by
  intro HookInv F_out
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH,
    ⟨hBlk, hCtxE, hOpsE, hSE⟩, hSp, hm⟩
  let F_co : Mem 64 → Prop :=
    Eq mH ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  let R0 : Bag := bagAdd ex (bagAdd hBag rest)
  have hSplit0 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_co) := by
    intro q c hq
    rcases hSp q c hq with rfl | rfl | ⟨hne, rfl⟩ | hT | hH | rfl | rfl | hF
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hT))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mH ⋆ R) mF := ⟨_, by dsimp only [F_co] at hF; fperm hF⟩
        exact sep_mem_of_left h1 fun _ he => he ▸ hH))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, h1⟩ : ∃ R, (cell64 q stRaw ⋆ R) mF := ⟨_, by unfold lkSfCtxMem at hF; fperm hF⟩
        exact sep_mem_of_left h1 fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hF => by
        obtain ⟨_, h1⟩ : ∃ R, (cell64 q pChk ⋆ R) mF :=
          ⟨_, by unfold lkAddDeclTcOpsMem at hF; fperm hF⟩
        exact sep_mem_of_left h1 fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF => by
        obtain ⟨_, h1⟩ : ∃ R, (F_out ⋆ R) mF :=
          ⟨_, by dsimp only [F_co, F_out] at hmF ⊢; fperm hmF⟩
        exact sep_mem_of_left h1 hF))))
  have hFr0 : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_co) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := 0#64) hSplit0 q c hq mx
      (by fperm hmx)
  have hInv0 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag R0)) :=
    v2HeapInv_weaken (fun q => by dsimp only [R0, bagAdd]; omega) hInv
  refine v2IndDispatch_of_wired86_Γ1b (Ψ := Ψ_ind) (Ψ1b := Ψ1b) (Ψ_ad := Ψ_ad)
    (F_rest := F_co) (R0 := R0) api ro hnd hB hΨAI
    hopsNe hops48 hAINe hrtNe hctxNe hEnv.1.1 hTc.1.1 hDeclNe hEnv.1 hTc.1 hEnv.2 hTc.2 hDecl
    (TwoZoneReach.root (by dsimp only [rcSupp, R0, bagAdd]; omega)) hInv0 hSplit0 hFr0
    (by dsimp only [F_co, F_out] at hm ⊢; fperm hm)
    fun _ _ H' ext' ed' td' errSlot' m1 hle0 hKeep hEnv1 hTc1 hAr1 hNg1 hInv1
      ⟨mF', hmF', hSp1, _, hm1⟩ => by
      have hleH : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H' :=
        hle0.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
      have hleR : LkHeapLeOn (HeapReach H (rcSupp rest)) H H' :=
        hle0.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R0, bagAdd] at hq ⊢; omega
      have hKeepH : ∀ q c, q ∈ mH → ext q = some c → ext' q = some c := fun q c hq hqc => by
        obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hqc
        exact hKeep q c (Or.inr (Or.inr fun mF hF => by
          obtain ⟨_, hM⟩ : ∃ R, (Eq mH ⋆ R) mF := ⟨_, by dsimp only [F_co] at hF; fperm hF⟩
          exact sep_mem_of_left hM fun _ he => he ▸ hq)) ⟨h1, h2, h3⟩ hqc
      have hCtxE' : ext' ctxRaw = some cCap := by
        obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hCtxE
        exact hKeep ctxRaw cCap (Or.inr (Or.inr fun mF hF => by
          obtain ⟨_, hC⟩ : ∃ R, (cell64 ctxRaw stRaw ⋆ R) mF :=
            ⟨_, by unfold lkSfCtxMem at hF; fperm hF⟩
          exact sep_mem_of_left hC fun _ hc => dl_cell64_base hc)) ⟨h1, h2, h3⟩ hCtxE
      have hOpsE' : ext' opsRaw = some oCap := by
        obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hOpsE
        exact hKeep opsRaw oCap (Or.inr (Or.inr fun mF hF => by
          obtain ⟨_, hO⟩ : ∃ R, (cell64 opsRaw pChk ⋆ R) mF :=
            ⟨_, by unfold lkAddDeclTcOpsMem at hF; fperm hF⟩
          exact sep_mem_of_left hO fun _ hc => dl_cell64_base hc)) ⟨h1, h2, h3⟩ hOpsE
      have hSE' : ∀ q c, (q = stRaw ∨ q = envRaw) → extSE q = some c → ext' q = some c := by
        intro q c hq h0
        have hqc := hSE q c hq h0
        obtain ⟨h1, h2, h3⟩ := dl_live_bounds (by fperm hm :
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hqc
        exact hKeep q c (hq.imp id Or.inl) ⟨h1, h2, h3⟩ hqc
      have hm1' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
          ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32 ⋆
          F_out) m1 := by
        have h0 := sep_mono (P := Eq mF') (fun _ he => he ▸ hmF') (by fperm hm1)
        dsimp only [F_co, F_out] at h0 ⊢; fperm h0
      have hmFReg : (region ctxRaw cCap ⋆ (region opsRaw oCap ⋆ Eq mH)) mF' := by
        have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32)
          (fun _ h => dl_ctx_to_region40 h) (by dsimp only [F_co] at hmF'; fperm hmF')
        have h2 := sep_mono
          (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot' 0#32)
          (fun _ h => dl_ops_to_region56 h) (by fperm h1)
        have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
        rw [show 40 + (cCap - 40) = cCap by omega] at h3
        have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
        rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
      have hSp' : ∀ q c, ext' q = some c →
          q = stRaw ∨ q = envRaw ∨ (ed'.es ≠ 0#64 ∧ q = ed'.es) ∨
          v2TcCacheBufs td' q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
          (∀ mF, F_out mF → q ∈ mF) := by
        intro q c hq
        rcases hSp1 q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, rfl⟩ | hT | hF
        · exact absurd rfl h0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hT)))
        · have hqF : q ∈ mF' := hF mF' rfl
          obtain ⟨mC, mRest1, hu1, _, hC, hR1⟩ := sep_iff.mp hmFReg
          rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF
          rcases hqF with hqC | hqR1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (dl_live_in_region_eq (by fperm hm1 : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
                _) m1)
                hCtxE' hq ⟨mC, hC, hqC⟩).1)))))
          · obtain ⟨mO, mH1, hu2, _, hO, hH1⟩ := sep_iff.mp hR1; subst hH1
            rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqR1
            rcases hqR1 with hqO | hqH
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (dl_live_in_region_eq (by fperm hm1 :
                  (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ _) m1)
                  hOpsE' hq ⟨mO, hO, hqO⟩).1))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqH))))
      exact ⟨H', ext', ex, hBag, ed', td', le, errSlot', hleR, hrtNe, hctxNe, hopsNe, hops48,
        ⟨hEnv1, hAr1⟩, ⟨hTc1, hNg1⟩,
        v2HeapInv_weaken (fun q => by dsimp only [R0, bagAdd]; omega) hInv1,
        mH, ⟨dl_mvBlkMem_mono hleH hKeepH hBlk, hCtxE', hOpsE', hSE'⟩, hSp', hm1'⟩

public section

/-- **Master Mode-V Kissat Per-Declaration Aligned Total Safety (`v2AlignMvDeclStepSafe`):**
discharges `lkSfV2CheckDeclHooksSpec` over `v2MvBlkMem + v2AlignEnvInv + v2AlignTcInv + v2HeapInv`
for ANY declaration `d` with **ZERO `hTc4`, ZERO `hInd`, ZERO `hΓ1b`, ZERO `hCacheWfBridge`,
ZERO `hJitExec`, ZERO `hCbMiss`, ZERO `hNb5Safe`**! -/
theorem v2AlignMvDeclStepSafe
    {semL2 semL2Plain : Env → Env} {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat}
    {semAt semAtP : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_inner Ψ_tc Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM1 : ∀ p a b, SpecMono (Ψ_tc p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_inner p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2Plain (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt blk envRaw stRaw declPtr pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mTbl mOut : Mem 64}
    {d : LkDecl} {H : LkHeapMap} {ext : AllocMap} {rest ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {mH m : Mem 64} {Q : Post [i32]}
    (hTbl : SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hCb0 : pCb ≠ 0#64)
    (hCb : ∀ xs m Q X,
      (m.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2Plain ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X) →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ {g as bs p xs m Q X},
        ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
         (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
        sfV2AdTcEnv ro Ψ_tc semL2
          (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
          g as bs xs m Q (fun _ _ _ _ => False) →
        Ψ_ad p as bs xs m Q X) ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hrtNe : rt ≠ 0#64) (hDeclNe : declPtr ≠ 0#64)
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hTc : v2AlignTcInv (H, ext) stRaw envRaw td)
    (hInv : v2HeapInv H (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))))
    (hDecl : LiveDeclIn H declPtr d) (hrootD : 0 < rest declPtr)
    (hClR : LkMpzAllocClosedOn H (rcSupp rest))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (H, ext) hBag mH)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td (Eq mH))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH) m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag)
        (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData) (mH' m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp rest)) H H' →
      v2AlignEnvInv (H', ext') envRaw ed' → v2AlignTcInv (H', ext') stRaw envRaw td' →
      v2HeapInv H' (bagAdd ex' (bagAdd ed'.bag (bagAdd td'.bag (bagAdd hBag' rest)))) →
      LkMpzAllocClosedOn H' (rcSupp rest) →
      v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
        (H', ext') hBag' mH' →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mH') →
      (∀ q c, (q = stRaw ∨ q = envRaw) → ext q = some c → ext' q = some c) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
        ed'.mem (H', ext') envRaw ⋆ td'.mem (H', ext') stRaw rt 0#64 envRaw ⋆
        Eq mH') m' → Q (rc, ()) m') :
    lkSfV2CheckDeclHooksSpec ro v2DeclDepthNoMDataSpec v2CheckStd3DeclSpec
      c0MheapMallocSpec c0MheapFreeSpec (v2EnvAddDeclNonIndSpec Ψ_ad)
      (rt, 0#64, stRaw, declPtr, 1#32, blk + 400#64, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2CheckDeclHooksSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hTc.1.1⟩)]
  have hmCells0 : ∃ R0, (cell64 (stRaw + 16#64) envRaw ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ R0) m := by
    have h1 := LkDecodeEnvData.upEnv_zero (by fperm hm : (ed.mem (H, ext) envRaw ⋆ _) m)
    obtain ⟨mT, mR, huT, hdT, hT, hR⟩ := sep_iff.mp (by fperm hm :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
    have hUp := LkDecodeEnvData.upEnv_zero (by fperm hR : (ed.mem (H, ext) envRaw ⋆ _) mR)
    obtain ⟨Ru, hmu⟩ := hUp
    unfold LkDecodeTcStateData.mem at hT
    have h2 := sep_iff.mpr ⟨mT, mR, huT, hdT, hT, hmu⟩
    exact ⟨_, by fperm h2⟩
  obtain ⟨R0, hmR0⟩ := hmCells0
  refine ⟨envRaw, 0#64, R0, by rw [ite_eq_right hEnv.1.1]; exact hmR0, ?_⟩
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1.1, not_or.mpr ⟨hDeclNe, by decide⟩⟩)]
  -- Step 1: `v2DeclDepthNoMDataSpec`
  dsimp only [lkCps, v2DeclDepthNoMDataSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hDeclNe, by decide⟩⟩)]
  have hClD : LkMpzAllocClosedOn H (Eq declPtr) :=
    dl_mpzClosed_anti (fun q hq => by subst hq; exact hrootD) hClR
  refine ⟨H, ext, bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest))), d,
    ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH,
    hInv, hDecl, hClD, by fperm hm, fun gd m0a _ _ hm0a => ?_⟩
  by_cases hgd2 : gd = 2#32
  · rw [ite_eq_left hgd2]
    exact hQ 15#32 H ext ex hBag ed td mH m0a (LkHeapLeOn.refl _ H) hEnv hTc hInv hClR hBlk hSp
      (fun _ _ _ h => h) (by fperm hm0a)
  rw [ite_eq_right hgd2]
  by_cases hgd0 : gd = 0#32
  · rw [ite_eq_left hgd0]
    exact hQ 13#32 H ext ex hBag ed td mH m0a (LkHeapLeOn.refl _ H) hEnv hTc hInv hClR hBlk hSp
      (fun _ _ _ h => h) (by fperm hm0a)
  rw [ite_eq_right hgd0]
  -- Step 2: `v2CheckStd3DeclSpec`
  dsimp only [lkCps, v2CheckStd3DeclSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨hEnv.1.1, hDeclNe⟩⟩)]
  let restS3 := bagAdd ex (bagAdd td.bag (bagAdd hBag rest))
  have hInvS3 : v2HeapInv H (bagAdd ed.bag restS3) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInv
  have hFrS3 : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH)) := by
    have h0 := v2ExtFramed_of_split (H := H) (rt := rt) (pool := 0#64) hSp
    intro q c hqc mx hmx
    exact h0 q c hqc mx (by fperm hmx)
  refine ⟨H, ext, restS3, ed, d, td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH,
    hEnv, hDecl, hInvS3, hFrS3, fun _ => hClD, by fperm hm0a,
    fun s3 H1 m0b _ hSup1 hleS3 hEnv1 hInvS3' hm0b => ?_⟩
  have hleRest1 : LkHeapLeOn (HeapReach H (rcSupp rest)) H H1 :=
    hleS3.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleH1 : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H1 :=
    hleS3.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hleTd1 : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H1 :=
    hleS3.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, restS3, bagAdd] at hq ⊢; omega
  have hTc1 : v2AlignTcInv (H1, ext) stRaw envRaw td := dl_alignTc_heap_mono hleTd1 hTc
  have hBlk1 := dl_mvBlkMem_mono hleH1 (fun _ _ _ h => h) hBlk
  have hClR1 := lkMpzAllocClosedOn_mono hleRest1 hClR
  have hInv1 : v2HeapInv H1 (bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [restS3, bagAdd]; omega) hInvS3'
  have hm0b' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      ed.mem (H1, ext) envRaw ⋆ td.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mH) m0b := by
    have h1 := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
      (fun _ hx => lkDecodeTcStateData_preserve_on (stA := (H, ext)) (stB := (H1, ext)) hx
        fun _ _ _ _ h => h) (by fperm hm0b)
    fperm h1
  by_cases hs3_2 : s3 = 2#32
  · rw [ite_eq_left hs3_2]
    exact hQ 15#32 H1 ext ex hBag ed td mH m0b hleRest1 hEnv1 hTc1 hInv1 hClR1 hBlk1 hSp
      (fun _ _ _ h => h) hm0b'
  rw [ite_eq_right hs3_2]
  by_cases hs3_0 : s3 = 0#32
  · rw [ite_eq_left hs3_0]
    exact hQ 13#32 H1 ext ex hBag ed td mH m0b hleRest1 hEnv1 hTc1 hInv1 hClR1 hBlk1 hSp
      (fun _ _ _ h => h) hm0b'
  rw [ite_eq_right hs3_0]
  -- Step 3: `c0_mheap_malloc` `ctxRaw` (40 B) and `opsRaw` (56 B)!
  refine lkTwoZoneExt_malloc_buf (by fperm hm0b') fun ctxRaw m1 hresC => ?_
  rcases hresC with ⟨rfl, hm1⟩ |
    ⟨cCap, hCtxNe, _, hc40, _, _, _, hcFit, hCtxNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hQ 15#32 H1 ext ex hBag ed td mH m1 hleRest1 hEnv1 hTc1 hInv1 hClR1 hBlk1 hSp
      (fun _ _ _ h => h) (by fperm hm1)
  dsimp only; rw [ite_eq_right hCtxNe]
  rw [show (40#64 : BitVec 64).toNat = 40 from rfl] at hc40
  let extC := ext.insert ctxRaw cCap
  have hKeepC : ∀ q c, ext q = some c → extC q = some c := fun q c hq => by
    have hne : q ≠ ctxRaw := fun he => by rw [he, hCtxNone] at hq; cases hq
    exact by dsimp only [extC]; rw [AllocMap.insert_ne _ hne]; exact hq
  -- Malloc `opsRaw` (56 B)
  refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun opsRaw m2 hresO => ?_
  rcases hresO with ⟨rfl, hm2⟩ |
    ⟨oCap, hOpsNe, _, ho56, _, _, _, hoFit, hOpsNone, _, hm2⟩
  · -- OOM on `opsRaw`: free `ctxRaw` and return `15#32`!
    dsimp only; rw [ite_eq_left rfl]
    have hEraseC : extC.erase ctxRaw = ext := by
      funext q; by_cases hq : q = ctxRaw
      · subst hq; simp [extC, AllocMap.erase, hCtxNone]
      · simp [extC, AllocMap.erase, hq]
    have hFrFreeC : LkExtFramed ext (ed.mem (H1, ext) envRaw ⋆
        (td.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mH)) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H1) (rt := rt) (pool := 0#64) hSp q c hq mx (by fperm hmx)
    refine lkTwoZoneExt_free_buf (ext := extC) (cap := cCap) hCtxNe (by omega)
      (AllocMap.insert_self ext ctxRaw cCap)
      (by rw [hEraseC]; exact hFrFreeC)
      (by dsimp only [extC]; fperm hm2) fun m3 hm3 => ?_
    rw [hEraseC] at hm3
    exact hQ 15#32 H1 ext ex hBag ed td mH m3 hleRest1 hEnv1 hTc1 hInv1 hClR1 hBlk1 hSp
      (fun _ _ _ h => h) (by fperm hm3)
  dsimp only; rw [ite_eq_right hOpsNe]
  rw [show (56#64 : BitVec 64).toNat = 56 from rfl] at ho56
  let extCO := extC.insert opsRaw oCap
  have hKeepCO : ∀ q c, ext q = some c → extCO q = some c := fun q c hq => by
    have h1 := hKeepC q c hq
    have hne : q ≠ opsRaw := fun he => by dsimp only [extC] at h1; rw [he, hOpsNone] at h1; cases h1
    exact by dsimp only [extCO]; rw [AllocMap.insert_ne _ hne]; exact h1
  have hCtxNeOps : ctxRaw ≠ opsRaw := fun he => by
    rw [← he] at hOpsNone; simp [AllocMap.insert_self] at hOpsNone
  have hCtxE_CO : extCO ctxRaw = some cCap := by
    dsimp only [extCO]; rw [AllocMap.insert_ne _ hCtxNeOps]; exact AllocMap.insert_self _ _ _
  have hOpsE_CO : extCO opsRaw = some oCap := AllocMap.insert_self _ _ _
  have hOps48 : opsRaw + 48#64 ≠ 0#64 := by
    intro h; have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
  -- Split `region ctxRaw cCap` -> `lkSfCtxMem ⋆ slack` and `region opsRaw oCap` ->
  -- `lkAddDeclTcOpsMem ⋆ slack`!
  obtain ⟨pChk, pES, pIP, pDE, pAI, hRoMatch⟩ := hAdOps
  obtain ⟨hAINe, hΨAd, hΨAI⟩ := hAdRo hRoMatch
  have hm2a := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
    (by omega) (by omega) (by fperm hm2 : (region ctxRaw cCap ⋆ _) m2)
  have hm2b := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
    (by omega) (by omega) (by fperm hm2a : (region opsRaw oCap ⋆ _) m2)
  obtain ⟨mC40, mRC40, huC40, hdC40, hC40, hRC40⟩ := sep_iff.mp (by fperm hm2b :
    (region ctxRaw 40 ⋆ _) m2)
  obtain ⟨c0, c1, c2, c3, c4, c5, hmC40⟩ := dl_region40_to_ctx hC40
  have hm2c := sep_iff.mpr ⟨mC40, mRC40, huC40, hdC40, hmC40, hRC40⟩
  obtain ⟨mO56, mRO56, huO56, hdO56, hO56, hRO56⟩ := sep_iff.mp (by fperm hm2c :
    (region opsRaw 56 ⋆ _) m2)
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hmO56⟩ := dl_region56_to_ops hO56
  have hm2d := sep_iff.mpr ⟨mO56, mRO56, huO56, hdO56, hmO56, hRO56⟩
  refine ⟨pChk, pES, pIP, pDE, pAI, c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
    LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆ ed.mem (H1, ext) envRaw ⋆
    td.mem (H1, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56),
    hRoMatch, by fperm hm2d, fun m3 hm3 => ?_⟩
  -- Pack `v2AdAlignRunMem` and call `v2AddDeclNonInd_preserves_align`!
  let HookInv : DecodeSt → Bag → Mem 64 → Prop := fun st hB mHx =>
    v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      st hB mHx ∧ st.2 ctxRaw = some cCap ∧ st.2 opsRaw = some oCap ∧
    (∀ q c, (q = stRaw ∨ q = envRaw) → ext q = some c → st.2 q = some c)
  let F_out : Mem 64 → Prop :=
    region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)
  have hEnvCO : v2AlignEnvInv (H1, extCO) envRaw ed := hEnv1
  have hTcCO : v2AlignTcInv (H1, extCO) stRaw envRaw td := hTc1
  have hSpCO : ∀ q c, extCO q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF) := by
    intro q c hq
    by_cases hqo :
      q = opsRaw; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqo))))))
    by_cases hqc : q = ctxRaw; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hqc)))))
    dsimp only [extCO, extC] at hq
    rw [AllocMap.insert_ne _ hqo, AllocMap.insert_ne _ hqc] at hq
    rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | ⟨hne, rfl⟩ | hT | hF
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hT)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF mH rfl)))))
  have hm3' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
      ed.mem (H1, extCO) envRaw ⋆ td.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out) m3 := by
    have hE := sep_mono (P := ed.mem (H1, ext) envRaw)
      (fun _ h => lkDecodeEnvData_preserve_on (stA := (H1, ext)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩)
      (by fperm hm3)
    have hT := sep_mono (P := td.mem (H1, ext) stRaw rt 0#64 envRaw)
      (fun _ h => lkDecodeTcStateData_preserve_on (stA := (H1, ext)) (stB := (H1, extCO)) h
        fun q _ tk _ hl => ⟨hKeepCO q tk hl.1, hl.2⟩)
      (by fperm hE)
    dsimp only [F_out]; fperm hT
  have hRun3 : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 extCO ex hBag ed td 0#32 0#32 m3 :=
    ⟨hrtNe, hCtxNe, hOpsNe, hOps48, hEnvCO, hTcCO, hInv1, mH,
     ⟨dl_mvBlkMem_mono (LkHeapLeOn.refl _ H1) (fun q c _ h => hKeepCO q c h) hBlk1,
      hCtxE_CO, hOpsE_CO, fun q c _ h => hKeepCO q c h⟩, hSpCO, hm3'⟩
  have hHookMono : ∀ {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mHx : Mem 64},
      LkHeapLeOn (HeapReach HA (rcSupp (bagAdd hB bagEmpty))) HA HB →
      (∀ q c, (q ∈ mHx ∨ q = ctxRaw ∨ q = opsRaw ∨ q = stRaw ∨ q = envRaw) →
        extA q = some c → extB q = some c) →
      (∀ q c, q ∈ mHx → extB q = some c → extA q = some c) →
      HookInv (HA, extA) hB mHx → HookInv (HB, extB) hB mHx := by
    intro HA HB extA extB hB mHx hle hK _ ⟨hM, hC, hO, hSE⟩
    exact ⟨dl_mvBlkMem_mono (hle.anti fun _ => heapReach_mono_roots fun q hq => by
        dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) (fun q c hq => hK q c (Or.inl hq)) hM,
      hK ctxRaw cCap (Or.inr (Or.inl rfl)) hC, hK opsRaw oCap (Or.inr (Or.inr (Or.inl rfl))) hO,
      fun q c hq h0 => hK q c (Or.inr (Or.inr (Or.inr hq))) (hSE q c hq h0)⟩
  have hDecl1 : LiveDeclIn H1 declPtr d :=
    liveDeclIn_mono_on hleRest1 (heapClosed_reach _ _) (TwoZoneReach.root hrootD) hDecl
  have hSupD : SfSupportedDecl d := by
    have ⟨h1, h2⟩ := hSup1 hs3_0 hs3_2
    cases d <;> simp [SfSupportedDecl] at *
  have hTc4 := dl_mv_tc4_safe (rt := rt) (blk := blk) (envRaw := envRaw) (stRaw := stRaw)
    (pAI := pAI) (pExec := pExec) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (blkCap := blkCap) (pinCap := pinCap) (pes := pes) (mvM := mvM) (ext0 := ext0) (extSE := ext)
    (mOut := mOut)
    api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb hCkM hDqM
    hTbl hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hc40 hcFit ho56 hoFit hCb hΨAd
  have hAdd := v2AddDeclNonInd_preserves_align hHookMono hSupD (fun _ h => by simp [bagEmpty] at h)
    ⟨hDeclNe, hDecl1⟩ hrootD hTc4
    (fun _ _ _ _ _ => dl_mv_ind_safe (extSE := ext) api ro Ψ_ind Ψ1b Ψ_ad hnd hB hAINe hc40 hcFit
      ho56 hoFit hΨAI hDeclNe hDecl1 hrootD hRun3) hRun3
  refine v2EnvAddDeclNonIndSpec_mono (Ψ := Ψ_ad) _ _ _ _ _ _ hAdd fun ⟨rc, ⟨⟩⟩ m4
    ⟨H2, ext2, ex2, hBag2, ed2, td2, le2, es2, hle12, hRun4⟩ => ?_
  -- Step 4: free `opsRaw` and `ctxRaw` via `dl_free_co_generic`!
  rcases hRun4 with ⟨_, _, _, _, hEnv2, hTc2, hInv2, mH2, ⟨hBlk2, hCtxE2, hOpsE2, hSE2⟩, hSp2, hm4⟩
  have hSp2' : ∀ q c, ext2 q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed2.es ≠ 0#64 ∧ q = ed2.es) ∨
      v2TcCacheBufs td2 q = some c ∨ q = ctxRaw ∨ q = opsRaw ∨ q ∈ mH2 := by
    intro q c hq
    rcases hSp2 q c hq with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
    · have hmReg4 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
          (region ctxRaw cCap ⋆ region opsRaw oCap ⋆
            (ed2.mem (H2, ext2) envRaw ⋆ td2.mem (H2, ext2) stRaw rt 0#64 envRaw ⋆
              Eq mH2))) m4 := by
        have h1 := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le2 0#32)
          (fun _ h => dl_ctx_to_region40 h) (by fperm hm4)
        have h2 := sep_mono
          (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw es2 0#32)
          (fun _ h => dl_ops_to_region56 h) (by fperm h1)
        have h3 := dl_reg_join (a := ctxRaw) (n1 := 40) (n2 := cCap - 40) (by omega) (by fperm h2)
        rw [show 40 + (cCap - 40) = cCap by omega] at h3
        have h4 := dl_reg_join (a := opsRaw) (n1 := 56) (n2 := oCap - 56) (by omega) (by fperm h3)
        rw [show 56 + (oCap - 56) = oCap by omega] at h4; fperm h4
      obtain ⟨mF4, _, _, _, hmF4, _⟩ := sep_iff.mp (by fperm hm4 : (F_out ⋆ _) m4)
      have hqF4 : q ∈ mF4 := h8 mF4 hmF4
      obtain ⟨mCs, mOs, huF, _, hCs, hOs⟩ := sep_iff.mp hmF4
      rw [← huF, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hqF4
      rcases hqF4 with hqC | hqO
      · obtain ⟨mC, _, _, _, hC, _⟩ := sep_iff.mp (by fperm hmReg4 : (region ctxRaw cCap ⋆ _) m4)
        have hqInC : q ∈ mC := by
          have h0 := dl_region_split (p := ctxRaw) (n1 := 40) (n2 := cCap - 40) (n := cCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hC)
          rw [sep_emp] at h0; obtain ⟨_, mCs', hu', _, _, hCs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hCs' q).mpr ((region_mem_iff hCs q).mp hqC)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hCtxE2 hq ⟨mC, hC, hqInC⟩).1))))
      · obtain ⟨mO, _, _, _, hO, _⟩ := sep_iff.mp (by fperm hmReg4 : (region opsRaw oCap ⋆ _) m4)
        have hqInO : q ∈ mO := by
          have h0 := dl_region_split (p := opsRaw) (n1 := 56) (n2 := oCap - 56) (n := oCap)
            (by omega) (by omega) (R := emp) (by rw [sep_emp]; exact hO)
          rw [sep_emp] at h0; obtain ⟨_, mOs', hu', _, _, hOs'⟩ := sep_iff.mp h0
          rw [← hu', ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; right
          exact (region_mem_iff hOs' q).mpr ((region_mem_iff hOs q).mp hqO)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (dl_live_in_region_eq hmReg4 hOpsE2 hq ⟨mO, hO, hqInO⟩).1)))))
  refine dl_free_co_generic (F_extra := emp) hCtxNe hOpsNe hc40 hcFit ho56 hoFit hCtxE2 hOpsE2
    hSp2' hEnv2 hTc2 (by rw [sep_emp]; fperm hm4)
    fun m6 hKeepF hEnv3 hTc3 hSp3 hm6 => ?_
  have hle02 := lkHeapLeOn_reach_trans hleRest1 hle12
  exact hQ rc H2 _ ex2 hBag2 ed2 td2 mH2 m6 hle02 hEnv3 hTc3 hInv2
    (lkMpzAllocClosedOn_mono hle12 hClR1)
    (dl_mvBlkMem_mono (LkHeapLeOn.refl _ H2) (fun q c hq hqc => hKeepF q c hq hqc) hBlk2)
    hSp3
    (fun q c hq h0 => by
      have hneC : q ≠ ctxRaw := fun he => by rw [he, hCtxNone] at h0; cases h0
      have hneO : q ≠ opsRaw := fun he => by
        have h1 := hKeepC q c h0; dsimp only [extC] at h1; rw [he, hOpsNone] at h1; cases h1
      rw [AllocMap.erase_ne _ hneC, AllocMap.erase_ne _ hneO]
      exact hSE2 q c hq h0)
    (by rw [sep_emp] at hm6; fperm hm6)

end
#assert_std3 v2AlignMvDeclStepSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStep
