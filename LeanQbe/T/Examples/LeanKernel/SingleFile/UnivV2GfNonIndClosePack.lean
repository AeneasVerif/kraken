/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion Non-Inductive Closure — Shard 1a: Exact-Pin Mode-V 4-Adapter Safety
(`SingleFile/UnivV2GfNonIndClosePack`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Exports **`gfNi_mv_tc4_safe_pin`**: discharges ALL `4` real compiled LIVE Mode-V Kissat
(`hooks = blk + 400#64 ≠ 0#64`) V2 TC adapters on `v2AdAlignRunMem` via
`v2DrvMvCtx_4adapters_Γ1b_unsync`, preserving exact `ed' = { ed with qi := qi', upGen := upGen' }`
with `(qi' &&& 1#32) = (ed.qi &&& 1#32)` and UNMASKED
`LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H'`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePack

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.AddDeclProofs
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclIndWpBase (region_mem_iff)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivMpzBoundLeBase (allocMapUnion_none_iff)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2DriverWpLoop (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignEnvInv_mono)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2LoopAlignDriverAd4 (v2DrvMvCtxRunMemUnsync v2DrvMvCtx_4adapters_Γ1b_unsync)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GfNonIndClosePack leaked arch imports: {arch.toList}"

private theorem pk_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem pk_tcBufs_sub_ext {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {mT : Mem 64}
    (hmT : td.mem (H, ext) stRaw rt pool envRaw mT) :
    ∀ p cp, v2TcCacheBufs td p = some cp → ext p = some cp := by
  unfold LkDecodeTcStateData.mem at hmT
  obtain ⟨mc0, mR0, _, _, hmc0, hmR0⟩ := sep_iff.mp (by fperm hmT :
    (td.c0.mem (H, ext) (stRaw + 40#64) ⋆ _) mT)
  obtain ⟨mc1, mR1, _, _, hmc1, hmR1⟩ := sep_iff.mp (by fperm hmR0 :
    (td.c1.mem (H, ext) (stRaw + 64#64) ⋆ _) mR0)
  obtain ⟨mc2, mR2, _, _, hmc2, hmR2⟩ := sep_iff.mp (by fperm hmR1 :
    (td.c2.mem (H, ext) (stRaw + 88#64) ⋆ _) mR1)
  obtain ⟨mc3, mR3, _, _, hmc3, hmR3⟩ := sep_iff.mp (by fperm hmR2 :
    (td.c3.mem (H, ext) (stRaw + 112#64) ⋆ _) mR2)
  obtain ⟨mc4, mR4, _, _, hmc4, hmR4⟩ := sep_iff.mp (by fperm hmR3 :
    (td.c4.mem (H, ext) (stRaw + 136#64) ⋆ _) mR3)
  obtain ⟨ms0, mR5, _, _, hms0, hmR5⟩ := sep_iff.mp (by fperm hmR4 :
    (td.s0.mem (H, ext) (stRaw + 160#64) ⋆ _) mR4)
  obtain ⟨ms1, _, _, _, hms1, _⟩ := sep_iff.mp (by fperm hmR5 :
    (td.s1.mem (H, ext) (stRaw + 184#64) ⋆ _) mR5)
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
        match tok with | some v => AllocMap.insert am x v | none => am) y = some cy →
      ext y = some cy := fun am x tok hA hX y cy hy => by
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

private theorem pk_envPin_repack_exact {H H' : LkHeapMap} {ext ext' : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {mEd mEnv' mEd' : Mem 64}
    (hwfH' : LkHeapWf H') (hleE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H')
    (hKeepEs : ed.es ≠ 0#64 → ∀ c, ext ed.es = some c → ext' ed.es = some c)
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hmEd : ed.mem (H, ext) envRaw mEd)
    (hPin : dl_envPin ed envRaw mEnv')
    (hmEd' : (Eq mEnv' ⋆ (if ed.es = 0#64 then emp
      else match ed.tokEs with
           | some allocSz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) allocSz
           | none => fun _ => False)) mEd') :
    ∃ ed' : LkDecodeEnvData,
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) ∧
      v2AlignEnvInv (H', ext') envRaw ed' ∧ ed'.mem (H', ext') envRaw mEd' := by
  obtain ⟨qi', upGen', hqiEq, hmE'⟩ := hPin
  let ed' : LkDecodeEnvData := { ed with qi := qi', upGen := upGen' }
  refine ⟨ed', rfl, rfl, rfl, rfl, rfl, hqiEq, v2AlignEnvInv_mono hEnv hwfH' hleE, ?_⟩
  unfold LkDecodeEnvData.mem at hmEd ⊢; dsimp only [ed']
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hmE' hmEd' ⊢
    rw [sep_emp] at hmEd'; subst hmEd'
    exact ⟨(hEnv.1.2.1 hes).2.2.2.1, (hEnv.1.2.1 hes).2.2.2.2, hmE'⟩
  · rw [ite_eq_right hes] at hmEd hmE' hmEd' ⊢
    obtain ⟨_, _, _, _, _, htokEq, hsl, _⟩ := hEnv.1.2.2 hes
    rw [htokEq] at hmEd hmEd' ⊢
    obtain ⟨_, hRaw, _⟩ := hmEd
    obtain ⟨hExtC, hne, hle, hb1, hb2⟩ := hRaw
    refine ⟨hsl, ⟨hKeepEs hes _ hExtC, hne, hle, hb1, hb2⟩, ?_⟩
    have h1 := sep_mono (fun _ he => he ▸ hmE') hmEd'
    fperm h1

private theorem pk_mv_tc4_unpack_pin {ro : RoState}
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
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
      ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) ∧
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv (bagAdd R_ad' rest) F_out H' ext' ex' (bagAdd mvTc'.bag mvRoots)
        ed' td' le errOut m' := by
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
      exfalso; dsimp only [rawOuter] at hq; split at hq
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
            exact ⟨dl_cell64_base hCell, pk_sep_mem_of_left hCs hC⟩
          rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
        · obtain ⟨mM, mR, _, hd0, hM, hR⟩ := sep_iff.mp (by fperm hm' :
            (mvTc'.mem (H', ext') blk rt 0#64 mvEnv' ⋆ (univPinArrayMem q pes ⋆ _)) m')
          have hm0 : q ∈ mM.inter mR := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
            exact ⟨hSubMv' q cb hmb mM hM,
              pk_sep_mem_of_left hR fun _ hP => dl_pins_base (by omega) hP⟩
          rw [hd0] at hm0; exact ExtHashMap.not_mem_empty hm0
        · obtain ⟨mM, mR, _, hd0, hM, hR⟩ := sep_iff.mp (by fperm hm' :
            (mvTc'.mem (H', ext') blk rt 0#64 mvEnv' ⋆ (Eq mOut ⋆ _)) m')
          have hm0 : q ∈ mM.inter mR := by
            rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
            exact ⟨hSubMv' q cb hmb mM hM, pk_sep_mem_of_left hR fun _ he => he ▸ hO⟩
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
  obtain ⟨ed', hBagEd', hEsEd', hSlEd', hTlEd', hVerEd', hqiEq, hEnv', hMemEd'⟩ :=
    pk_envPin_repack_exact hInv'.1.1 hleEd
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
          (pk_sep_mem_of_left (by fperm hmH' : (mvTc'.mem (H', ext') blk rt 0#64 mvEnv' ⋆ _) mH')
            fun _ hM => dl_tc_cacheBufs_mem hMvTc'.1 hmb hM)))))
      | none =>
        rw [hmb] at hq
        cases ho : rawOuter q with
        | some co =>
          dsimp only [rawOuter] at ho; split at ho
          · rename_i hcond; rcases hcond with rfl | rfl | hO
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (pk_sep_mem_of_left
                  (by fperm hmH' : (mvTc'.mem (H', ext') q rt 0#64 mvEnv' ⋆ _) mH')
                  fun _ hM => dl_tc_mem_base hM)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (pk_sep_mem_of_left (by fperm hmH' : (univPinArrayMem q pes ⋆ _) mH')
                  fun _ hP => dl_pins_base (by omega) hP)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (pk_sep_mem_of_left (by fperm hmH' : (Eq mOut ⋆ _) mH')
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
  refine ⟨ed', hBagEd', hEsEd', hSlEd', hTlEd', hVerEd', hqiEq, hrtNe, hctxNe, hopsNe, hops48,
    hEnv', hTc', hInvOut, mH',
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

private theorem pk_mv_tc4_pack_pin {ro : RoState}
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
            ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
            ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) ∧
            v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
              HookInv (bagAdd R_ad' rest) F_out H' ext' ex' (bagAdd mvTc'.bag mvRoots)
              ed' td' le errOut m') := by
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
  have hmUnp : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ Eq mEnv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
      region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆
      region (opsRaw + 56#64) (oCap - 56) ⋆ F_outer) m := by
    have h1 := sep_iff.mpr ⟨mEd, mRemEd, huEd, hdEd, sep_iff.mpr ⟨mEnv, mSl, huES, hdES, rfl, rfl⟩,
      hmRemEd⟩
    have h2 := sep_mono (P := Eq mH) (fun _ he => he ▸ hmH) (by fperm h1)
    dsimp only [F_out, F_outer] at h2 ⊢; fperm h2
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
    intro p c hp m1 hm1; dsimp only [rawBase] at hp; split at hp
    · rename_i hcond; rcases hcond with rfl | rfl | ⟨hne, rfl⟩
      · exact pk_sep_mem_of_left hm1 fun _ hT => dl_tc_mem_base hT
      · exact pk_sep_mem_of_left (by fperm hm1 : (Eq mEnv ⋆ _) m1) fun _ he => he ▸ hEnvIn
      · exact pk_sep_mem_of_left (by fperm hm1 : (Eq mEnv ⋆ _) m1) fun _ he => he ▸ hEsIn hne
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
    intro p c hp m1 hm1; dsimp only [rawOuter] at hp; split at hp
    · rename_i hcond; rcases hcond with rfl | rfl | hO
      · exact pk_sep_mem_of_left (by fperm hm1 : (mvTc.mem (H, ext) p rt 0#64 mvEnv ⋆ _) m1)
          fun _ hM => dl_tc_mem_base hM
      · exact pk_sep_mem_of_left (by fperm hm1 : (univPinArrayMem p pes ⋆ _) m1)
          fun _ hP => dl_pins_base (by omega) hP
      · exact pk_sep_mem_of_left (by fperm hm1 : (Eq mOut ⋆ _) m1) fun _ he => he ▸ hO
    · cases hp
  have hInCO : ∀ {p c}, A_co p = some c →
      ∀ m1, (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32) m1 → p ∈ m1 := by
    intro p c hp m1 hm1; dsimp only [A_co] at hp; split at hp
    · rename_i hcond; rcases hcond with rfl | rfl
      · exact pk_sep_mem_of_left hm1 fun _ hC => by
          unfold lkSfCtxMem at hC
          exact pk_sep_mem_of_left (by fperm hC : (cell64 p stRaw ⋆ _) _) fun _ hc =>
            dl_cell64_base hc
      · exact pk_sep_mem_of_left (by fperm hm1 : (lkAddDeclTcOpsMem p _ _ _ _ _ _ _ _ ⋆ _) m1)
          fun _ hO => by
            unfold lkAddDeclTcOpsMem at hO
            exact pk_sep_mem_of_left (by fperm hO : (cell64 p pChk ⋆ _) _)
              fun _ hc => dl_cell64_base hc
    · cases hp
  have hDisjRC : ∀ p, rawBase p = none ∨ v2TcCacheBufs td p = none := fun p => by
    cases hr : rawBase p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases hc : v2TcCacheBufs td p with
      | none => exact Or.inr rfl
      | some c2 =>
        dsimp only [rawBase] at hr; split at hr
        · rename_i hcond; rcases hcond with rfl | rfl | ⟨hne, rfl⟩
          · exfalso
            obtain ⟨mTd, _, _, _, hTd, _⟩ := sep_iff.mp (by fperm hmUnp :
              (td.mem (H, ext) p rt 0#64 envRaw ⋆ _) m)
            obtain ⟨hCsW, hBufEq, _, hmCs⟩ :=
              UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc.1 hTd
            have hC := UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := p) hCsW p c2
              (by rw [hBufEq]; exact hc)
            obtain ⟨mCell, mCs, _, hd0, hCell, hCs⟩ := sep_iff.mp (by fperm hmCs :
              (cell64 p rt ⋆ ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem p ⋆ _)) mTd)
            have hm0 : p ∈ mCell.inter mCs := by
              rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
              exact ⟨dl_cell64_base hCell, pk_sep_mem_of_left hCs hC⟩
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
        | some cb => exact hSepNotBoth (by fperm hmUnp) (hInMvBuf hmb) (hInTdBuf hc)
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
    exact pk_tcBufs_sub_ext hTd
  have hSubMv : ∀ q c, v2TcCacheBufs mvTc q = some c → ext q = some c := by
    obtain ⟨mMv, _, _, _, hMv, _⟩ := sep_iff.mp (by fperm hmUnp :
      (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) m)
    exact pk_tcBufs_sub_ext hMv
  have hExtEq : ext = allocMapUnion (allocMapUnion rawBase
      (allocMapUnion (allocMapUnion (v2TcCacheBufs mvTc) rawOuter) (v2TcCacheBufs td))) A_co := by
    funext q; cases hq : ext q with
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
      symm; rcases hCase with h1 | h2 | h3 | h4 | h5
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
            exact pk_sep_mem_of_left h1 fun _ he => he ▸ hO)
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
      pk_mv_tc4_unpack_pin h632 hFitB hBlkE hPin32 hFitP hPinE hOutE hCtxE hOpsE hSE hEnv hmEd
        hmSl hleER hRun'

public section

/-- **Real-Driver Mode-V Kissat 4-Adapter Memory Safety with Exact `ed` Pin
(`gfNi_mv_tc4_safe_pin`):**
discharges ALL `4` real compiled V2 TC adapters (`check`, `ensure_sort`, `is_prop`, `is_def_eq`)
on `v2AdAlignRunMem` with live `hooks = blk + 400#64 ≠ 0#64`, arbitrary stale `td.envVer`,
arbitrary `cCap ≥ 40` / `oCap ≥ 56`, UNMASKED `LkHeapLeOn`, and exact `ed' = { ed with qi := qi',
upGen := upGen' }` with `(qi' &&& 1#32) = (ed.qi &&& 1#32)`! -/
theorem gfNi_mv_tc4_safe_pin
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
    (∀ {rest : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H e eV → HeapReach H (fun q => 0 < rest q) e →
      LiveLpsIn H lp lpsV → HeapReach H (fun q => 0 < rest q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m →
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rV : LkExpr, LiveExprIn H' r rV) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {se oe : BitVec 64} {seV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i64]},
      LiveExprIn H se seV → HeapReach H (fun q => 0 < rest q) se →
      (oe = 0#64 ∨ (∃ oeV : LkExpr, LiveExprIn H oe oeV) ∧ HeapReach H (fun q => 0 < rest q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m →
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ uV : LkLevel, LiveExprIn H' r (.sort uV)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {ty : BitVec 64} {tyV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H ty tyV → HeapReach H (fun q => 0 < rest q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m →
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) ∧
    (∀ {rest : Bag} {t s : BitVec 64} {tV sV : LkExpr} {safety le errSlot : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
        {td : LkDecodeTcStateData} {m : Mem 64} {Q : Post [i32]},
      LiveExprIn H t tV → HeapReach H (fun q => 0 < rest q) t →
      LiveExprIn H s sV → HeapReach H (fun q => 0 < rest q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H ext ex hBag ed td le errSlot m →
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False)) := by
  intro HookInv F_out
  let mvRoots : Bag := sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rest e lp eV lpsV safety le errSlot H ext ex hBag ed td m Q he hRe hlp hRlp hRun hCont
    obtain ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, hDrv, hUnp⟩ :=
      pk_mv_tc4_pack_pin hTbl hc40 hcFit ho56 hoFit hRun
    refine (v2DrvMvCtx_4adapters_Γ1b_unsync (R_env := bagAdd ed.bag rest) (rest := mvRoots)
      (rawBase := rawBase) (rawOuter := rawOuter) (A_co := A_co) (mTbl := mTbl)
      (envPin := dl_envPin ed envRaw) api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb
      hCkM hDqM (dl_envPin_closed ed envRaw) hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hΨAd).1
      he (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hRe)
      hlp (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega) hRlp)
      hDrv fun r H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hLive hDrv' => ?_
    obtain ⟨ed', hBagE, hEsE, hSlE, hTlE, hVerE, hqiEq, hRun'⟩ :=
      hUnp _ H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hDrv'
    have hBagR : bagAdd (if r = 0#64 then bagEmpty else rcAdd1 bagEmpty r) rest =
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) := by
      funext q; by_cases hr : r = 0#64 <;> simp [hr, bagAdd, rcAdd1, bagEmpty, bagSingle]
    rw [hBagR] at hRun'
    exact hCont r H' ext' ex' _ ed' td' errOut m' ⟨hBagE, hEsE, hSlE, hTlE, hVerE, hqiEq⟩
      hleER hLive hRun'
  · intro rest se oe seV safety le errSlot H ext ex hBag ed td m Q hse hRse hoe hRun hCont
    obtain ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, hDrv, hUnp⟩ :=
      pk_mv_tc4_pack_pin hTbl hc40 hcFit ho56 hoFit hRun
    refine (v2DrvMvCtx_4adapters_Γ1b_unsync (R_env := bagAdd ed.bag rest) (rest := mvRoots)
      (rawBase := rawBase) (rawOuter := rawOuter) (A_co := A_co) (mTbl := mTbl)
      (envPin := dl_envPin ed envRaw) api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb
      hCkM hDqM (dl_envPin_closed ed envRaw) hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb hΨAd).2.1
      hse (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hRse)
      (hoe.imp id fun ⟨hl, hr⟩ => ⟨hl, heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hr⟩)
      hDrv fun r H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hLive hDrv' => ?_
    obtain ⟨ed', hBagE, hEsE, hSlE, hTlE, hVerE, hqiEq, hRun'⟩ :=
      hUnp _ H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hDrv'
    have hBagR : bagAdd (if r = 0#64 then bagEmpty else rcAdd1 bagEmpty r) rest =
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) := by
      funext q; by_cases hr : r = 0#64 <;> simp [hr, bagAdd, rcAdd1, bagEmpty, bagSingle]
    rw [hBagR] at hRun'
    exact hCont r H' ext' ex' _ ed' td' errOut m' ⟨hBagE, hEsE, hSlE, hTlE, hVerE, hqiEq⟩
      hleER hLive hRun'
  · intro rest ty tyV safety le errSlot H ext ex hBag ed td m Q hty hRty hRun hCont
    obtain ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, hDrv, hUnp⟩ :=
      pk_mv_tc4_pack_pin hTbl hc40 hcFit ho56 hoFit hRun
    refine (v2DrvMvCtx_4adapters_Γ1b_unsync (R_env := bagAdd ed.bag rest) (rest := mvRoots)
      (rawBase := rawBase) (rawOuter := rawOuter) (A_co := A_co) (mTbl := mTbl)
      (envPin := dl_envPin ed envRaw) api apiPlain ro Ψ_inner Ψ_tc Ψ1b Ψ_ad hnd hΨM hΨM1 hΨLe hΨNb
      hCkM hDqM (dl_envPin_closed ed envRaw) hB hBP hPresPlain hMonoPlain hPresΨ hCb0 hCb
        hΨAd).2.2.1
      hty (heapReach_mono_roots (fun q hq => by
        dsimp only [rcSupp, rcFull, bagAdd, bagEmpty] at hq ⊢; omega) hRty)
      hDrv fun res H' ext' ex' mvEnv' td' mvTc' errOut m' _ hleER hDrv' => ?_
    obtain ⟨ed', hBagE, hEsE, hSlE, hTlE, hVerE, hqiEq, hRun'⟩ :=
      hUnp _ H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hDrv'
    have hBagR : bagAdd bagEmpty rest = rest := by funext q; simp [bagAdd, bagEmpty]
    rw [hBagR] at hRun'
    exact hCont res H' ext' ex' _ ed' td' errOut m' ⟨hBagE, hEsE, hSlE, hTlE, hVerE, hqiEq⟩
      hleER hRun'
  · intro rest t s tV sV safety le errSlot H ext ex hBag ed td m Q ht hRt hs hRs hRun hCont
    obtain ⟨lkenv, rawBase, rawOuter, A_co, mvEnv, mvTc, mSl, hDrv, hUnp⟩ :=
      pk_mv_tc4_pack_pin hTbl hc40 hcFit ho56 hoFit hRun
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
    obtain ⟨ed', hBagE, hEsE, hSlE, hTlE, hVerE, hqiEq, hRun'⟩ :=
      hUnp _ H' ext' ex' mvEnv' td' mvTc' errOut m' hleER hDrv'
    have hBagR : bagAdd bagEmpty rest = rest := by funext q; simp [bagAdd, bagEmpty]
    rw [hBagR] at hRun'
    exact hCont res H' ext' ex' _ ed' td' errOut m' ⟨hBagE, hEsE, hSlE, hTlE, hVerE, hqiEq⟩
      hleER hRun'

end

#assert_std3 gfNi_mv_tc4_safe_pin

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePack
