/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbModes
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBuilders
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueProofGate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeKissat
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Proof Gates & Mode-V / 4-Arg NativeBin Callback Capstones
(`SingleFile/UnivV2AccelTcSafeCbGates`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) total memory-safety proofs for:

1. **Shared Pass-1 `(64, 128)` Proof Gates (`lkSfV2ModeVCheckProofSpec_total_safe`,
   `lkSfV2NbVerifyExpTySpec_total_safe`, `lkSfV2NbMkExpectedType_7w_total_safe`,
   `lkSfV2NbCheckProofSpec_total_safe`).**
2. **Complete V2 Mode-V Callback (`lkSfV2ModeVCb_total_safe`)** over `SfV2AccelCtxInv` supporting
   BOTH `CoreVM` AND any verified `JitWpX64` safe executor.
3. **Complete V2 4-Arg NativeBin Callback (`lkSfV2NativeBinCb_total_safe`)** on
   `[bvSolveVerifiedBin]` over `SfV2AccelCtxInv` (`nbCtx = nbTrig + 56#64`, faithful to
   `KernelV2.lean:1705,1719`), reusing MR 116 + MR 119 + Kissat unconditional!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbGates

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
open Decode Kernel KernelV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore NativeBinWp
open KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase FullWpL1Env2 FullWpL2Plain
open UnivArenaDriverWpBase (c0MheapFreeSpec_mono_d2)
open UnivSafeAddIndGlueProofGate (SfDeqAfterChkSafe)
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueBuilders UnivSafeSnapPrepBase
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivModeVRootedCbSafeBase UnivModeVRootedCbSafeGate2 UnivModeVRootedCbSafeGate4
open UnivModeVRootedCbSafeKissat UnivModeVRootedCbSafeTop
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeNb5Wp UnivV2AccelTcSafeNb5Wp2
open UnivV2AccelTcSafeModeVWp UnivV2AccelTcSafeCbCore UnivV2AccelTcSafeCbCoreVm
open UnivV2AccelTcSafeCbLifts UnivV2AccelTcSafeCbModes
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeCbGates leaked arch imports: {arch.toList}"

/-! ## 1. Shared V2 Pass-1 `(64, 128)` Proof Gate Helpers -/

private theorem cg_whnf_mem_base {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {werr uc pi cpi : BitVec 32} {m : Mem 64}
    (hm : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr uc pi
      cpi cenv cver m) : wctx ∈ m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 wctx envP ⋆
    (cell64 (wctx + 8#64) wcE ⋆ cell64 (wctx + 16#64) wcC ⋆ cell64 (wctx + 24#64) wcL ⋆
     cell64 (wctx + 32#64) dcE ⋆ cell64 (wctx + 40#64) dcC ⋆ cell64 (wctx + 48#64) dcL ⋆
     cell64 (wctx + 56#64) fuel0 ⋆ cell (t := i32) (wctx + 64#64) werr ⋆
     cell (t := i32) (wctx + 68#64) uc ⋆ cell (t := i32) (wctx + 72#64) pi ⋆
     cell (t := i32) (wctx + 76#64) cpi ⋆ cell64 (wctx + 80#64) cenv ⋆
     cell64 (wctx + 88#64) cver)) m) fun _ => cell64_mem_base

private theorem cg_finish_after_free
    {rt wctx envP blk expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st stB : DecodeSt} {roots exB : Bag} {F : Mem 64 → Prop} {mB : Mem 64} {Q : Post [i32]}
    (retOk errOut : BitVec 32)
    (hp0B : LkDecodePreservesReach st stB (bagAdd envData.bag roots)
      (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF))
    (hEnvB : UnivDeclStepTotalSafeBase.sfSafeEnvInv stB envP envData)
    (hTcB : sfSafeTcInv stB blk envP td)
    (hmB : (lkDecodeModel.inv rt stB (bagAdd (bagSingle expTy)
        (bagAdd exB (bagAdd envData.bag (bagAdd td.bag roots)))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      td.mem stB blk rt 0#64 envP ⋆ envData.mem stB envP ⋆ F) mB)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F) m' →
      Q (prfOk, ()) m') :
    (if retOk = 0#32 then
      sfPropOomToWctx wctx errOut mB fun m3 =>
        lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m4 => Q (0#32, ()) m4) m3
     else lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m3 => Q (1#32, ()) m3) mB) := by
  have hDecStep : ∀ (outOk werr' : BitVec 32) (mX : Mem 64),
      (outOk ≠ 0#32 → werr' = 0#32) →
      (lkDecodeModel.inv rt stB (bagAdd (bagSingle expTy)
          (bagAdd exB (bagAdd envData.bag (bagAdd td.bag roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        td.mem stB blk rt 0#64 envP ⋆ envData.mem stB envP ⋆ F) mX →
      lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m4 => Q (outOk, ()) m4) mX := by
    intro outOk werr' mX hW hmX
    refine ⟨stB, bagAdd exB (bagAdd envData.bag (bagAdd td.bag roots)),
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
        uc pi cpi cenv cver ⋆
      td.mem stB blk rt 0#64 envP ⋆ envData.mem stB envP ⋆ F,
      by fperm hmX, fun _ stC exC mC hpC hleC hmC => ?_⟩
    have hwfC : LkHeapWf stC.1 := (lkDecodeInv_to_twoZoneExt_rc hmC).2.2.1
    have hpCOn := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hpC
    have hEnvC := sfSafeEnvInv_preserve hEnvB
      (hpCOn.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h) hwfC
    have hTcC := sfSafeTcInv_preserve hTcB
      (hpCOn.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
        fun _ h => h)
    have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hpC.2)
      (by fperm hmC)
    have h2 := sep_mono (fun _ => tcMem_mono_gl (d := td) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := envP) hpC.2) (by fperm h1)
    have hbC : bagAdd exC (bagAdd exB (bagAdd envData.bag (bagAdd td.bag roots))) =
        bagAdd (bagAdd exC exB) (bagAdd envData.bag (bagAdd td.bag roots)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hbC] at h2
    exact hQ outOk werr' stC (bagAdd exC exB) td envP mC
      (hp0B.trans ⟨hpCOn.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ =>
        trivial,
        fun p o hp ho => hleC p o
          (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho⟩)
      hEnvC (sfSafeTcInv_to_sfSafeMvTcInv hEnvC.1 hTcC) hW (by fperm h2)
  by_cases hok : retOk = 0#32
  · rw [ite_eq_left hok]
    refine sfPropOomToWctx_from_zero (by fperm hmB) fun m3 hm3 => ?_
    exact hDecStep 0#32 (if errOut = 15#32 then 1#32 else 0#32) m3 (fun h => absurd rfl h)
      (by fperm hm3)
  · rw [ite_eq_right hok]; exact hDecStep 1#32 0#32 mB (fun _ => rfl) hmB

private theorem cg_teardown_tc
    {rt wctx envP blk tcRaw lh ln lp : BitVec 64} {ds er : BitVec 32}
    {lps' rd' mrd' fuel' : BitVec 64} {err' pad' : BitVec 32}
    {de1 de2 dnm hooks' nms' expTy : BitVec 64} {tcCap : Nat}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st stA : DecodeSt} {roots exA : Bag} {F : Mem 64 → Prop} {mA : Mem 64} {Q : Post [i32]}
    (retOk errOut : BitVec 32) (htcNe : tcRaw ≠ 0#64) (hge120 : 120 ≤ tcCap)
    (hliveTc : lkDecodeModel.rawLive stA tcRaw 120 tcCap)
    (hp0A : LkDecodePreservesReach st stA (bagAdd envData.bag roots)
      (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF))
    (hEnvA : UnivDeclStepTotalSafeBase.sfSafeEnvInv stA envP envData)
    (hTcA : sfSafeTcInv stA blk envP td)
    (hmA : (lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
        (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
      sfTcMem tcRaw blk lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      td.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆ F) mA)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F) m' →
      Q (prfOk, ()) m') :
    lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m1 =>
      lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m2 =>
        if retOk = 0#32 then
          sfPropOomToWctx wctx errOut m2 fun m3 =>
            lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m4 => Q (0#32, ()) m4) m3
        else lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m3 => Q (1#32, ()) m3) m2) m1) mA := by
  let W := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver
  have hTcBase : ∀ mTc, sfTcMem tcRaw blk lh ln lp ds er lps' rd' mrd' fuel' err' pad'
      de1 de2 dnm hooks' nms' mTc → tcRaw ∈ mTc := fun mTc hmTc => by
    unfold sfTcMem at hmTc
    exact sep_mem_of_left (by fperm hmTc : (cell64 tcRaw blk ⋆ _) mTc) fun _ => cell64_mem_base
  have hNeTc : ∀ q, (q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) → q ≠ tcRaw := by
    intro q hq heq; subst heq
    obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp (by fperm hmA :
      (sfTcMem q blk lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
       (td.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆ F ⋆
        lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
        lkDecodeModel.rawSlack q 120 tcCap ⋆ W)) mA)
    have h2m : q ∈ m2 := by
      rcases hq with rfl | rfl | rfl | hF
      · exact sep_mem_of_left (by fperm h2 : (td.mem stA q rt 0#64 envP ⋆ _) m2)
          fun _ hT => LkDecodeTcStateData.mem_base hT
      · exact sep_mem_of_left
          (by dsimp only [W] at h2; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h2; fperm h2 :
            (cell64 q envP ⋆ _) m2) fun _ => cell64_mem_base
      · exact sep_mem_of_left (by fperm h2 : (envData.mem stA q ⋆ _) m2)
          fun _ hE => lkDecodeEnvData_mem_base_gl hE
      · exact sep_mem_of_left (by fperm h2 : (F ⋆ _) m2) hF
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd q)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hTcBase m1 h1, h2m⟩)
  have hDisj := lkDecode_td_env_ne_of_disj (blk := tcRaw) hEnvA
    (R_blk := sfTcMem tcRaw blk lh ln lp ds er lps' rd' mrd' fuel' err' pad'
      de1 de2 dnm hooks' nms')
    (R_rest := lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
      (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W ⋆ F)
    hTcBase (by fperm hmA)
  have hCellBlk : (lkDecodeModel.inv rt stA (bagAdd (bagOfTcTmp lh de1 de2 dnm)
      (bagAdd (bagSingle expTy) (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆
      sfTcMem tcRaw blk lh ln lp ds er lps' rd' mrd' fuel' err' pad' de1 de2 dnm hooks' nms' ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 blk rt ⋆
      (W ⋆ envData.mem stA envP ⋆ F ⋆
       (cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) envP ⋆
        lkNameGenMem (blk + 24#64) td.ngPfx td.ngIdx ⋆
        td.c0.mem stA (blk + 40#64) ⋆ td.c1.mem stA (blk + 64#64) ⋆
        td.c2.mem stA (blk + 88#64) ⋆ td.c3.mem stA (blk + 112#64) ⋆
        td.c4.mem stA (blk + 136#64) ⋆ td.s0.mem stA (blk + 160#64) ⋆
        td.s1.mem stA (blk + 184#64) ⋆ cell64 (blk + 208#64) td.envVer))) mA := by
    unfold LkDecodeTcStateData.mem at hmA; fperm hmA
  refine sfSafeTc_destFree_step htcNe hge120 hliveTc hCellBlk fun stB exB mB hpB hmB => ?_
  have hwfB : LkHeapWf stB.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hmB)).2.2.1
  have hEnvB := sfSafeEnvInv_preserve hEnvA
    (hpB.1.mono (K1 := fun _ => False) (fun _ hq => by dsimp only [bagAdd]; omega)
      fun _ h => False.elim h) hwfB
  have hTcB := sfSafeTcInv_preserve hTcA
    (hpB.1.mono (K1 := fun _ => False) (fun _ hq => by dsimp only [bagAdd]; omega)
      fun _ h => False.elim h)
  have hmBr : (td.mem stA blk rt 0#64 envP ⋆ envData.mem stA envP ⋆
      (lkDecodeModel.inv rt stB (bagAdd exB (bagAdd (bagSingle expTy)
        (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots))))) ⋆ W ⋆ F)) mB := by
    unfold LkDecodeTcStateData.mem; fperm hmB
  have ⟨hTdM, hEnvM⟩ := lkDecode_td_env_mono_of_raw
    (rt := rt) (pool := 0#64) (envRaw := envP) (stRaw := blk)
    (Keep := fun q => q ≠ tcRaw) hpB.1.2 hDisj
  have hmB1 := sep_mono hTdM (by fperm hmBr : (td.mem stA blk rt 0#64 envP ⋆ _) mB)
  have hmBUp := sep_mono hEnvM (by fperm hmB1 : (envData.mem stA envP ⋆ _) mB)
  have hbf : bagAdd exB (bagAdd (bagSingle expTy)
      (bagAdd exA (bagAdd envData.bag (bagAdd td.bag roots)))) =
      bagAdd (bagSingle expTy) (bagAdd (bagAdd exB exA)
        (bagAdd envData.bag (bagAdd td.bag roots))) := by funext q; dsimp only [bagAdd]; omega
  rw [hbf] at hmBUp
  have hpAB : LkDecodePreservesReach stA stB (bagAdd envData.bag roots)
      (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hpB.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hNeTc
  exact cg_finish_after_free retOk errOut (hp0A.trans hpAB) hEnvB hTcB (by fperm hmBUp) hQ

private theorem cg_proofGatePostExp_64_128 {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx trBuf proofOff envP blk mvEnv proofE expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {proofExpr : LkExpr} {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hPrf : LiveExprIn st.1 proofE proofExpr)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) proofE)
    (hex0 : expTy ≠ 0#64) (hExp : ∃ expE : LkExpr, LiveExprIn st.1 expTy expE)
    (hPrfCell : ∀ mx, F mx → ∃ Rp, (cell64 (trBuf + proofOff) proofE ⋆ Rp) mx)
    (hm : (lkDecodeModel.inv rt st
        (bagAdd (bagSingle expTy) (bagAdd envData.bag (bagAdd mvTc.bag roots))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F) m' →
      Q (prfOk, ()) m') :
    lkCps (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
      (rt, 0#64, envP, proofE, expTy, ()) (fun (fp, ()) m2 =>
      if fp ≠ 0#32 then lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m3 => Q (1#32, ()) m3) m2
      else lkCps (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec) (blk, envP, ()) (fun () m3 =>
        lkCps c0MheapMallocSpec (rt, 120#64, ()) (fun (tcRaw, ()) m4 =>
          if tcRaw = 0#64 then
            sfPropOomToWctx wctx 15#32 m4 fun m5 =>
              lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m6 => Q (0#32, ()) m6) m5
          else lkCps lkTcInitSpec (tcRaw, blk, 1#32, 64#64, 128#64, 0#64, ()) (fun () m5 =>
            ∃ (proofE5 : BitVec 64) (Rp5 : Mem 64 → Prop),
              (cell64 (trBuf + proofOff) proofE5 ⋆ Rp5) m5 ∧
            lkCps core.S_tcCheck (tcRaw, proofE5, 1#64, ()) (fun (infTy, ()) m6 =>
              ∃ (chkErr : BitVec 32) (Rc6 : Mem 64 → Prop),
                (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc6) m6 ∧
                if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                  let kFail (m6b : Mem 64) : Prop :=
                    lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m7 =>
                    lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m8 =>
                      sfPropOomToWctx wctx chkErr m8 fun m9 =>
                        lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m10 => Q (0#32, ()) m10) m9)
                      m7) m6b
                  if infTy ≠ 0#64 then lkCps lkDecReachSpec (rt, infTy, ()) (fun _ m6b =>
                    kFail m6b) m6
                  else kFail m6
                else lkCps core.S_tcIsDefEq (tcRaw, infTy, expTy, ()) (fun (deq, ()) m7 =>
                  ∃ (deqErr : BitVec 32) (Rd7 : Mem 64 → Prop),
                    (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd7) m7 ∧
                  lkCps lkDecReachSpec (rt, infTy, ()) (fun _ m8 =>
                  lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m9 =>
                  lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m10 =>
                    if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                      sfPropOomToWctx wctx deqErr m10 fun m11 =>
                        lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m12 => Q (0#32, ()) m12) m11
                    else lkCps lkDecReachSpec (rt, expTy, ()) (fun _ m11 => Q (1#32, ()) m11) m10)
                    m9) m8) m7) m6) m5) m4) m3) m2) m := by
  let W (we : BitVec 32) :=
    TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 we uc pi cpi
    cenv cver
  obtain ⟨expE, hExpLive⟩ := hExp
  have hBagFp : bagAdd (bagSingle expTy) (bagAdd envData.bag (bagAdd mvTc.bag roots)) =
      bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd mvTc.bag roots)) := by
    funext q; dsimp only [bagAdd]; omega
  refine lkEnvConstProofFastpath_total_safe hEqSafe hrtNe hEnv hPrf hExpLive
    (F := W 0#32 ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F) (by rw [← hBagFp]; fperm hm)
    fun fp m2 hm2 => ?_
  dsimp only
  by_cases hfp : fp ≠ 0#32
  · rw [ite_eq_left hfp]
    have hBagD : bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd mvTc.bag roots)) =
        bagAdd (bagSingle expTy) (bagAdd envData.bag (bagAdd mvTc.bag roots)) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBagD] at hm2
    refine ⟨st, bagAdd envData.bag (bagAdd mvTc.bag roots),
      W 0#32 ⋆ envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F,
      by fperm hm2, fun _ st1 ex1 m1 hp1 hle1 hm1 => ?_⟩
    have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc hm1).2.2.1
    have hp1On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp1
    have hEnv1 := sfSafeEnvInv_preserve hEnv
      (hp1On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h) hwf1
    have hMv1 := sfSafeMvTcInv_preserve hMvTc
      (hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h)
    have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp1.2)
      (by fperm hm1)
    have h2 := sep_mono (fun _ => tcMem_mono_gl (d := mvTc) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := mvEnv) hp1.2) (by fperm h1)
    exact hQ 1#32 0#32 st1 ex1 mvTc mvEnv m1
      ⟨hp1On.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ => trivial,
       fun p o hp ho => hle1 p o
         (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho⟩
      hEnv1 hMv1 (fun _ => rfl) (by fperm h2)
  rw [ite_eq_right hfp]
  have hBagSync : bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd mvTc.bag roots)) =
      bagAdd mvTc.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) roots)) := by
    funext q; dsimp only [bagAdd]; omega
  refine sfSafeTc_syncCtxEnv_anyEnv_step hEnv (sfSafeMvTcInv_to_sfSafeTcInv hMvTc)
    (F := W 0#32 ⋆ F) (by rw [← hBagSync]; fperm hm2)
    fun st3 ex3 td3 m3 hp3 hle3 hVer3 hEnv3 hTc3 _ hm3 => ?_
  have hBagM3 : bagAdd ex3 (bagAdd td3.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) roots))) =
      bagAdd td3.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex3 roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBagM3] at hm3
  refine lkDecodeInv_mheap_malloc_eqH (sz := 120#64) (by decide) (by fperm hm3)
    (fun st4 m4 hH4 hp4 hm4 => by
      rw [ite_eq_left rfl]
      have hwf4 : LkHeapWf st4.1 := (lkDecodeInv_to_twoZoneExt_rc hm4).2.2.1
      have hp4On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp4
      have hEnv4 := sfSafeEnvInv_preserve hEnv3
        (hp4On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h) hwf4
      have hTc4 := sfSafeTcInv_preserve hTc3
        (hp4On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h)
      have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp4.2)
        (by fperm hm4)
      have h2 := sep_mono (fun _ => tcMem_mono_gl (d := td3) (stRaw := blk) (rt := rt)
        (pool := 0#64) (envRaw := envP) hp4.2) (by fperm h1)
      have hb4 : bagAdd td3.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex3 roots))) =
          bagAdd (bagSingle expTy) (bagAdd ex3 (bagAdd envData.bag (bagAdd td3.bag roots))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb4] at h2
      have hp04 : LkDecodePreservesReach st st4 (bagAdd envData.bag roots)
          (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
        ⟨((LkDecodePreservesOn.of_preservesRoots hp3).mono
            (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ => trivial).trans
          (hp4On.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ => trivial),
         by rw [hH4]; exact fun p o hp ho => hle3 p o
              (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho⟩
      have hfin := cg_finish_after_free 0#32 15#32 hp04 hEnv4 hTc4 (by fperm h2) hQ
      simpa only [↓reduceIte] using hfin)
    fun tcRaw st4 tcCap m4 htcNe hH4 hp4 hliveTc _ hm4 => ?_
  dsimp only; rw [ite_eq_right htcNe]
  have hwf4 : LkHeapWf st4.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm4)).2.2.1
  have hp4On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp4
  have hEnv4 := sfSafeEnvInv_preserve hEnv3
    (hp4On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h) hwf4
  have hTc4 := sfSafeTcInv_preserve hTc3
    (hp4On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h)
  have hm4Up : (lkDecodeModel.inv rt st4
      (bagAdd td3.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex3 roots)))) ⋆
      region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
      td3.mem st4 blk rt 0#64 envP ⋆ envData.mem st4 envP ⋆ W 0#32 ⋆ F) m4 := by
    have h1 := sep_mono (fun _ => tcMem_mono_gl (d := td3) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := envP) hp4.2) (by fperm hm4)
    have h2 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp4.2)
      (by fperm h1)
    rw [show (120#64 : BitVec 64).toNat = 120 from rfl] at h2; fperm h2
  dsimp only [lkCps, lkTcInitSpec]
  refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hm4Up; fperm hm4Up, fun m5 hm5 => ?_⟩
  have hm5' : (lkDecodeModel.inv rt st4
      (bagAdd td3.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex3 roots)))) ⋆
      sfTcMem tcRaw blk 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td3.mem st4 blk rt 0#64 envP ⋆ envData.mem st4 envP ⋆
      (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32 ⋆ F)) m5 := by
    unfold LkDecodeTcStateData.mem sfTcMem sfLocalCtxMem sfKernelDiagMem
    unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hm5
    simp only [show ¬ ((64#64 : BitVec 64) = 0#64) by decide,
      show ¬ ((128#64 : BitVec 64) = 0#64) by decide, ↓reduceIte] at hm5
    fperm hm5
  have hP5 : ∃ Rp5, (cell64 (trBuf + proofOff) proofE ⋆ Rp5) m5 := by
    obtain ⟨mF, mR, hu, hd, hF, _⟩ := sep_iff.mp (by fperm hm5' : (F ⋆ _) m5)
    obtain ⟨Rp, hRp⟩ := hPrfCell mF hF
    exact ⟨Rp ⋆ Eq mR, by have t := sep_iff.mpr ⟨mF, mR, hu, hd, hRp, rfl⟩; fperm t⟩
  obtain ⟨Rp5, hmP5⟩ := hP5; refine ⟨proofE, Rp5, hmP5, ?_⟩
  let rest5 := bagAdd (bagSingle 1#64) (bagAdd (bagSingle expTy) (bagAdd ex3 roots))
  have hm5Sc : (lkDecodeModel.inv rt st4 (bagAdd td3.bag (bagAdd envData.bag rest5)) ⋆
      sfTcMem tcRaw blk 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td3.mem st4 blk rt 0#64 envP ⋆ envData.mem st4 envP ⋆
      (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32 ⋆ F)) m5 := by
    have hsc := lkDecodeInv_add_scalar1 (by fperm hm5' : (lkDecodeModel.inv rt st4 _ ⋆ _) m5)
    have hb : bagAdd (bagSingle 1#64)
        (bagAdd td3.bag (bagAdd envData.bag (bagAdd (bagSingle expTy) (bagAdd ex3 roots)))) =
        bagAdd td3.bag (bagAdd envData.bag rest5) := by funext q; dsimp only [rest5, bagAdd]; omega
    rw [hb] at hsc; fperm hsc
  have hLe04 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q)) st.1 st4.1 :=
    by
    rw [hH4]; exact fun p o hp ho => hle3 p o
      (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho
  have hPrf4 : LiveExprIn st4.1 proofE proofExpr :=
    liveExprIn_mono_on hLe04 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRPrf hPrf
  have hRPrf4 : HeapReach st4.1 (fun q => 0 < bagAdd envData.bag rest5 q) proofE :=
    heapReach_mono_roots (fun _ hq => by dsimp only [rest5, bagAdd] at hq ⊢; omega)
      (lkHeapLeOn_reach_mono hLe04 hRPrf)
  have hp04R : LkDecodePreservesReach st st4 (bagAdd envData.bag roots)
      (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    ⟨((LkDecodePreservesOn.of_preservesRoots hp3).mono
        (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ => trivial).trans
      (hp4On.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ => trivial),
     hLe04⟩
  refine core.hChkSafe hrtNe htcNe hEnv4 hTc4 hVer3 hPrf4 (by rfl : LiveLpsIn st4.1 1#64 []) hRPrf4
    (TwoZoneReach.root (by dsimp only [rest5, bagAdd, bagSingle]; simp; omega)) hm5Sc
    fun infTy lh ln lp ds er lps' rd' mrd' fuel' chkErr pad' de1 de2 dnm hooks' nms'
      st6 ex6 td6 m6 hp6 hEnv6 hTc6 hInfLive hm6 => ?_
  have hliveTc6 : lkDecodeModel.rawLive st6 tcRaw 120 tcCap :=
    hp6.1.2 tcRaw 120 tcCap (Or.inl rfl) hliveTc
  have hSubKeep : ∀ q, (q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      (q = tcRaw ∨ q = blk ∨ q = envP ∨
       ∀ mF, (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32 ⋆ F) mF → q ∈ mF) := fun q hq => by
    rcases hq with rfl | rfl | rfl | hF
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr fun _ hmF =>
        sep_mem_of_left (by fperm hmF : (W 0#32 ⋆ (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ F)) _)
          fun _ hW => cg_whnf_mem_base hW))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr fun _ hmF =>
        sep_mem_of_left (by fperm hmF : (F ⋆ (lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
          W 0#32)) _) hF))
  have hp06R := hp04R.trans (hp6.mono (fun _ hq => by
    dsimp only [rest5, bagAdd] at hq ⊢; omega) hSubKeep)
  refine ⟨chkErr, _, by unfold sfTcMem sfKernelDiagMem at hm6; fperm hm6, ?_⟩
  by_cases hfail : infTy = 0#64 ∨ chkErr ≠ 0#32
  · rw [ite_eq_left hfail]
    have hb6 : bagAdd ex6 (bagAdd (bagOfOptPtr infTy) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
        (bagAdd td6.bag (bagAdd envData.bag rest5)))) =
        bagAdd (bagOfOptPtr infTy) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
          (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex6 (bagAdd (bagSingle 1#64) ex3))
            (bagAdd envData.bag (bagAdd td6.bag roots))))) := by
      funext q; dsimp only [rest5, bagAdd]; omega
    rw [hb6] at hm6
    refine dec_opt_reach_step (by fperm hm6 :
      (lkDecodeModel.inv rt st6 (bagAdd (bagOfOptPtr infTy) _) ⋆ _) m6)
      fun st6b ex6b m6b hp6b hle6b hm6b => ?_
    have hwf6b : LkHeapWf st6b.1 := (lkDecodeInv_to_twoZoneExt_rc hm6b).2.2.1
    have hp6bOn := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp6b
    have hEnv6b := sfSafeEnvInv_preserve hEnv6
      (hp6bOn.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h) hwf6b
    have hTc6b := sfSafeTcInv_preserve hTc6
      (hp6bOn.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
    have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp6b.2)
      (by fperm hm6b)
    have hm6bUp := sep_mono (fun _ => tcMem_mono_gl (d := td6) (stRaw := blk) (rt := rt)
      (pool := 0#64) (envRaw := envP) hp6b.2) (by fperm h1)
    have hb6b : bagAdd ex6b (bagAdd (bagOfTcTmp lh de1 de2 dnm)
        (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex6 (bagAdd (bagSingle 1#64) ex3))
          (bagAdd envData.bag (bagAdd td6.bag roots))))) =
        bagAdd (bagOfTcTmp lh de1 de2 dnm) (bagAdd (bagSingle expTy)
          (bagAdd (bagAdd ex6b (bagAdd ex6 (bagAdd (bagSingle 1#64) ex3)))
            (bagAdd envData.bag (bagAdd td6.bag roots)))) := by funext q; dsimp only [bagAdd]; omega
    rw [hb6b] at hm6bUp
    have htd := cg_teardown_tc 0#32 chkErr htcNe hliveTc.2.2.1 (hp6b.2 _ _ _ hliveTc6)
      (hp06R.trans ⟨hp6bOn.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ =>
        trivial,
        fun p o hp ho => hle6b p o (heapReach_mono_roots (fun _ hq =>
          by dsimp only [bagAdd] at hq ⊢; omega) hp) ho⟩)
      hEnv6b hTc6b (by fperm hm6bUp) hQ
    exact lkCps_mono lkTcDestroyExtSpec_mono htd fun () m1 h1 =>
      lkCps_mono c0MheapFreeSpec_mono_d2 h1 fun () m2 h2 => by simpa only [lkCps,
        ↓reduceIte] using h2
  rw [ite_eq_right hfail]
  have ⟨hinfNe, hchk0N⟩ := not_or.mp hfail
  have hchk0 : chkErr = 0#32 := Classical.not_not.mp hchk0N; subst hchk0
  obtain ⟨infE, hInfE⟩ := hInfLive ⟨rfl, hinfNe⟩
  have hboInf : bagOfOptPtr infTy = bagSingle infTy := by
    unfold bagOfOptPtr; rw [ite_eq_right hinfNe]
  rw [hboInf] at hm6
  let rest6 := bagAdd ex6 (bagAdd (bagSingle infTy) rest5)
  have hExp6 : LiveExprIn st6.1 expTy expE := by
    have h1 := hp3.1 expTy (.expr expE) (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos expTy)))
      ⟨hex0, hExpLive⟩
    have h2 := hp4.1 expTy (.expr expE)
      (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos expTy)))) h1
    exact (hp6.1.1 expTy (.expr expE) (by dsimp only [rest5, bagAdd, bagSingle]; simp; omega) h2).2
  have hBag6 : bagAdd ex6 (bagAdd (bagSingle infTy) (bagAdd (bagOfTcTmp lh de1 de2 dnm)
      (bagAdd td6.bag (bagAdd envData.bag rest5)))) =
      bagAdd (bagOfTcTmp lh de1 de2 dnm) (bagAdd td6.bag (bagAdd envData.bag rest6)) := by
    funext q; dsimp only [rest6, bagAdd]; omega
  rw [hBag6] at hm6
  refine hDeqPost hrtNe htcNe hEnv6 hTc6 hInfE hExp6
    (TwoZoneReach.root (by dsimp only [rest6, bagAdd, bagSingle]; simp; omega))
    (TwoZoneReach.root (by dsimp only [rest6, rest5, bagAdd, bagSingle]; simp; omega)) hm6
    fun deq lh2 ln2 lp2 ds2 er2 lps2 rd2 mrd2 fuel2 deqErr pad2 de12 de22 dnm2 hooks2 nms2
      st7 ex7 td7 m7 hp7 hEnv7 hTc7 hm7 => ?_
  have hliveTc7 : lkDecodeModel.rawLive st7 tcRaw 120 tcCap :=
    hp7.1.2 tcRaw 120 tcCap (Or.inl rfl) hliveTc6
  have hp07R := hp06R.trans (hp7.mono (fun _ hq => by
    dsimp only [rest6, rest5, bagAdd] at hq ⊢; omega) hSubKeep)
  refine ⟨deqErr, _, by unfold sfTcMem sfKernelDiagMem at hm7; fperm hm7, ?_⟩
  have hb7 : bagAdd ex7 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
      (bagAdd td7.bag (bagAdd envData.bag rest6))) =
      bagAdd (bagSingle infTy) (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
        (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex7 (bagAdd ex6 (bagAdd (bagSingle 1#64) ex3)))
          (bagAdd envData.bag (bagAdd td7.bag roots))))) := by
    funext q; dsimp only [rest6, rest5, bagAdd]; omega
  rw [hb7] at hm7
  refine ⟨st7, bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
      (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex7 (bagAdd ex6 (bagAdd (bagSingle 1#64) ex3)))
        (bagAdd envData.bag (bagAdd td7.bag roots)))),
    sfTcMem tcRaw blk lh2 ln2 lp2 ds2 er2 lps2 rd2 mrd2 fuel2 deqErr pad2
      de12 de22 dnm2 hooks2 nms2 ⋆ td7.mem st7 blk rt 0#64 envP ⋆ envData.mem st7 envP ⋆
      lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ W 0#32 ⋆ F,
    by fperm hm7, fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_⟩
  have hwf8 : LkHeapWf st8.1 := (lkDecodeInv_to_twoZoneExt_rc hm8).2.2.1
  have hp8On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp8
  have hEnv8 := sfSafeEnvInv_preserve hEnv7
    (hp8On.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h) hwf8
  have hTc8 := sfSafeTcInv_preserve hTc7
    (hp8On.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
  have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp8.2) (by fperm hm8)
  have hm8Up := sep_mono (fun _ => tcMem_mono_gl (d := td7) (stRaw := blk) (rt := rt)
    (pool := 0#64) (envRaw := envP) hp8.2) (by fperm h1)
  have hb8 : bagAdd ex8 (bagAdd (bagOfTcTmp lh2 de12 de22 dnm2)
      (bagAdd (bagSingle expTy) (bagAdd (bagAdd ex7 (bagAdd ex6 (bagAdd (bagSingle 1#64) ex3)))
        (bagAdd envData.bag (bagAdd td7.bag roots))))) =
      bagAdd (bagOfTcTmp lh2 de12 de22 dnm2) (bagAdd (bagSingle expTy)
        (bagAdd (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 (bagAdd (bagSingle 1#64) ex3))))
          (bagAdd envData.bag (bagAdd td7.bag roots)))) := by funext q; dsimp only [bagAdd]; omega
  rw [hb8] at hm8Up
  have hp08R := hp07R.trans ⟨hp8On.mono (fun _ hq => by
    dsimp only [bagAdd] at hq ⊢; omega) fun _ _ => trivial,
    fun p o hp ho => hle8 p o (heapReach_mono_roots (fun _ hq => by
      dsimp only [bagAdd] at hq ⊢; omega) hp) ho⟩
  by_cases hbad : deq ≠ 1#32 ∨ deqErr ≠ 0#32
  · have htd := cg_teardown_tc 0#32 deqErr htcNe hliveTc.2.2.1 (hp8.2 _ _ _ hliveTc7)
      hp08R hEnv8 hTc8 (by fperm hm8Up) hQ
    exact lkCps_mono lkTcDestroyExtSpec_mono htd fun () m1 h1 =>
      lkCps_mono c0MheapFreeSpec_mono_d2 h1 fun () m2 h2 => by
        rw [ite_eq_left hbad]; simpa only [lkCps, ↓reduceIte] using h2
  · have htd := cg_teardown_tc 1#32 0#32 htcNe hliveTc.2.2.1 (hp8.2 _ _ _ hliveTc7)
      hp08R hEnv8 hTc8 (by fperm hm8Up) hQ
    exact lkCps_mono lkTcDestroyExtSpec_mono htd fun () m1 h1 =>
      lkCps_mono c0MheapFreeSpec_mono_d2 h1 fun () m2 h2 => by
        rw [ite_eq_right hbad]; simpa only [lkCps, show (1#32 : BitVec 32) ≠ 0#32 by decide,
          ↓reduceIte] using h2

public section

/-- **V2 Mode-V Proof Gate Total Safety (`lkSfV2ModeVCheckProofSpec_total_safe`):**
proves `lkSfV2ModeVCheckProofSpec` at Pass-1 `(64, 128)` directly from `SfTcCoreTotalSafe` +
`SfDeqAfterChkSafe` + `SfExprEqualTotalSafe`! -/
theorem lkSfV2ModeVCheckProofSpec_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx envP blk hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {k32 p32 : BitVec 32} {pN iN sL fu pf : BitVec 64} {mctx : BitVec 64}
    {cwE csE proofExpr : LkExpr} {progNat inBufNat : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hwNe : wctx ≠ 0#64) (hmcNe : mctx ≠ 0#64)
    (henvNe : envP ≠ 0#64) (hblkNe : blk ≠ 0#64) (htrigNe : trig ≠ 0#64)
    (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hCw : cw ≠ 0#64 → LiveExprIn st.1 cw cwE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cw)
    (hCs : cs ≠ 0#64 → LiveExprIn st.1 cs csE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) cs)
    (hProg : LiveNatIn st.1 pN progNat) (hIn : LiveNatIn st.1 iN inBufNat)
    (hPrf : LiveExprIn st.1 pf proofExpr)
    (hRPn : HeapReach st.1 (fun q => 0 < roots q) pN)
    (hRIn : HeapReach st.1 (fun q => 0 < roots q) iN)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) pf)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
           lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' pN (.nat progNat) ∧ lkDecodeModel.den st' iN (.nat inBufNat)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
       lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆ F) m' →
      Q (prfOk, ()) m') :
    lkSfV2ModeVCheckProofSpec
      (lkSfMkExpectedCsTypeSpec
        (lkSfMkCsApp3Spec lkIncSpec lkDecReachSpec lkCpp0MkNatLitExprReachSpec
          lkNatFromU64ReachSpec lkExprMkAppReachSpec)
        lkDecReachSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
      core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec
      (rt, wctx, mctx, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2ModeVCheckProofSpec, lkCps]
  rw [ite_eq_right (by rintro (h | h | h); exact hrtNe h; exact hwNe h; exact hmcNe h)]
  refine ⟨envP, blk, trig, _, by
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfModeVCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by rintro (h | h | h); exact henvNe h; exact hblkNe h; exact htrigNe h)]
  refine ⟨pf, _, by unfold lkSfWpTriggerMem at hm; fperm hm, ?_⟩
  have hwf0 : LkHeapWf st.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm)).2.2.1
  have hpfNe : pf ≠ 0#64 := liveExprIn_ne_zero_pg hPrf
  have hpfNs : isTaggedScalar pf = false := by
    have h1 := UnivTcCicRuntimeWpBase.liveExprIn_heap_some hPrf; exact h1.2.1
  rw [ite_eq_right (by rintro (h | h); exact hpfNe h; rw [hpfNs] at h; cases h)]
  refine lkSfMkExpectedCsTypeSpec_total_safe hCw hCs hProg hIn
    (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hRIn)
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F)
    (by fperm hm) fun expTy st1 ex1 m1 hp1 hle1 hExp1 hm1 => ?_
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
  have hp1On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp1
  have hEnv1 := sfSafeEnvInv_preserve hEnv
    (hp1On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h) hwf1
  have hMv1 := sfSafeMvTcInv_preserve hMvTc
    (hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h)
  have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp1.2) (by fperm hm1)
  have hm1Up := sep_mono (fun _ => tcMem_mono_gl (d := mvTc) (stRaw := blk) (rt := rt)
    (pool := 0#64) (envRaw := mvEnv) hp1.2) (by fperm h1)
  have hp01R : LkDecodePreservesReach st st1 (bagAdd envData.bag roots)
      (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    ⟨hp1On.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ => trivial,
     fun p o hp ho => hle1 p o
       (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho⟩
  by_cases hex0 : expTy = 0#64
  · rw [ite_eq_left hex0]; subst hex0; unfold bagOfOptPtr at hm1Up
    rw [ite_eq_left rfl, bagAdd_empty_left] at hm1Up
    refine sfPropOomToWctx_from_zero (by fperm hm1Up) fun m2 hm2 => ?_
    simp only [↓reduceIte] at hm2
    exact hQ 0#32 1#32 st1 ex1 mvTc mvEnv m2 hp01R hEnv1 hMv1 (fun h => absurd rfl h)
      (by fperm hm2)
  rw [ite_eq_right hex0]
  have hbo : bagOfOptPtr expTy = bagSingle expTy := by unfold bagOfOptPtr; rw [ite_eq_right hex0]
  rw [hbo] at hm1Up
  have hBag1 : bagAdd (bagSingle expTy) (bagAdd ex1 (bagAdd envData.bag (bagAdd mvTc.bag roots))) =
      bagAdd (bagSingle expTy) (bagAdd envData.bag (bagAdd mvTc.bag (bagAdd ex1 roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBag1] at hm1Up
  refine ⟨pf, _, by unfold lkSfWpTriggerMem at hm1Up; fperm hm1Up, ?_⟩
  have hPrf1 : LiveExprIn st1.1 pf proofExpr :=
    liveExprIn_mono_on hle1 (fun _ _ hp hs => TwoZoneReach.step hp hs)
      (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hRPrf) hPrf
  have hRPrf1 : HeapReach st1.1 (fun q => 0 < bagAdd envData.bag (bagAdd ex1 roots) q) pf :=
    heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega)
      (lkHeapLeOn_reach_mono (fun p o hp ho => hle1 p o
        (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho) hRPrf)
  let F_pg := lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
    lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆ F
  refine cg_proofGatePostExp_64_128 core hDeqPost hEqSafe (trBuf := trig) (proofOff := 40#64)
    (F := F_pg) hrtNe hEnv1 hMv1 hPrf1 hRPrf1 hex0 (hExp1 hex0)
    (fun mx hmx => by
      dsimp only [F_pg] at hmx; unfold lkSfWpTriggerMem at hmx
      exact ⟨cell (t := i32) trig k32 ⋆ cell (t := i32) (trig + 4#64) p32 ⋆
        cell64 (trig + 8#64) pN ⋆ cell64 (trig + 16#64) iN ⋆ cell64 (trig + 24#64) sL ⋆
        cell64 (trig + 32#64) fu ⋆
        lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆ F,
        by fperm hmx⟩)
    (by dsimp only [F_pg]; fperm hm1Up)
    fun prfOk werr' st' ex' mvTc' mvEnv' m' hp' hEnv' hMv' hWerr' hm' => ?_
  have hpTot : LkDecodePreservesReach st st' (bagAdd envData.bag roots)
      (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hp01R.trans (hp'.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun q hq => by
      rcases hq with rfl | rfl | rfl | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr fun _ hmx =>
          sep_mem_of_left (by dsimp only [F_pg] at hmx; fperm hmx :
            (F ⋆ (lkSfWpTriggerMem trig k32 p32 pN iN sL fu pf ⋆
              lkSfModeVCtxMem mctx blk hkCfg trig roH pm cw cs pExec u8 u9 u10 u11 u12)) _) hF)))
  have hbOut : bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag (bagAdd ex1 roots))) =
      bagAdd (bagAdd ex' ex1) (bagAdd envData.bag (bagAdd mvTc'.bag roots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbOut] at hm'
  have hInvOut : (lkDecodeModel.inv rt st'
      (bagAdd (bagAdd ex' ex1) (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
        uc pi cpi cenv cver ⋆ envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F_pg)) m' :=
          by
    fperm hm'
  exact hQ prfOk werr' st' (bagAdd ex' ex1) mvTc' mvEnv' m' hpTot hEnv' hMv'
    (fun hok => ⟨hWerr' hok,
      ⟨liveNatIn_ne_zero_pg hInvOut (liveNatIn_mono_on hpTot.2
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRPn) hProg),
       liveNatIn_mono_on hpTot.2
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRPn) hProg⟩,
      ⟨liveNatIn_ne_zero_pg hInvOut (liveNatIn_mono_on hpTot.2
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRIn) hIn),
       liveNatIn_mono_on hpTot.2
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRIn) hIn⟩⟩)
    (by dsimp only [F_pg] at hm'; fperm hm')

/-- **V2 NativeBin Proof Verification Total Safety (`lkSfV2NbVerifyExpTySpec_total_safe`):**
discharges `lkSfV2NbVerifyExpTySpec` at Pass-1 `(64, 128)` directly from
`cg_proofGatePostExp_64_128` (shared by 4-arg and 5-arg NativeBin)! -/
theorem lkSfV2NbVerifyExpTySpec_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx nctx trBuf envP blk mvEnv proofE expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {proofExpr : LkExpr} {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hPrf : LiveExprIn st.1 proofE proofExpr)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) proofE)
    (hex0 : expTy ≠ 0#64) (hExp : ∃ expE : LkExpr, LiveExprIn st.1 expTy expE)
    (hCtxCells : ∀ mx, F mx →
      ∃ R0, (cell64 nctx blk ⋆ cell64 (nctx + 40#64) trBuf ⋆
        cell64 (trBuf + 48#64) proofE ⋆ R0) mx)
    (hm : (lkDecodeModel.inv rt st
        (bagAdd (bagSingle expTy) (bagAdd envData.bag (bagAdd mvTc.bag roots))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F) m' →
      Q (prfOk, ()) m') :
    lkSfV2NbVerifyExpTySpec
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
      core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec
      (rt, wctx, nctx, expTy, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2NbVerifyExpTySpec]
  have hC0 : ∃ R0, (cell64 wctx envP ⋆ cell64 nctx blk ⋆ cell64 (nctx + 40#64) trBuf ⋆
      cell64 (trBuf + 48#64) proofE ⋆ R0) m := by
    obtain ⟨mF, mR, hu, hd, hF, hR⟩ := sep_iff.mp (by fperm hm : (F ⋆ _) m)
    obtain ⟨R1, h1⟩ := hCtxCells mF hF
    have h2 := sep_iff.mpr ⟨mF, mR, hu, hd, h1, hR⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h2; exact ⟨_, by fperm h2⟩
  obtain ⟨R0, hmC0⟩ := hC0
  refine ⟨envP, blk, trBuf, proofE, R0, hmC0,
    cg_proofGatePostExp_64_128 core hDeqPost hEqSafe (trBuf := trBuf) (proofOff := 48#64)
      hrtNe hEnv hMvTc hPrf hRPrf hex0 hExp
      (fun mx hmx => by
        obtain ⟨Rx, hx⟩ := hCtxCells mx hmx
        exact ⟨cell64 nctx blk ⋆ cell64 (nctx + 40#64) trBuf ⋆ Rx, by fperm hx⟩) hm hQ⟩

/-- **7-Word (`56`-Byte) `lk_sf_nb_mk_expected_type` Total Safety
(`lkSfV2NbMkExpectedType_7w_total_safe`):**
faithful to `KernelV2.lean:1705,1719` (`sizeof(LkSfNativeBinTrig) == 56`, `nb_ctx = nb_trig + 56`),
reusing public `lkSfNbMkAppBorrowedNatSpec_total_safe` + `lkSfNbMkU64ExprSpec_total_safe`! -/
theorem lkSfV2NbMkExpectedType_7w_total_safe
    {rt cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {idx : Nat} {shW : List (BitVec 64)} (hidx : idx < shW.length) (hidxFit : idx * 8 < 2 ^ 64)
    {b0N b1N b0Sz b1Sz wc proofE : BitVec 64}
    {shE sbaE zbaE : LkExpr} {n0 n1 : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hSh : shW[idx]'hidx ≠ 0#64 → LiveExprIn st.1 (shW[idx]'hidx) shE ∧
      HeapReach st.1 (fun q => 0 < roots q) (shW[idx]'hidx))
    (hSba : LiveExprIn st.1 sbaH sbaE) (hRSba : HeapReach st.1 (fun q => 0 < roots q) sbaH)
    (hZba : LiveExprIn st.1 zbaH zbaE) (hRZba : HeapReach st.1 (fun q => 0 < roots q) zbaH)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
           lkSfNativeBinTrigMem trBuf (BitVec.ofNat 64 idx) b0N b1N b0Sz b1Sz wc proofE ⋆
           array64 singH shW ⋆ F) m)
    (hQ : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (res ≠ 0#64 → ∃ eOut : LkExpr, LiveExprIn st'.1 res eOut) →
      (lkDecodeModel.inv rt st' (bagAdd (bagOfOptPtr res) (bagAdd ex' roots)) ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       lkSfNativeBinTrigMem trBuf (BitVec.ofNat 64 idx) b0N b1N b0Sz b1Sz wc proofE ⋆
       array64 singH shW ⋆ F) m' → Q (res, ()) m') :
    lkSfNbMkExpectedTypeSpec
      (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
      (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
        lkExprMkAppReachSpec)
      lkIncSpec lkDecReachSpec lkExprMkAppReachSpec
      (rt, cbCtx, trBuf, ()) m Q (fun _ _ _ _ => False) := by
  let Fnb := lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
    lkSfNativeBinTrigMem trBuf (BitVec.ofNat 64 idx) b0N b1N b0Sz b1Sz wc proofE ⋆
    array64 singH shW ⋆ F
  have hm0 : (lkDecodeModel.inv rt st roots ⋆ Fnb) m := by dsimp only [Fnb]; fperm hm
  have hRet0 : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' roots →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ Fnb) m' → Q (0#64, ()) m' :=
    fun st' ex' m' hp hle hm' => hQ 0#64 st' ex' m' hp hle (fun h => absurd rfl h) (by
      unfold bagOfOptPtr; rw [ite_eq_left rfl, bagAdd_empty_left]; dsimp only [Fnb] at hm'
      fperm hm')
  have hArrGet : ∀ {xs : List (BitVec 64)} {p : BitVec 64} {i : Nat} {R : Mem 64 →
    Prop} {mx : Mem 64}
      (hi : i < xs.length), i * 8 < 2 ^ 64 → (array64 p xs ⋆ R) mx →
      ∃ R', (cell64 (p + BitVec.ofNat 64 i * 8#64) (xs[i]'hi) ⋆ R') mx := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ hi; nomatch hi
    | cons x xs ih =>
      intro p i R mx hi hfit hmx
      cases i with
      | zero =>
        simp only [array64, BitVec.ofNat_eq_ofNat, BitVec.zero_mul, BitVec.add_zero] at hmx ⊢
        exact ⟨_, by fperm hmx⟩
      | succ k =>
        simp only [array64] at hmx
        obtain ⟨R', h'⟩ := ih (p := p + 8#64) (i := k) (Nat.lt_of_succ_lt_succ hi) (by omega)
          (by fperm hmx)
        have hEq : p + 8#64 + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (k + 1) * 8#64 := by
          have hk : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
          rw [hk, BitVec.add_mul, BitVec.one_mul]; bv_omega
        rw [hEq] at h'; exact ⟨R', h'⟩
  have hCells : ∀ {mx : Mem 64} {Rx : Mem 64 → Prop}, (Fnb ⋆ Rx) mx →
      (∃ R0, (cell64 (cbCtx + 48#64) singH ⋆ cell64 trBuf (BitVec.ofNat 64 idx) ⋆
        cell64 (singH + BitVec.ofNat 64 idx * 8#64) (shW[idx]'hidx) ⋆ R0) mx) ∧
      (∃ R1, (cell64 (cbCtx + 56#64) sbaH ⋆ cell64 (trBuf + 8#64) b0N ⋆ R1) mx) ∧
      (∃ R2, (cell64 (cbCtx + 56#64) sbaH ⋆ cell64 (trBuf + 16#64) b1N ⋆ R2) mx) ∧
      (∃ R3, (cell64 (cbCtx + 64#64) zbaH ⋆ cell64 (trBuf + 40#64) wc ⋆ R3) mx) := by
    intro mx Rx hmx
    dsimp only [Fnb] at hmx; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
    refine ⟨?_, ⟨_, by fperm hmx⟩, ⟨_, by fperm hmx⟩, ⟨_, by fperm hmx⟩⟩
    obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp (by fperm hmx :
      (cell64 (cbCtx + 48#64) singH ⋆ (cell64 trBuf (BitVec.ofNat 64 idx) ⋆
        (array64 singH shW ⋆ _))) mx)
    obtain ⟨m3, m4, hu2, hd2, h3, h4⟩ := sep_iff.mp h2
    obtain ⟨Rsh, hRsh⟩ := hArrGet hidx hidxFit h4
    exact ⟨Rsh, by have hC := sep_iff.mpr ⟨m1, m2, hu1, hd1, h1,
      sep_iff.mpr ⟨m3, m4, hu2, hd2, h3, hRsh⟩⟩; fperm hC⟩
  obtain ⟨⟨R0, hm0C⟩, ⟨R1, hm1C⟩, _, _⟩ := hCells (by fperm hm0)
  dsimp only [lkSfNbMkExpectedTypeSpec, lkCps]
  refine ⟨singH, BitVec.ofNat 64 idx, shW[idx]'hidx, R0, hm0C, ?_⟩
  by_cases hsh0 : shW[idx]'hidx = 0#64
  · rw [ite_eq_left hsh0]
    exact hRet0 st bagEmpty m (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ st.1)
      (by rw [bagAdd_empty_left]; exact hm0)
  rw [ite_eq_right hsh0]; obtain ⟨hShLive, hShReach⟩ := hSh hsh0
  refine ⟨sbaH, b0N, R1, hm1C, lkSfNbMkAppBorrowedNatSpec_total_safe hSba hB0 hRSba hm0
    fun eB0 st1 ex1 m1 hp1 hle1 hEB0L hm1 => ?_⟩
  by_cases heb0 : eB0 = 0#64
  · rw [ite_eq_left heb0]; rw [heb0] at hm1; unfold bagOfOptPtr at hm1
    rw [ite_eq_left rfl, bagAdd_empty_left] at hm1; exact hRet0 st1 ex1 m1 hp1 hle1 hm1
  rw [ite_eq_right heb0]
  have hbo0 : bagOfOptPtr eB0 = bagSingle eB0 := by unfold bagOfOptPtr; rw [ite_eq_right heb0]
  rw [hbo0] at hm1
  obtain ⟨_, _, ⟨R2, hm2C⟩, _⟩ := hCells (by fperm hm1)
  have hSba1 : LiveExprIn st1.1 sbaH sbaE :=
    liveExprIn_mono_on hle1 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRSba hSba
  have hRSba1 : HeapReach st1.1 (fun q => 0 < bagAdd (bagSingle eB0) (bagAdd ex1 roots) q) sbaH :=
    heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      (lkHeapLeOn_reach_mono hle1 hRSba)
  refine ⟨sbaH, b1N, R2, hm2C, lkSfNbMkAppBorrowedNatSpec_total_safe hSba1
    (liveNatIn_mono_on hle1 hRB1 hB1) hRSba1 hm1 fun eB1 st2 ex2 m2 hp2 hle2 hEB1L hm2 => ?_⟩
  have hp02 := hp1.trans (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe02 := lkHeapLeOn_reach_trans hle1 (fun p o hp ho =>
    hle2 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
  by_cases heb1 : eB1 = 0#64
  · rw [ite_eq_left heb1]; rw [heb1] at hm2; unfold bagOfOptPtr at hm2
    rw [ite_eq_left rfl, bagAdd_empty_left] at hm2
    have hb2 : bagAdd ex2 (bagAdd (bagSingle eB0) (bagAdd ex1 roots)) =
        bagAdd (bagSingle eB0) (bagAdd (bagAdd ex2 ex1) roots) := by
          funext q; dsimp only [bagAdd]; omega
    rw [hb2] at hm2
    refine ⟨st2, bagAdd (bagAdd ex2 ex1) roots, Fnb, hm2, fun _ st3 ex3 m3 hp3 hle3 hm3 =>
      hRet0 st3 (bagAdd ex3 (bagAdd ex2 ex1)) m3
        (hp02.trans (hp3.mono fun _ hq => bagAdd_pos_right hq))
        (lkHeapLeOn_reach_trans hLe02 (fun p o hp ho =>
          hle3 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
        (by rwa [← bagAdd_assoc] at hm3)⟩
  rw [ite_eq_right heb1]
  have hbo1 : bagOfOptPtr eB1 = bagSingle eB1 := by unfold bagOfOptPtr; rw [ite_eq_right heb1]
  rw [hbo1] at hm2
  obtain ⟨_, _, _, ⟨R3, hm3C⟩⟩ := hCells (by fperm hm2)
  have hZba2 : LiveExprIn st2.1 zbaH zbaE :=
    liveExprIn_mono_on hLe02 (fun _ _ hp hs => TwoZoneReach.step hp hs) hRZba hZba
  have hRZba2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle eB1)
      (bagAdd ex2 (bagAdd (bagSingle eB0) (bagAdd ex1 roots))) q) zbaH :=
    heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
      (lkHeapLeOn_reach_mono hLe02 hRZba)
  refine ⟨zbaH, wc, R3, hm3C, lkSfNbMkU64ExprSpec_total_safe hZba2 hRZba2 hm2
    fun eB2 st3 ex3 m3 hp3 hle3 hEB2L hm3 => ?_⟩
  have hp03 := hp02.trans (hp3.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
  have hLe03 := lkHeapLeOn_reach_trans hLe02 (fun p o hp ho =>
    hle3 p o (heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))) hp) ho)
  by_cases heb2 : eB2 = 0#64
  · rw [ite_eq_left heb2]; rw [heb2] at hm3; unfold bagOfOptPtr at hm3
    rw [ite_eq_left rfl, bagAdd_empty_left] at hm3
    have hb3 : bagAdd ex3 (bagAdd (bagSingle eB1) (bagAdd ex2 (bagAdd (bagSingle eB0) (bagAdd ex1
      roots)))) =
        bagAdd (bagSingle eB1) (bagAdd (bagSingle eB0) (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) roots))
          := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb3] at hm3
    refine ⟨st3, bagAdd (bagSingle eB0) (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) roots), Fnb, hm3,
      fun _ st4 ex4 m4 hp4 hle4 hm4 => ?_⟩
    have hb4 : bagAdd ex4 (bagAdd (bagSingle eB0) (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) roots)) =
        bagAdd (bagSingle eB0) (bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) roots) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hb4] at hm4
    refine ⟨st4, bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) roots, Fnb, hm4,
      fun _ st5 ex5 m5 hp5 hle5 hm5 => ?_⟩
    have hp04 := hp03.trans (hp4.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
    have hLe04 := lkHeapLeOn_reach_trans hLe03 (fun p o hp ho =>
      hle4 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
    exact hRet0 st5 (bagAdd ex5 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))) m5
      (hp04.trans (hp5.mono fun _ hq => bagAdd_pos_right hq))
      (lkHeapLeOn_reach_trans hLe04 (fun p o hp ho =>
        hle5 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho))
      (by rwa [← bagAdd_assoc] at hm5)
  rw [ite_eq_right heb2]
  have hbo2 : bagOfOptPtr eB2 = bagSingle eB2 := by unfold bagOfOptPtr; rw [ite_eq_right heb2]
  rw [hbo2] at hm3
  have hSh3 : LiveExprIn st3.1 (shW[idx]'hidx) shE :=
    liveExprIn_mono_on hLe03 (fun _ _ hp hs => TwoZoneReach.step hp hs) hShReach hShLive
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr shE) hSh3) hm3
    fun st4 m4 hp4 _ hle4 hm4 => ?_
  let ex123 := bagAdd ex3 (bagAdd ex2 ex1)
  have hp04 := hp03.trans (hp4.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_right hq))))))
  have hLe04 := lkHeapLeOn_reach_trans hLe03 (fun p o _ ho => hle4 p o trivial ho)
  obtain ⟨e0V, he0L1⟩ := hEB0L heb0; obtain ⟨e1V, he1L2⟩ := hEB1L heb1
  obtain ⟨e2V, he2L3⟩ := hEB2L heb2
  have hSh4 : lkDecodeModel.denExpr st4 (shW[idx]'hidx) shE :=
    ⟨liveExprIn_ne_zero_pg (liveExprIn_mono hle4 hSh3), liveExprIn_mono hle4 hSh3⟩
  have hE0_4 : lkDecodeModel.denExpr st4 eB0 e0V :=
    let h1 := hp2.1 eB0 (.expr e0V) (bagAdd_pos_left (bagSingle_pos eB0)) ⟨heb0, he0L1⟩
    let h2 := hp3.1 eB0 (.expr e0V) (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left
      (bagSingle_pos eB0)))) h1
    hp4.1 eB0 (.expr e0V) (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos eB0)))))) h2
  have hE1_4 : lkDecodeModel.denExpr st4 eB1 e1V :=
    let h2 := hp3.1 eB1 (.expr e1V) (bagAdd_pos_left (bagSingle_pos eB1)) ⟨heb1, he1L2⟩
    hp4.1 eB1 (.expr e1V) (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left
      (bagSingle_pos eB1)))) h2
  have hE2_4 : lkDecodeModel.denExpr st4 eB2 e2V :=
    hp4.1 eB2 (.expr e2V) (bagAdd_pos_left (bagSingle_pos eB2)) ⟨heb2, he2L3⟩
  have hb4 : bagAdd (bagSingle (shW[idx]'hidx)) (bagAdd (bagSingle eB2) (bagAdd ex3
      (bagAdd (bagSingle eB1) (bagAdd ex2 (bagAdd (bagSingle eB0) (bagAdd ex1 roots)))))) =
      bagAdd (bagSingle (shW[idx]'hidx)) (bagAdd (bagSingle eB0)
        (bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd ex123 roots)))) := by
    funext q; dsimp only [ex123, bagAdd]; omega
  rw [hb4] at hm4
  refine ⟨st4, bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd ex123 roots)), shE, e0V,
    Fnb, hSh4, hE0_4, hm4,
    fun st5 ex5 m5 hp5 hle5 hm5 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp05 := hp04.trans (hp5.mono fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
      have hLe05 := lkHeapLeOn_reach_trans hLe04 (fun p o hp ho => hle5 p o
        (heapReach_mono_roots (fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho)
      have hb5 : bagAdd ex5 (bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd ex123 roots))) =
          bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd (bagAdd ex5 ex123) roots)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb5] at hm5
      refine ⟨st5, bagAdd (bagSingle eB1) (bagAdd (bagAdd ex5 ex123) roots), Fnb, hm5,
        fun _ st6 ex6 m6 hp6 hle6 hm6 => ?_⟩
      have hb6 : bagAdd ex6 (bagAdd (bagSingle eB1) (bagAdd (bagAdd ex5 ex123) roots)) =
          bagAdd (bagSingle eB1) (bagAdd (bagAdd ex6 (bagAdd ex5 ex123)) roots) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hb6] at hm6
      refine ⟨st6, bagAdd (bagAdd ex6 (bagAdd ex5 ex123)) roots, Fnb, hm6,
        fun _ st7 ex7 m7 hp7 hle7 hm7 =>
          dec_scalar1_step hm7 fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_⟩
      have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe06 := lkHeapLeOn_reach_trans hLe05 (fun p o hp ho => hle6 p o
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq)
      have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o hp ho => hle7 p o
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      exact hRet0 st8 (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 (bagAdd ex5 ex123)))) m8
        (hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)))
        (lkHeapLeOn_reach_trans hLe07 (fun p o hp ho => hle8 p o
          (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho))
        (by
          have hf : bagAdd ex8 (bagAdd ex7 (bagAdd (bagAdd ex6 (bagAdd ex5 ex123)) roots)) =
              bagAdd (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 (bagAdd ex5 ex123)))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm8),
    fun a1 st5 m5 ha1Ne hp5 hle5 hdenA1 hm5 => ?_⟩
  dsimp only; rw [ite_eq_right ha1Ne]
  have hp05 := hp04.trans (hp5.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
  have hLe05 := lkHeapLeOn_reach_trans hLe04 (fun p o _ ho => hle5 p o trivial ho)
  have hE1_5 : lkDecodeModel.denExpr st5 eB1 e1V :=
    hp5.1 eB1 (.expr e1V) (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos eB1))) hE1_4
  have hE2_5 : lkDecodeModel.denExpr st5 eB2 e2V :=
    hp5.1 eB2 (.expr e2V) (bagAdd_pos_left (bagSingle_pos eB2)) hE2_4
  have hb5 : bagAdd (bagSingle a1) (bagAdd (bagSingle eB2) (bagAdd (bagSingle eB1) (bagAdd ex123
    roots))) =
      bagAdd (bagSingle a1) (bagAdd (bagSingle eB1) (bagAdd (bagSingle eB2) (bagAdd ex123 roots)))
        := by
    funext q; dsimp only [bagAdd]; omega
  rw [hb5] at hm5
  refine ⟨st5, bagAdd (bagSingle eB2) (bagAdd ex123 roots), .app shE e0V, e1V, Fnb, hdenA1, hE1_5,
    hm5,
    fun st6 ex6 m6 hp6 hle6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe06 := lkHeapLeOn_reach_trans hLe05 (fun p o hp ho => hle6 p o
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hb6 : bagAdd ex6 (bagAdd (bagSingle eB2) (bagAdd ex123 roots)) =
          bagAdd (bagSingle eB2) (bagAdd (bagAdd ex6 ex123) roots) := by
            funext q; dsimp only [bagAdd]; omega
      rw [hb6] at hm6
      refine ⟨st6, bagAdd (bagAdd ex6 ex123) roots, Fnb, hm6, fun _ st7 ex7 m7 hp7 hle7 hm7 =>
        dec_scalar1_step hm7 fun _ st8 ex8 m8 hp8 hle8 hm8 =>
        dec_scalar1_step hm8 fun _ st9 ex9 m9 hp9 hle9 hm9 => ?_⟩
      have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq)
      have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o hp ho => hle7 p o
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      have hp08 := hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o hp ho => hle8 p o
        (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      exact hRet0 st9 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 ex123)))) m9
        (hp08.trans (hp9.mono fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
        (lkHeapLeOn_reach_trans hLe08 (fun p o hp ho => hle9 p o
          (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho))
        (by
          have hf : bagAdd ex9 (bagAdd ex8 (bagAdd ex7 (bagAdd (bagAdd ex6 ex123) roots))) =
              bagAdd (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 (bagAdd ex6 ex123)))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm9),
    fun a2 st6 m6 ha2Ne hp6 hle6 hdenA2 hm6 => ?_⟩
  dsimp only; rw [ite_eq_right ha2Ne]
  have hp06 := hp05.trans (hp6.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe06 := lkHeapLeOn_reach_trans hLe05 (fun p o _ ho => hle6 p o trivial ho)
  have hE2_6 : lkDecodeModel.denExpr st6 eB2 e2V :=
    hp6.1 eB2 (.expr e2V) (bagAdd_pos_left (bagSingle_pos eB2)) hE2_5
  refine ⟨st6, bagAdd ex123 roots, .app (.app shE e0V) e1V, e2V, Fnb, hdenA2, hE2_6, hm6,
    fun st7 ex7 m7 hp7 hle7 hm7 => by
      refine dec_scalar1_step hm7 fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_
      refine dec_scalar1_step hm8 fun _ st9 ex9 m9 hp9 hle9 hm9 => ?_
      refine dec_scalar1_step hm9 fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_
      have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq)
      have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o hp ho =>
        hle7 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hp) ho)
      have hp08 := hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o hp ho =>
        hle8 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
      have hp09 := hp08.trans (hp9.mono fun _ hq =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
      have hLe09 := lkHeapLeOn_reach_trans hLe08 (fun p o hp ho =>
        hle9 p o (heapReach_mono_roots (fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho)
      exact hRet0 st10 (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 ex123)))) m10
        (hp09.trans (hp10.mono fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))))
        (lkHeapLeOn_reach_trans hLe09 (fun p o hp ho =>
          hle10 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))) hp) ho))
        (by
          have hf : bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 (bagAdd ex123 roots)))) =
              bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 ex123)))) roots := by
            funext q; dsimp only [bagAdd]; omega
          rwa [hf] at hm10),
    fun a3 st7 m7 ha3Ne hp7 hle7 hdenA3 hm7 => ?_⟩
  refine dec_scalar1_step hm7 fun _ st8 ex8 m8 hp8 hle8 hm8 => ?_
  refine dec_scalar1_step hm8 fun _ st9 ex9 m9 hp9 hle9 hm9 => ?_
  refine dec_scalar1_step hm9 fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_
  have hp07 := hp06.trans (hp7.mono fun _ hq => bagAdd_pos_right hq)
  have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o _ ho => hle7 p o trivial ho)
  have hp08 := hp07.trans (hp8.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
  have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o hp ho =>
    hle8 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hp) ho)
  have hp09 := hp08.trans (hp9.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
  have hLe09 := lkHeapLeOn_reach_trans hLe08 (fun p o hp ho =>
    hle9 p o (heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hp) ho)
  have hp010 := hp09.trans (hp10.mono fun _ hq =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))))
  have hLe010 := lkHeapLeOn_reach_trans hLe09 (fun p o hp ho =>
    hle10 p o (heapReach_mono_roots (fun _ hq =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))) hp) ho)
  have hA3Live : ∃ eOut, LiveExprIn st10.1 a3 eOut := by
    have h1 := hp8.1 a3 (.expr _) (bagAdd_pos_left (bagSingle_pos a3)) hdenA3
    have h2 := hp9.1 a3 (.expr _) (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos a3))) h1
    have h3 := hp10.1 a3 (.expr _)
      (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos a3)))) h2
    exact ⟨_, h3.2⟩
  have hbo3 : bagOfOptPtr a3 = bagSingle a3 := by unfold bagOfOptPtr; rw [ite_eq_right ha3Ne]
  have hf : bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd (bagSingle a3) (bagAdd ex123 roots)))) =
      bagAdd (bagOfOptPtr a3) (bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 ex123))) roots) := by
    rw [hbo3]; funext q; dsimp only [bagAdd]; omega
  rw [hf] at hm10
  exact hQ a3 st10 (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 ex123))) m10 hp010 hLe010
    (fun _ => hA3Live) (by dsimp only [Fnb] at hm10; fperm hm10)

/-- **V2 4-Arg NativeBin Proof Gate Total Safety (`lkSfV2NbCheckProofSpec_total_safe`):**
proves `lkSfV2NbCheckProofSpec` over 7-word `lkSfNativeBinTrigMem` (`56` B) directly from
`lkSfV2NbMkExpectedType_7w_total_safe` + `lkSfV2NbVerifyExpTySpec_total_safe`! -/
theorem lkSfV2NbCheckProofSpec_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx cbCtx envP blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {idx : Nat} {shW : List (BitVec 64)} (hidx : idx < shW.length)
    (hidxFit : idx * 8 < 2 ^ 64)
    {b0N b1N b0Sz b1Sz wc proofE : BitVec 64}
    {shE sbaE zbaE proofExpr : LkExpr} {n0 n1 : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hwNe : wctx ≠ 0#64) (hcbNe : cbCtx ≠ 0#64)
    (henvNe : envP ≠ 0#64) (hblkNe : blk ≠ 0#64) (htrNe : trBuf ≠ 0#64) (hshNe : singH ≠ 0#64)
    (hnEnt1 : 1 ≤ nEnt.toNat) (hnEntLe : nEnt.toNat ≤ 1024) (hidxLt : idx < nEnt.toNat)
    (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st blk mvEnv mvTc)
    (hSh : shW[idx]'hidx ≠ 0#64 → LiveExprIn st.1 (shW[idx]'hidx) shE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) (shW[idx]'hidx))
    (hSba : LiveExprIn st.1 sbaH sbaE)
    (hRSba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) sbaH)
    (hZba : LiveExprIn st.1 zbaH zbaE)
    (hRZba : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) zbaH)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hPrf : LiveExprIn st.1 proofE proofExpr)
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) proofE)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆
           lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
           lkSfNativeBinTrigMem trBuf (BitVec.ofNat 64 idx) b0N b1N b0Sz b1Sz wc proofE ⋆
           array64 singH shW ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧ lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
       lkSfNativeBinTrigMem trBuf (BitVec.ofNat 64 idx) b0N b1N b0Sz b1Sz wc proofE ⋆
       array64 singH shW ⋆ F) m' → Q (prfOk, ()) m') :
    lkSfV2NbCheckProofSpec
      (lkSfNbMkExpectedTypeSpec
        (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
        (lkSfNbMkU64ExprSpec lkNatFromU64ReachSpec lkCpp0MkNatLitExprReachSpec lkIncSpec
          lkExprMkAppReachSpec)
        lkIncSpec lkDecReachSpec lkExprMkAppReachSpec)
      (lkSfV2NbVerifyExpTySpec
        (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
          (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
        (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
        c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
        core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec)
      (rt, wctx, cbCtx, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2NbCheckProofSpec, lkCps]
  rw [ite_eq_right (by rintro (h | h | h); exact hrtNe h; exact hwNe h; exact hcbNe h)]
  refine ⟨envP, blk, trBuf, singH, nEnt, _,
    by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem at hm; fperm hm, ?_⟩
  have hnEntNe : nEnt ≠ 0#64 := fun h => by subst h; simp at hnEnt1
  have hnEntNotGt : ¬ (1024#64 : BitVec 64).ult nEnt = true := by
    simp only [BitVec.ult, decide_eq_true_eq]; rw [show (1024#64 : BitVec 64).toNat = 1024 from rfl]
    omega
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h)
    · exact henvNe h
    · exact hblkNe h
    · exact htrNe h
    · exact hshNe h
    · exact hnEntNe h
    · exact hnEntNotGt h)]
  refine ⟨BitVec.ofNat 64 idx, proofE, _, by unfold lkSfNativeBinTrigMem at hm; fperm hm, ?_⟩
  have hidxUlt : (BitVec.ofNat 64 idx).ult nEnt = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; exact hidxLt
  have hpfNe : proofE ≠ 0#64 := liveExprIn_ne_zero_pg hPrf
  have hpfNs : isTaggedScalar proofE = false :=
    (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hPrf).2.1
  rw [ite_eq_right (by
    rintro (h | h | h); · rw [hidxUlt] at h; cases h
    · exact hpfNe h
    · rw [hpfNs] at h; cases h)]
  refine lkSfV2NbMkExpectedType_7w_total_safe hidx hidxFit hSh hSba hRSba hZba hRZba hB0 hB1
    (heapReach_mono_roots (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) hRB1)
    (F := TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st blk rt 0#64 mvEnv ⋆ F)
    (by fperm hm) fun expTy st1 ex1 m1 hp1 hle1 hExp1 hm1 => ?_
  have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
  have hp1On := LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp1
  have hEnv1 := sfSafeEnvInv_preserve hEnv
    (hp1On.mono (fun _ hq => bagAdd_pos_left hq) fun _ h => h) hwf1
  have hMv1 := sfSafeMvTcInv_preserve hMvTc
    (hp1On.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) fun _ h => h)
  have h1 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envP) hp1.2) (by fperm hm1)
  have hm1Up := sep_mono (fun _ => tcMem_mono_gl (d := mvTc) (stRaw := blk) (rt := rt)
    (pool := 0#64) (envRaw := mvEnv) hp1.2) (by fperm h1)
  have hp01R : LkDecodePreservesReach st st1 (bagAdd envData.bag roots)
      (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    ⟨hp1On.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun _ _ => trivial,
     fun p o hp ho => hle1 p o
       (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho⟩
  by_cases hex0 : expTy = 0#64
  · rw [ite_eq_left hex0]; subst hex0; unfold bagOfOptPtr at hm1Up
    rw [ite_eq_left rfl, bagAdd_empty_left] at hm1Up
    refine sfPropOomToWctx_from_zero (by fperm hm1Up) fun m2 hm2 => ?_
    simp only [↓reduceIte] at hm2
    exact hQ 0#32 1#32 st1 ex1 mvTc mvEnv m2 hp01R hEnv1 hMv1 (fun h => absurd rfl h) (by fperm hm2)
  rw [ite_eq_right hex0]
  have hbo : bagOfOptPtr expTy = bagSingle expTy := by unfold bagOfOptPtr; rw [ite_eq_right hex0]
  rw [hbo] at hm1Up
  have hBag1 : bagAdd (bagSingle expTy) (bagAdd ex1 (bagAdd envData.bag (bagAdd mvTc.bag roots))) =
      bagAdd (bagSingle expTy) (bagAdd envData.bag (bagAdd mvTc.bag (bagAdd ex1 roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBag1] at hm1Up
  have hPrf1 : LiveExprIn st1.1 proofE proofExpr :=
    liveExprIn_mono_on hle1 (fun _ _ hp hs => TwoZoneReach.step hp hs)
      (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hRPrf) hPrf
  have hRPrf1 : HeapReach st1.1 (fun q => 0 < bagAdd envData.bag (bagAdd ex1 roots) q) proofE :=
    heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega)
      (lkHeapLeOn_reach_mono (fun p o hp ho => hle1 p o
        (heapReach_mono_roots (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) hp) ho) hRPrf)
  let F_pg := lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv ⋆
    lkSfNativeBinTrigMem trBuf (BitVec.ofNat 64 idx) b0N b1N b0Sz b1Sz wc proofE ⋆
    array64 singH shW ⋆ F
  refine lkSfV2NbVerifyExpTySpec_total_safe core hDeqPost hEqSafe (F := F_pg) hrtNe hEnv1 hMv1 hPrf1
    hRPrf1 hex0 (hExp1 hex0)
    (fun mx hmx => by
      dsimp only [F_pg] at hmx; unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
      exact ⟨cell64 (cbCtx + 8#64) pins ⋆ cell64 (cbCtx + 16#64) np ⋆
        cell64 (cbCtx + 24#64) tbl ⋆ cell64 (cbCtx + 32#64) nEnt ⋆
        cell64 (cbCtx + 48#64) singH ⋆ cell64 (cbCtx + 56#64) sbaH ⋆
        cell64 (cbCtx + 64#64) zbaH ⋆ cell64 (cbCtx + 72#64) u64H ⋆
        cell64 (cbCtx + 80#64) mrd ⋆ cell64 (cbCtx + 88#64) fl ⋆ cell64 (cbCtx + 96#64) rsv ⋆
        cell64 trBuf (BitVec.ofNat 64 idx) ⋆ cell64 (trBuf + 8#64) b0N ⋆
        cell64 (trBuf + 16#64) b1N ⋆ cell64 (trBuf + 24#64) b0Sz ⋆
        cell64 (trBuf + 32#64) b1Sz ⋆ cell64 (trBuf + 40#64) wc ⋆
        array64 singH shW ⋆ F, by fperm hmx⟩)
    (by dsimp only [F_pg]; fperm hm1Up)
    fun prfOk werr' st' ex' mvTc' mvEnv' m' hp' hEnv' hMv' hWerr' hm' => ?_
  have hpTot : LkDecodePreservesReach st st' (bagAdd envData.bag roots)
      (fun q => q = blk ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hp01R.trans (hp'.mono (fun _ hq => by dsimp only [bagAdd] at hq ⊢; omega) fun q hq => by
      rcases hq with rfl | rfl | rfl | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr fun _ hmx =>
          sep_mem_of_left (by dsimp only [F_pg] at hmx; fperm hmx :
            (F ⋆ (lkSfNativeBinCtxMem cbCtx blk pins np tbl nEnt trBuf singH sbaH zbaH u64H
                mrd fl rsv ⋆
              lkSfNativeBinTrigMem trBuf (BitVec.ofNat 64 idx) b0N b1N b0Sz b1Sz wc proofE ⋆
              array64 singH shW)) _) hF)))
  have hbOut : bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag (bagAdd ex1 roots))) =
      bagAdd (bagAdd ex' ex1) (bagAdd envData.bag (bagAdd mvTc'.bag roots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbOut] at hm'
  have hInvOut : (lkDecodeModel.inv rt st'
      (bagAdd (bagAdd ex' ex1) (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
        uc pi cpi cenv cver ⋆ envData.mem st' envP ⋆ mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ F_pg)) m' :=
          by
    fperm hm'
  exact hQ prfOk werr' st' (bagAdd ex' ex1) mvTc' mvEnv' m' hpTot hEnv' hMv'
    (fun hok => ⟨hWerr' hok,
      ⟨liveNatIn_ne_zero_pg hInvOut (liveNatIn_mono_on hpTot.2
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRB0) hB0),
       liveNatIn_mono_on hpTot.2
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRB0) hB0⟩,
      ⟨liveNatIn_ne_zero_pg hInvOut (liveNatIn_mono_on hpTot.2
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRB1) hB1),
       liveNatIn_mono_on hpTot.2
         (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) hRB1) hB1⟩⟩)
    (by dsimp only [F_pg] at hm'; fperm hm')

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2ModeVCheckProofSpec_total_safe
#assert_std3 lkSfV2NbVerifyExpTySpec_total_safe
#assert_std3 lkSfV2NbMkExpectedType_7w_total_safe
#assert_std3 lkSfV2NbCheckProofSpec_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbGates
