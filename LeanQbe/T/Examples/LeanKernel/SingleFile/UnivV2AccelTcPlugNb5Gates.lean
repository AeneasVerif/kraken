/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Rec
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 5-Arg NativeBin Proof-Gate & Run-Bin Total Safety
(`SingleFile/UnivV2AccelTcPlugNb5Gates`)

Total memory safety (`XPost := False`, `0` leaks, `<= std3`, `0` ISA imports, `0` new
`structure`s) for `lk_sf_v2_nb5_check_proof` and `lk_sf_v2_nb5_run_bin`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Gates

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
open Decode Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti KissatWitness UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase FullWpL2Plain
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
open UnivV2AccelTcSafeCbLifts UnivV2AccelTcSafeCbModes UnivV2AccelTcSafeCbGates
open UnivV2AccelTcSafeCb UnivV2AccelTcSafeDispatch
open UnivV2AccelTcPlugNb5Rec
open FullWpBadHdr (sf_region_split sf_region_merge)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugNb5Gates leaked arch imports: {arch.toList}"

/-! ## 1. `lk_sf_v2_nb5_check_proof` Total Safety -/

private theorem nb5_checkProof_verify_step {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx nbCtx envP tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {aHwpP b0N b1N b0Sz b1Sz wc baMk expTy mvEnv : BitVec 64}
    {shW : List (BitVec 64)} {aHwpE expE : LkExpr} {n0 n1 : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData}
    {st st11 : DecodeSt} {roots ex34 : Bag} {F : Mem 64 → Prop} {m11 : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hexp0 : expTy ≠ 0#64)
    (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st tcSt mvEnv mvTc)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hPrf : LiveExprIn st.1 aHwpP aHwpE)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) aHwpP)
    (hp011 : lkDecodeModel.PreservesRoots st st11
      (bagAdd envData.bag (bagAdd mvTc.bag roots)))
    (hLe011 : LkHeapLeOn
      (HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q)) st.1 st11.1)
    (hexpD : lkDecodeModel.denExpr st11 expTy expE)
    (hm11 : (lkDecodeModel.inv rt st11
        (bagAdd (bagSingle expTy) (bagAdd (bagSingle baMk)
          (bagAdd ex34 (bagAdd envData.bag (bagAdd mvTc.bag roots))))) ⋆
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
         nbMrd nbFl nbRsv ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
       array64 singH shW ⋆ F)) m11)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = tcSt ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' tcSt mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧ lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
         nbMrd nbFl nbRsv ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
       array64 singH shW ⋆ F) m' →
      Q (prfOk, ()) m') :
    let S_ver := lkSfV2NbVerifyExpTySpec
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
      core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec
    lkCps S_ver (rt, wctx, nbCtx, expTy, ()) (fun (vr, ()) m18 =>
      lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m19 =>
      lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m20 =>
      lkCps lkDecReachSpec (rt, baMk, ()) (fun _ m21 => Q (vr, ()) m21) m20) m19) m18) m11 := by
  let R0 : Bag := bagAdd envData.bag (bagAdd mvTc.bag roots)
  let Fnb : Mem 64 → Prop :=
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
      nbMrd nbFl nbRsv ⋆
    lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
    array64 singH shW ⋆ F
  have hSubER : ∀ q, 0 < bagAdd envData.bag roots q → 0 < R0 q := fun q hq => by
    dsimp only [R0, bagAdd] at hq ⊢; omega
  have hwf11 : LkHeapWf st11.1 :=
    (lkDecodeInv_to_twoZoneExt_rc (m := m11) (by fperm hm11)).2.2.1
  have hEnv11 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st11 envP envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      ⟨fun q v hq hd => hp011.1 q v (hSubER q (bagAdd_pos_left hq)) hd,
       fun p sz tk _ hl => hp011.2 p sz tk hl⟩ hwf11
  have hMv11 : UnivSafeAddIndGlueBase.sfSafeMvTcInv st11 tcSt mvEnv mvTc :=
    sfSafeMvTcInv_preserve (KeepRaw := fun _ => True) hMvTc
      ⟨fun q v hq hd => hp011.1 q v (by dsimp only [R0, bagAdd]; omega) hd,
       fun p sz tk _ hl => hp011.2 p sz tk hl⟩
  have hPrf11 : LiveExprIn st11.1 aHwpP aHwpE :=
    liveExprIn_mono_on hLe011 (fun _ _ hr hs => TwoZoneReach.step hr hs)
      (heapReach_mono_roots hSubER hRPrf) hPrf
  have hRPrf11 : HeapReach st11.1
      (fun q => 0 < bagAdd envData.bag (bagAdd (bagSingle baMk) (bagAdd ex34 roots)) q)
      aHwpP :=
    heapReach_mono_roots
      (fun q hq => by dsimp only [bagAdd] at hq ⊢; omega)
      (lkHeapLeOn_reach_mono (fun p o h hr => hLe011 p o
        (heapReach_mono_roots hSubER h) hr) hRPrf)
  have hm11R : (lkDecodeModel.inv rt st11
      (bagAdd (bagSingle expTy) (bagAdd envData.bag
        (bagAdd mvTc.bag (bagAdd (bagSingle baMk) (bagAdd ex34 roots))))) ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆
    envData.mem st11 envP ⋆ mvTc.mem st11 tcSt rt 0#64 mvEnv ⋆ Fnb) m11 := by
    have hbg : bagAdd (bagSingle expTy) (bagAdd (bagSingle baMk) (bagAdd ex34 R0)) =
        bagAdd (bagSingle expTy) (bagAdd envData.bag
          (bagAdd mvTc.bag (bagAdd (bagSingle baMk) (bagAdd ex34 roots)))) := by
      funext q; dsimp only [R0, bagAdd]; omega
    rw [hbg] at hm11
    have h1 := sep_mono (P := envData.mem st envP) (fun _ h => envMem_mono_gl hp011.2 h)
      (by fperm hm11)
    have h2 := sep_mono (P := mvTc.mem st tcSt rt 0#64 mvEnv)
      (fun _ h => tcMem_mono_gl hp011.2 h) (by fperm h1)
    fperm h2
  refine lkSfV2NbVerifyExpTySpec_total_safe core hDeqPost hEqSafe hrtNe hEnv11 hMv11
    hPrf11 hRPrf11 hexp0 ⟨_, hexpD.2⟩
    (fun mx hmx => by
      dsimp only [Fnb] at hmx
      unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
      exact ⟨_, by framecalc using hmx⟩)
    hm11R
    fun vr werr' st12 ex12 mvTc' mvEnv' m12 hpr12 hEnv12 hMv12 hVrOk hm12 => ?_
  refine nb5_decReach_one (by fperm hm12 :
      (lkDecodeModel.inv rt st12 (bagAdd ex12 (bagAdd envData.bag
        (bagAdd mvTc'.bag (bagAdd (bagSingle baMk) (bagAdd ex34 roots))))) ⋆
       (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ envData.mem st12 envP ⋆
        mvTc'.mem st12 tcSt rt 0#64 mvEnv' ⋆ Fnb)) m12)
    fun _ st13 ex13 m13 hp13 hle13 hm13 =>
    nb5_decReach_one hm13 fun _ st14 ex14 m14 hp14 hle14 hm14 => ?_
  let exFinPre : Bag := bagAdd ex14 (bagAdd ex13 (bagAdd ex12 ex34))
  have hbg14 : bagAdd ex14 (bagAdd ex13 (bagAdd ex12 (bagAdd envData.bag
        (bagAdd mvTc'.bag (bagAdd (bagSingle baMk) (bagAdd ex34 roots)))))) =
      bagAdd (bagSingle baMk) (bagAdd exFinPre
        (bagAdd envData.bag (bagAdd mvTc'.bag roots))) := by
    funext q; dsimp only [exFinPre, bagAdd]; omega
  rw [hbg14] at hm14
  refine ⟨st14, bagAdd exFinPre (bagAdd envData.bag (bagAdd mvTc'.bag roots)), _, hm14,
    fun _ st15 ex15 m15 hp15 hle15 hm15 => ?_⟩
  have hgl12_15 : ∀ q sz tk, lkDecodeModel.rawLive st12 q sz tk →
      lkDecodeModel.rawLive st15 q sz tk := fun q sz tk hl =>
    hp15.2 q sz tk (hp14.2 q sz tk (hp13.2 q sz tk hl))
  have hSubER12 : ∀ q, 0 < bagAdd envData.bag roots q →
      0 < bagAdd envData.bag (bagAdd (bagSingle baMk) (bagAdd ex34 roots)) q := fun q hq => by
    dsimp only [bagAdd] at hq ⊢; omega
  have hpr12_15 : LkDecodePreservesReach st12 st15 (bagAdd envData.bag roots)
      (fun _ => True) := by
    have hpA : lkDecodeModel.PreservesRoots st12 st15 (bagAdd envData.bag roots) :=
      (hp13.mono (r1 := bagAdd envData.bag roots) fun q h => by
        dsimp only [bagAdd] at h ⊢; omega).trans
      ((hp14.mono (r1 := bagAdd envData.bag roots) fun q h => by
        dsimp only [bagAdd] at h ⊢; omega).trans
        (hp15.mono (r1 := bagAdd envData.bag roots) fun q h => by
          dsimp only [bagAdd] at h ⊢; omega))
    have hleA : LkHeapLeOn (HeapReach st12.1 (fun q => 0 < bagAdd envData.bag roots q))
        st12.1 st15.1 :=
      lkHeapLeOn_reach_trans
        (fun p o h hr => hle13 p o (heapReach_mono_roots
          (fun q hq => by dsimp only [bagAdd] at hq ⊢; omega) h) hr)
        (lkHeapLeOn_reach_trans
          (fun p o h hr => hle14 p o (heapReach_mono_roots
            (fun q hq => by dsimp only [bagAdd] at hq ⊢; omega) h) hr)
          (fun p o h hr => hle15 p o (heapReach_mono_roots
            (fun q hq => by dsimp only [bagAdd] at hq ⊢; omega) h) hr))
    exact ⟨⟨hpA.1, fun p sz tk _ hl => hpA.2 p sz tk hl⟩, hleA⟩
  have hpr0_11 : LkDecodePreservesReach st st11 (bagAdd envData.bag roots)
      (fun q => q = tcSt ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    ⟨⟨fun q v hq hd => hp011.1 q v (hSubER q hq) hd,
      fun p sz tk _ hl => hp011.2 p sz tk hl⟩,
     fun p o hr ho => hLe011 p o (heapReach_mono_roots hSubER hr) ho⟩
  have hpr11_12 : LkDecodePreservesReach st11 st12 (bagAdd envData.bag roots)
      (fun q => q = tcSt ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
    hpr12.mono hSubER12 fun q hq => by
      rcases hq with rfl | rfl | rfl | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr fun mF hmF =>
          sep_mem_of_left (by dsimp only [Fnb] at hmF; fperm hmF :
            (F ⋆ (lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH
                u64H nbMrd nbFl nbRsv ⋆
              lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
              array64 singH shW)) mF) hF))
  have hprTot := hpr0_11.trans (hpr11_12.trans (hpr12_15.mono (fun _ h => h)
    (fun _ _ => trivial)))
  have hwf15 : LkHeapWf st15.1 :=
    (lkDecodeInv_to_twoZoneExt_rc (m := m15) (by fperm hm15)).2.2.1
  have hEnv15 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st15 envP envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv12
      (hpr12_15.1.mono (K1 := fun _ => True) (fun _ h => bagAdd_pos_left h)
        (fun _ _ => trivial)) hwf15
  have hMv15 : UnivSafeAddIndGlueBase.sfSafeMvTcInv st15 tcSt mvEnv' mvTc' :=
    sfSafeMvTcInv_preserve (KeepRaw := fun _ => True) hMv12
      ⟨((hp13.mono fun q h => by dsimp only [bagAdd] at h ⊢; omega).trans
        ((hp14.mono fun q h => by dsimp only [bagAdd] at h ⊢; omega).trans
          (hp15.mono fun q h => by dsimp only [bagAdd] at h ⊢; omega))).1,
       fun p sz tk _ hl => hgl12_15 p sz tk hl⟩
  have hbg15 : bagAdd ex15 (bagAdd exFinPre (bagAdd envData.bag (bagAdd mvTc'.bag roots))) =
      bagAdd (bagAdd ex15 exFinPre) (bagAdd envData.bag (bagAdd mvTc'.bag roots)) := by
    funext q; simp only [bagAdd]; omega
  rw [hbg15] at hm15
  have hm15' : (lkDecodeModel.inv rt st15
      (bagAdd (bagAdd ex15 exFinPre) (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
    TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
      uc pi cpi cenv cver ⋆
    envData.mem st15 envP ⋆ mvTc'.mem st15 tcSt rt 0#64 mvEnv' ⋆ Fnb) m15 := by
    have h1 := sep_mono (P := envData.mem st12 envP) (fun _ h => envMem_mono_gl hgl12_15 h)
      (by fperm hm15)
    have h2 := sep_mono (P := mvTc'.mem st12 tcSt rt 0#64 mvEnv')
      (fun _ h => tcMem_mono_gl hgl12_15 h) (by fperm h1)
    fperm h2
  have hNatNe0 : ∀ {p : BitVec 64} {n : Nat}, LiveNatIn st15.1 p n → p ≠ 0#64 :=
    fun {p} {n} hn => by
      rcases hn with (⟨_, rfl⟩ | ⟨_, eo, _, _, _, _, _, hHp, _⟩) | ⟨_, _, _, _, hp, _⟩
      · exact lkBox_ne_zero _
      · exact (hwf15 p eo hHp).1
      · cases hp
  have hB0_15 : LiveNatIn st15.1 b0N n0 :=
    liveNatIn_mono_on hprTot.2 (heapReach_mono_roots (fun _ h => bagAdd_pos_right h) hRB0) hB0
  have hB1_15 : LiveNatIn st15.1 b1N n1 :=
    liveNatIn_mono_on hprTot.2 (heapReach_mono_roots (fun _ h => bagAdd_pos_right h) hRB1) hB1
  exact hQ vr werr' st15 (bagAdd ex15 exFinPre) mvTc' mvEnv' m15 hprTot hEnv15 hMv15
    (fun hvr => ⟨hVrOk hvr, ⟨hNatNe0 hB0_15, hB0_15⟩, ⟨hNatNe0 hB1_15, hB1_15⟩⟩)
    (by dsimp only [Fnb] at hm15'; framecalc using hm15')

private theorem nb5_checkProof_tail {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx nbCtx envP tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {aSymP aWP aHwpP b0N b1N b0Sz b1Sz wc baMk eB0 eB1 mvEnv : BitVec 64}
    {shW : List (BitVec 64)} {shE aSymE aWE aHwpE eB0V eB1V : LkExpr} {n0 n1 : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData}
    {st st3 st4 : DecodeSt} {roots ex3 ex4 : Bag} {F : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hshLen : 0 < shW.length) (hshNe : shW[0]'hshLen ≠ 0#64)
    (heb0 : eB0 ≠ 0#64) (heb1 : eB1 ≠ 0#64)
    (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st tcSt mvEnv mvTc)
    (hShL : LiveExprIn st.1 (shW[0]'hshLen) shE)
    (hRSh : HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q)
      (shW[0]'hshLen))
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hSym : LiveExprIn st.1 aSymP aSymE) (hRSym : HeapReach st.1 (fun q => 0 < roots q) aSymP)
    (hW : LiveExprIn st.1 aWP aWE) (hRW : HeapReach st.1 (fun q => 0 < roots q) aWP)
    (hPrf : LiveExprIn st.1 aHwpP aHwpE)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) aHwpP)
    (hp04 : lkDecodeModel.PreservesRoots st st4 (bagAdd envData.bag (bagAdd mvTc.bag roots)))
    (hLe04 : LkHeapLeOn
      (HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q)) st.1 st4.1)
    (hp4 : lkDecodeModel.PreservesRoots st3 st4
      (bagAdd (bagSingle eB0) (bagAdd ex3 (bagAdd (bagSingle baMk)
        (bagAdd envData.bag (bagAdd mvTc.bag roots))))))
    (heB0L3 : LiveExprIn st3.1 eB0 eB0V) (heB1L4 : LiveExprIn st4.1 eB1 eB1V)
    (hPropOom : ∀ {mX : Mem 64} {R_w : Mem 64 → Prop} {K : Mem 64 → Prop},
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ R_w) mX →
      (∀ mY, (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
        uc pi cpi cenv cver ⋆ R_w) mY → K mY) →
      sfPropOomToWctx wctx 15#32 mX K)
    (hOomRet : ∀ (stX : DecodeSt) (exX : Bag) (mX : Mem 64),
      lkDecodeModel.PreservesRoots st stX (bagAdd envData.bag (bagAdd mvTc.bag roots)) →
      LkHeapLeOn
        (HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q)) st.1 stX.1 →
      (lkDecodeModel.inv rt stX (bagAdd exX (bagAdd envData.bag (bagAdd mvTc.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
         nbMrd nbFl nbRsv ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
       array64 singH shW ⋆ F) mX → Q (0#32, ()) mX)
    (hOomDec11Ba : ∀ (stX : DecodeSt) (exX : Bag) (mX : Mem 64),
      lkDecodeModel.PreservesRoots st stX (bagAdd envData.bag (bagAdd mvTc.bag roots)) →
      LkHeapLeOn
        (HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q)) st.1 stX.1 →
      (lkDecodeModel.inv rt stX
          (bagAdd (bagSingle baMk) (bagAdd exX (bagAdd envData.bag (bagAdd mvTc.bag roots)))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
         nbMrd nbFl nbRsv ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
       array64 singH shW ⋆ F) mX →
      lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ mA =>
        lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ mB =>
          lkCps lkDecReachSpec (rt, baMk, ()) (fun _ mC => Q (0#32, ()) mC) mB) mA) mX)
    (hm4 : (lkDecodeModel.inv rt st4
          (bagAdd (bagSingle eB1) (bagAdd ex4 (bagAdd (bagSingle eB0)
            (bagAdd ex3 (bagAdd (bagSingle baMk)
              (bagAdd envData.bag (bagAdd mvTc.bag roots))))))) ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
           uc pi cpi cenv cver ⋆
         envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
         lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
           nbMrd nbFl nbRsv ⋆
         lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
         array64 singH shW ⋆ F)) m4)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = tcSt ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' tcSt mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧ lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
         nbMrd nbFl nbRsv ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
       array64 singH shW ⋆ F) m' →
      Q (prfOk, ()) m') :
    let S_ver := lkSfV2NbVerifyExpTySpec
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
      core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec
    lkCps lkIncSpec (shW[0]'hshLen, ()) (fun () m11 =>
      lkCps lkIncSpec (aSymP, ()) (fun () m12 =>
      lkCps lkExprMkAppReachSpec (rt, shW[0]'hshLen, aSymP, ()) (fun (p1, ()) m13 =>
      if p1 = 0#64 then
        sfPropOomToWctx wctx 15#32 m13 fun m14 =>
          lkCps lkDecReachSpec (rt, eB1, ()) (fun _ m15 =>
          lkCps lkDecReachSpec (rt, eB0, ()) (fun _ m16 =>
          lkCps lkDecReachSpec (rt, baMk, ()) (fun _ m17 => Q (0#32, ()) m17) m16) m15) m14
      else lkCps lkExprMkAppReachSpec (rt, p1, eB0, ()) (fun (p2, ()) m14 =>
        if p2 = 0#64 then
          sfPropOomToWctx wctx 15#32 m14 fun m15 =>
            lkCps lkDecReachSpec (rt, eB1, ()) (fun _ m16 =>
            lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m17 =>
            lkCps lkDecReachSpec (rt, baMk, ()) (fun _ m18 => Q (0#32, ()) m18) m17) m16) m15
        else lkCps lkExprMkAppReachSpec (rt, p2, eB1, ()) (fun (p3, ()) m15 =>
          if p3 = 0#64 then
            sfPropOomToWctx wctx 15#32 m15 fun m16 =>
              lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m17 =>
              lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m18 =>
              lkCps lkDecReachSpec (rt, baMk, ()) (fun _ m19 => Q (0#32, ()) m19) m18) m17) m16
          else lkCps lkIncSpec (aWP, ()) (fun () m16 =>
            lkCps lkExprMkAppReachSpec (rt, p3, aWP, ()) (fun (expTy, ()) m17 =>
            if expTy = 0#64 then
              sfPropOomToWctx wctx 15#32 m17 fun m18 =>
                lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m19 =>
                lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m20 =>
                lkCps lkDecReachSpec (rt, baMk, ()) (fun _ m21 => Q (0#32, ()) m21) m20) m19) m18
            else lkCps S_ver (rt, wctx, nbCtx, expTy, ()) (fun (vr, ()) m18 =>
              lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m19 =>
              lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ m20 =>
              lkCps lkDecReachSpec (rt, baMk, ()) (fun _ m21 => Q (vr, ()) m21) m20) m19) m18)
              m17) m16) m15) m14) m13) m12) m11) m4 := by
  let R0 : Bag := bagAdd envData.bag (bagAdd mvTc.bag roots)
  let Fnb : Mem 64 → Prop :=
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
      nbMrd nbFl nbRsv ⋆
    lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
    array64 singH shW ⋆ F
  let Fcall : Mem 64 → Prop :=
    TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ Fnb
  have hSubER : ∀ q, 0 < bagAdd envData.bag roots q → 0 < R0 q := fun q hq => by
    dsimp only [R0, bagAdd] at hq ⊢; omega
  have hSubR : ∀ q, 0 < roots q → 0 < R0 q := fun q hq => by
    dsimp only [R0, bagAdd] at hq ⊢; omega
  -- Step 4: `inc(wpHead)`, `inc(aSym)`, `p1 = mkApp(wpHead, aSym)`
  have hSh4 : LiveExprIn st4.1 (shW[0]'hshLen) shE :=
    liveExprIn_mono_on hLe04 (fun _ _ hr hs => TwoZoneReach.step hr hs) hRSh hShL
  have hSym4 : LiveExprIn st4.1 aSymP aSymE :=
    liveExprIn_mono_on hLe04 (fun _ _ hr hs => TwoZoneReach.step hr hs)
      (heapReach_mono_roots hSubR hRSym) hSym
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr shE) hSh4) hm4
    fun st5 m5 hp5 _ hle5 hm5 =>
    lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr aSymE) (liveExprIn_mono hle5 hSym4)) hm5
      fun st6 m6 hp6 _ hle6 hm6 => ?_
  have hp06 := hp04.trans ((hp5.mono fun _ h =>
    bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_right h))))).trans
    (hp6.mono fun _ h =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_right h)))))))
  have hLe06 := lkHeapLeOn_reach_trans hLe04
    (fun p o _ ho =>
      let ⟨o1, h1, hp1, ht1, ho1, hc1⟩ := hle5 p o trivial ho
      let ⟨o2, h2, hp2, ht2, ho2, hc2⟩ := hle6 p o1 trivial h1
      ⟨o2, h2, hp2.trans hp1, ht2.trans ht1, ho2.trans ho1, hc2.trans hc1⟩)
  have hSh6 : lkDecodeModel.denExpr st6 (shW[0]'hshLen) shE :=
    ⟨hshNe, liveExprIn_mono hle6 (liveExprIn_mono hle5 hSh4)⟩
  have hSym6 : lkDecodeModel.denExpr st6 aSymP aSymE :=
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hSym).1,
     liveExprIn_mono hle6 (liveExprIn_mono hle5 hSym4)⟩
  have hEB0_6 : lkDecodeModel.denExpr st6 eB0 eB0V :=
    let h4 := hp4.1 eB0 (.expr eB0V) (bagAdd_pos_left (bagSingle_pos eB0)) ⟨heb0, heB0L3⟩
    let h5 := hp5.1 eB0 (.expr eB0V) (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_left (bagSingle_pos eB0)))) h4
    hp6.1 eB0 (.expr eB0V) (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_left (bagSingle_pos eB0))))) h5
  have hEB1_6 : lkDecodeModel.denExpr st6 eB1 eB1V :=
    let h5 := hp5.1 eB1 (.expr eB1V) (bagAdd_pos_left (bagSingle_pos eB1)) ⟨heb1, heB1L4⟩
    hp6.1 eB1 (.expr eB1V) (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos eB1))) h5
  let ex34 : Bag := bagAdd ex4 ex3
  have hbg6 : bagAdd (bagSingle aSymP) (bagAdd (bagSingle (shW[0]'hshLen))
        (bagAdd (bagSingle eB1) (bagAdd ex4 (bagAdd (bagSingle eB0)
          (bagAdd ex3 (bagAdd (bagSingle baMk) R0)))))) =
      bagAdd (bagSingle (shW[0]'hshLen)) (bagAdd (bagSingle aSymP)
        (bagAdd (bagSingle eB1) (bagAdd (bagSingle eB0)
          (bagAdd (bagSingle baMk) (bagAdd ex34 R0))))) := by
    funext q; dsimp only [ex34, bagAdd]; omega
  rw [hbg6] at hm6
  refine ⟨st6, bagAdd (bagSingle eB1) (bagAdd (bagSingle eB0)
      (bagAdd (bagSingle baMk) (bagAdd ex34 R0))), shE, aSymE, Fcall, hSh6, hSym6,
    by dsimp only [Fcall, Fnb]; fperm hm6, ?_, ?_⟩
  · -- OOM in `p1`
    intro st7 ex7 m7 hp7 hle7 hm7
    dsimp only; rw [ite_eq_left rfl]
    refine hPropOom (by dsimp only [Fcall] at hm7; framecalc using hm7) fun m8 hm8 => ?_
    have hbg : bagAdd ex7 (bagAdd (bagSingle eB1) (bagAdd (bagSingle eB0)
          (bagAdd (bagSingle baMk) (bagAdd ex34 R0)))) =
        bagAdd (bagSingle eB1) (bagAdd (bagSingle eB0) (bagAdd (bagSingle baMk)
          (bagAdd (bagAdd ex7 ex34) R0))) := by funext q; simp only [bagAdd]; omega
    rw [hbg] at hm8
    refine ⟨st7, bagAdd (bagSingle eB0) (bagAdd (bagSingle baMk)
        (bagAdd (bagAdd ex7 ex34) R0)), _, by framecalc using hm8,
      fun _ st8 ex8 m8' hp8 hle8 hm8' => ?_⟩
    have hbg8 : bagAdd ex8 (bagAdd (bagSingle eB0) (bagAdd (bagSingle baMk)
          (bagAdd (bagAdd ex7 ex34) R0))) =
        bagAdd (bagSingle eB0) (bagAdd (bagSingle baMk)
          (bagAdd (bagAdd ex8 (bagAdd ex7 ex34)) R0)) := by funext q; simp only [bagAdd]; omega
    rw [hbg8] at hm8'
    refine ⟨st8, bagAdd (bagSingle baMk) (bagAdd (bagAdd ex8 (bagAdd ex7 ex34)) R0), _, hm8',
      fun _ st9 ex9 m9 hp9 hle9 hm9 => ?_⟩
    have hbg9 : bagAdd ex9 (bagAdd (bagSingle baMk) (bagAdd (bagAdd ex8 (bagAdd ex7 ex34)) R0)) =
        bagAdd (bagSingle baMk) (bagAdd (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 ex34))) R0) := by
      funext q; simp only [bagAdd]; omega
    rw [hbg9] at hm9
    refine ⟨st9, bagAdd (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 ex34))) R0, _, hm9,
      fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_⟩
    have hbg10 : bagAdd ex10 (bagAdd (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 ex34))) R0) =
        bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 (bagAdd ex7 ex34)))) R0 := by
      funext q; simp only [bagAdd]; omega
    rw [hbg10] at hm10
    exact hOomRet st10 _ m10
      (hp06.trans ((hp7.mono fun _ h =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h)))).trans
        ((hp8.mono fun _ h =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))).trans
          ((hp9.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans
            (hp10.mono fun _ h => bagAdd_pos_right h)))))
      (lkHeapLeOn_reach_trans hLe06 (lkHeapLeOn_reach_trans
        (fun p o h hr => hle7 p o (heapReach_mono_roots (fun _ hq =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))) h) hr)
        (lkHeapLeOn_reach_trans
          (fun p o h hr => hle8 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) h) hr)
          (lkHeapLeOn_reach_trans
            (fun p o h hr => hle9 p o (heapReach_mono_roots
              (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) h) hr)
            (fun p o h hr => hle10 p o (heapReach_mono_roots
              (fun _ hq => bagAdd_pos_right hq) h) hr)))))
      (by fperm hm10)
  · -- Step 5: `p2 = mkApp(p1, eB0)`
    intro p1 st7 m7 hp1Ne hp7 hle7 hp1D hm7
    dsimp only; rw [ite_eq_right hp1Ne]
    have hp07 := hp06.trans (hp7.mono fun _ h =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))))
    have hLe07 := lkHeapLeOn_reach_trans hLe06 (fun p o _ ho => hle7 p o trivial ho)
    have hEB0_7 : lkDecodeModel.denExpr st7 eB0 eB0V :=
      hp7.1 eB0 (.expr eB0V) (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos eB0))) hEB0_6
    have hEB1_7 : lkDecodeModel.denExpr st7 eB1 eB1V :=
      hp7.1 eB1 (.expr eB1V) (bagAdd_pos_left (bagSingle_pos eB1)) hEB1_6
    have hbg7 : bagAdd (bagSingle p1) (bagAdd (bagSingle eB1) (bagAdd (bagSingle eB0)
          (bagAdd (bagSingle baMk) (bagAdd ex34 R0)))) =
        bagAdd (bagSingle p1) (bagAdd (bagSingle eB0) (bagAdd (bagSingle eB1)
          (bagAdd (bagSingle baMk) (bagAdd ex34 R0)))) := by funext q; simp only [bagAdd]; omega
    rw [hbg7] at hm7
    refine ⟨st7, bagAdd (bagSingle eB1) (bagAdd (bagSingle baMk) (bagAdd ex34 R0)),
      .app shE aSymE, eB0V, Fcall, hp1D, hEB0_7, hm7, ?_, ?_⟩
    · -- OOM in `p2`
      intro st8 ex8 m8 hp8 hle8 hm8
      dsimp only; rw [ite_eq_left rfl]
      refine hPropOom (by dsimp only [Fcall] at hm8; framecalc using hm8) fun m9 hm9 => ?_
      have hbg : bagAdd ex8 (bagAdd (bagSingle eB1) (bagAdd (bagSingle baMk) (bagAdd ex34 R0))) =
          bagAdd (bagSingle eB1) (bagAdd (bagSingle baMk) (bagAdd (bagAdd ex8 ex34) R0)) := by
        funext q; simp only [bagAdd]; omega
      rw [hbg] at hm9
      refine ⟨st8, bagAdd (bagSingle baMk) (bagAdd (bagAdd ex8 ex34) R0), _,
        by framecalc using hm9, fun _ st9 ex9 m9' hp9 hle9 hm9' => ?_⟩
      refine nb5_decReach_one hm9' fun _ st10 ex10 m10 hp10 hle10 hm10 => ?_
      have hbg10 : bagAdd ex10 (bagAdd ex9 (bagAdd (bagSingle baMk)
            (bagAdd (bagAdd ex8 ex34) R0))) =
          bagAdd (bagSingle baMk) (bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 ex34))) R0) := by
        funext q; simp only [bagAdd]; omega
      rw [hbg10] at hm10
      refine ⟨st10, bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 ex34))) R0, _, hm10,
        fun _ st11 ex11 m11 hp11 hle11 hm11 => ?_⟩
      have hbg11 : bagAdd ex11 (bagAdd (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 ex34))) R0) =
          bagAdd (bagAdd ex11 (bagAdd ex10 (bagAdd ex9 (bagAdd ex8 ex34)))) R0 := by
        funext q; simp only [bagAdd]; omega
      rw [hbg11] at hm11
      exact hOomRet st11 _ m11
        (hp07.trans ((hp8.mono fun _ h =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))).trans
          ((hp9.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans
            ((hp10.mono fun _ h =>
              bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))).trans
              (hp11.mono fun _ h => bagAdd_pos_right h)))))
        (lkHeapLeOn_reach_trans hLe07 (lkHeapLeOn_reach_trans
          (fun p o h hr => hle8 p o (heapReach_mono_roots (fun _ hq =>
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) h) hr)
          (lkHeapLeOn_reach_trans
            (fun p o h hr => hle9 p o (heapReach_mono_roots
              (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) h) hr)
            (lkHeapLeOn_reach_trans
              (fun p o h hr => hle10 p o (heapReach_mono_roots (fun _ hq =>
                bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) h) hr)
              (fun p o h hr => hle11 p o (heapReach_mono_roots
                (fun _ hq => bagAdd_pos_right hq) h) hr)))))
        (by fperm hm11)
    · -- Step 6: `p3 = mkApp(p2, eB1)`
      intro p2 st8 m8 hp2Ne hp8 hle8 hp2D hm8
      dsimp only; rw [ite_eq_right hp2Ne]
      have hp08 := hp07.trans (hp8.mono fun _ h =>
        bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h)))
      have hLe08 := lkHeapLeOn_reach_trans hLe07 (fun p o _ ho => hle8 p o trivial ho)
      have hEB1_8 : lkDecodeModel.denExpr st8 eB1 eB1V :=
        hp8.1 eB1 (.expr eB1V) (bagAdd_pos_left (bagSingle_pos eB1)) hEB1_7
      refine ⟨st8, bagAdd (bagSingle baMk) (bagAdd ex34 R0),
        .app (.app shE aSymE) eB0V, eB1V, Fcall, hp2D, hEB1_8, hm8, ?_, ?_⟩
      · -- OOM in `p3`
        intro st9 ex9 m9 hp9 hle9 hm9
        dsimp only; rw [ite_eq_left rfl]
        refine hPropOom (by dsimp only [Fcall] at hm9; framecalc using hm9) fun m10 hm10 => ?_
        have hbg : bagAdd ex9 (bagAdd (bagSingle baMk) (bagAdd ex34 R0)) =
            bagAdd (bagSingle baMk) (bagAdd (bagAdd ex9 ex34) R0) := by
          funext q; simp only [bagAdd]; omega
        rw [hbg] at hm10
        exact hOomDec11Ba st9 (bagAdd ex9 ex34) m10
          (hp08.trans (hp9.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)))
          (lkHeapLeOn_reach_trans hLe08
            (fun p o h hr => hle9 p o (heapReach_mono_roots
              (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) h) hr))
          (by framecalc using hm10)
      · -- Step 7: `inc(aW)`, `expTy = mkApp(p3, aW)`
        intro p3 st9 m9 hp3Ne hp9 hle9 hp3D hm9
        dsimp only; rw [ite_eq_right hp3Ne]
        have hp09 := hp08.trans (hp9.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h))
        have hLe09 := lkHeapLeOn_reach_trans hLe08 (fun p o _ ho => hle9 p o trivial ho)
        have hW9 : LiveExprIn st9.1 aWP aWE :=
          liveExprIn_mono_on hLe09 (fun _ _ hr hs => TwoZoneReach.step hr hs)
            (heapReach_mono_roots hSubR hRW) hW
        refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .expr aWE) hW9) hm9
          fun st10 m10 hp10 _ hle10 hm10 => ?_
        have hp010 := hp09.trans (hp10.mono fun _ h =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h)))
        have hLe010 := lkHeapLeOn_reach_trans hLe09 (fun p o _ ho => hle10 p o trivial ho)
        have hp3D10 : lkDecodeModel.denExpr st10 p3 (.app (.app (.app shE aSymE) eB0V) eB1V) :=
          ⟨hp3Ne, liveExprIn_mono hle10 hp3D.2⟩
        have hW10 : lkDecodeModel.denExpr st10 aWP aWE :=
          ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hW).1, liveExprIn_mono hle10 hW9⟩
        have hbg10 : bagAdd (bagSingle aWP) (bagAdd (bagSingle p3)
              (bagAdd (bagSingle baMk) (bagAdd ex34 R0))) =
            bagAdd (bagSingle p3) (bagAdd (bagSingle aWP)
              (bagAdd (bagSingle baMk) (bagAdd ex34 R0))) := by
          funext q; simp only [bagAdd]; omega
        rw [hbg10] at hm10
        refine ⟨st10, bagAdd (bagSingle baMk) (bagAdd ex34 R0),
          .app (.app (.app shE aSymE) eB0V) eB1V, aWE, Fcall, hp3D10, hW10, hm10, ?_, ?_⟩
        · -- OOM in `expTy`
          intro st11 ex11 m11 hp11 hle11 hm11
          dsimp only; rw [ite_eq_left rfl]
          refine hPropOom (by dsimp only [Fcall] at hm11; framecalc using hm11) fun m12 hm12 => ?_
          have hbg : bagAdd ex11 (bagAdd (bagSingle baMk) (bagAdd ex34 R0)) =
              bagAdd (bagSingle baMk) (bagAdd (bagAdd ex11 ex34) R0) := by
            funext q; simp only [bagAdd]; omega
          rw [hbg] at hm12
          exact hOomDec11Ba st11 (bagAdd ex11 ex34) m12
            (hp010.trans (hp11.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)))
            (lkHeapLeOn_reach_trans hLe010
              (fun p o h hr => hle11 p o (heapReach_mono_roots
                (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) h) hr))
            (by framecalc using hm12)
        · -- Step 8: `lkSfV2NbVerifyExpTySpec_total_safe` + `dec(1); dec(1); dec(baMk)`!
          intro expTy st11 m11 hexp0 hp11 hle11 hexpD hm11
          dsimp only; rw [ite_eq_right hexp0]
          have hp011 := hp010.trans (hp11.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h))
          have hLe011 := lkHeapLeOn_reach_trans hLe010 (fun p o _ ho => hle11 p o trivial ho)
          exact nb5_checkProof_verify_step core hDeqPost hEqSafe hrtNe hexp0 hEnv hMvTc hB0 hB1
            hRB0 hRB1 hPrf hRPrf hp011 hLe011 hexpD (by dsimp only [Fcall, Fnb] at hm11; fperm hm11)
            hQ

public section

/-- Total memory safety of `lk_sf_v2_nb5_check_proof` (5-arg NativeBin expected type builder
and Pass-1 proof verification). -/
theorem lkSfV2Nb5CheckProof_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool} {ro : RoState} {rt : BitVec 64}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {wctx nbCtx envP tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {e e1P e2P e3P e4P aSymP aWP aHwpP b0N b1N b0Sz b1Sz wc baMkNm mvEnv : BitVec 64}
    {shW : List (BitVec 64)} {shE aSymE aWE aHwpE : LkExpr} {baNm : LkName} {n0 n1 : Nat}
    {envData : LkDecodeEnvData} {mvTc : LkDecodeTcStateData}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hshLen : 0 < shW.length)
    (hEnv : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData)
    (hMvTc : UnivSafeAddIndGlueBase.sfSafeMvTcInv st tcSt mvEnv mvTc)
    (hSh : shW[0]'hshLen ≠ 0#64 → LiveExprIn st.1 (shW[0]'hshLen) shE ∧
      HeapReach st.1 (fun q => 0 < bagAdd envData.bag (bagAdd mvTc.bag roots) q) (shW[0]'hshLen))
    (hBaL : LiveNameIn st.1 baMkNm baNm)
    (hB0 : LiveNatIn st.1 b0N n0) (hB1 : LiveNatIn st.1 b1N n1)
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hSym : LiveExprIn st.1 aSymP aSymE) (hRSym : HeapReach st.1 (fun q => 0 < roots q) aSymP)
    (hW : LiveExprIn st.1 aWP aWE) (hRW : HeapReach st.1 (fun q => 0 < roots q) aWP)
    (hPrf : LiveExprIn st.1 aHwpP aHwpE)
    (hRPrf : HeapReach st.1 (fun q => 0 < bagAdd envData.bag roots q) aHwpP)
    (hCt0 : ∃ s0, LkTwoZoneCtor st.1 LkPersistMap.empty e 5 [e1P, aHwpP] s0)
    (hCt1 : ∃ s1, LkTwoZoneCtor st.1 LkPersistMap.empty e1P 5 [e2P, aWP] s1)
    (hCt2 : ∃ s2 b1, LkTwoZoneCtor st.1 LkPersistMap.empty e2P 5 [e3P, b1] s2)
    (hCt3 : ∃ s3 b0, LkTwoZoneCtor st.1 LkPersistMap.empty e3P 5 [e4P, b0] s3)
    (hCt4 : ∃ s4 hd, LkTwoZoneCtor st.1 LkPersistMap.empty e4P 5 [hd, aSymP] s4)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd mvTc.bag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver ⋆
           envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
           lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
             nbMrd nbFl nbRsv ⋆
           lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
           array64 singH shW ⋆ F) m)
    (hQ : ∀ (prfOk werr' : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64) (m' : Mem 64),
      LkDecodePreservesReach st st' (bagAdd envData.bag roots)
        (fun q => q = tcSt ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv st' tcSt mvEnv' mvTc' →
      (prfOk ≠ 0#32 → werr' = 0#32 ∧
        lkDecodeModel.den st' b0N (.nat n0) ∧ lkDecodeModel.den st' b1N (.nat n1)) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
         nbMrd nbFl nbRsv ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
       array64 singH shW ⋆ F) m' →
      Q (prfOk, ()) m') :
    lkCps (lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstReachSpec
        (lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec)
        lkExprMkAppReachSpec lkDecReachSpec
        (lkSfV2NbVerifyExpTySpec
          (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
            (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
          (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
          c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
          core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec))
      (rt, wctx, nbCtx, e, baMkNm, ()) Q m := by
  let R0 : Bag := bagAdd envData.bag (bagAdd mvTc.bag roots)
  let Fnb : Mem 64 → Prop :=
    lkSfNativeBinCtxMem nbCtx tcSt pins np tbl nEnt nbTrig singH sbaH zbaH u64H
      nbMrd nbFl nbRsv ⋆
    lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N b0Sz b1Sz wc aHwpP ⋆
    array64 singH shW ⋆ F
  let Fcall : Mem 64 → Prop :=
    TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ Fnb
  have hSubER : ∀ q, 0 < bagAdd envData.bag roots q → 0 < R0 q := fun q hq => by
    dsimp only [R0, bagAdd] at hq ⊢; omega
  have hSubR : ∀ q, 0 < roots q → 0 < R0 q := fun q hq => by
    dsimp only [R0, bagAdd] at hq ⊢; omega
  have hShHead : ∃ Rs, (cell64 (nbCtx + 40#64) nbTrig ⋆ cell64 (nbCtx + 48#64) singH ⋆
      cell64 nbTrig 0#64 ⋆ cell64 (singH + 0#64 * 8#64) (shW[0]'hshLen) ⋆ Rs) m := by
    rcases shW with _ | ⟨sh0, shTl⟩
    · simp at hshLen
    · unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem array64 at hm
      simp only [List.getElem_cons_zero, BitVec.zero_mul, BitVec.add_zero]
      exact ⟨_, by framecalc using hm⟩
  obtain ⟨Rsh, hmSh⟩ := hShHead
  dsimp only [lkSfV2Nb5CheckProofSpec, lkCps]
  refine ⟨nbTrig, singH, 0#64, shW[0]'hshLen, Rsh, hmSh, ?_⟩
  by_cases hbad : shW[0]'hshLen = 0#64 ∨ baMkNm = 0#64
  · rw [ite_eq_left hbad]
    exact hQ 0#32 0#32 st bagEmpty mvTc mvEnv m (LkDecodePreservesReach.refl _ _ _) hEnv hMvTc
      (fun h => absurd rfl h) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right hbad]
  have ⟨hshNe, hbaNe⟩ := not_or.mp hbad
  obtain ⟨hShL, hRSh⟩ := hSh hshNe
  -- 6 RO ctor gets from `e` via `lkDecodeInv_split_mObj`:
  obtain ⟨_, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj (by fperm hm :
    (lkDecodeModel.inv rt st R0 ⋆ Fcall) m)
  have hCtorGet : ∀ {p x0 x1 : BitVec 64} {s : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p 5 [x0, x1] s →
      (∃ R, (cell64 (p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64))) x0 ⋆ R) m) ∧
      (∃ R, (cell64 (p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64))) x1 ⋆ R) m) :=
    fun {p x0 x1 s} hct => by
      obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
      rcases harr with ⟨Ra, hma⟩
      have hA0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = p + 8#64 := by
        change p + 8#64 + 0#64 = p + 8#64; bv_omega
      have hA1 : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = p + 16#64 := by
        change p + 8#64 + 8#64 = p + 16#64; bv_omega
      rw [hA0, hA1]
      have hm1 := sep_mono (P := Eq mObj) (fun _ hx => hx ▸ hma) (by fperm hmSp : (Eq mObj ⋆ _) m)
      simp only [array64, BitVec.add_assoc] at hm1
      rw [show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hm1
      exact ⟨⟨_, by fperm hm1⟩, ⟨_, by fperm hm1⟩⟩
  obtain ⟨s0, hct0⟩ := hCt0; obtain ⟨s1, hct1⟩ := hCt1
  obtain ⟨s2, _, hct2⟩ := hCt2; obtain ⟨s3, _, hct3⟩ := hCt3; obtain ⟨s4, _, hct4⟩ := hCt4
  obtain ⟨⟨Rg0, hmg0⟩, _⟩ := hCtorGet hct0
  obtain ⟨⟨Rg2, hmg2⟩, ⟨Rg1, hmg1⟩⟩ := hCtorGet hct1
  obtain ⟨⟨Rg3, hmg3⟩, _⟩ := hCtorGet hct2
  obtain ⟨⟨Rg4, hmg4⟩, _⟩ := hCtorGet hct3
  obtain ⟨_, ⟨Rg5, hmg5⟩⟩ := hCtorGet hct4
  refine ⟨e1P, Rg0, hmg0, aWP, Rg1, hmg1, e2P, Rg2, hmg2, e3P, Rg3, hmg3, e4P, Rg4, hmg4,
    aSymP, Rg5, hmg5, ?_⟩
  have hm0 : (lkDecodeModel.inv rt st R0 ⋆ Fcall) m := by dsimp only [R0, Fcall, Fnb]; fperm hm
  -- Helper: `sfPropOomToWctx` step on `wctx` (`werr: 0#32 -> 1#32`)
  have hPropOom : ∀ {mX : Mem 64} {R_w : Mem 64 → Prop} {K : Mem 64 → Prop},
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ R_w) mX →
      (∀ mY, (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
        uc pi cpi cenv cver ⋆ R_w) mY → K mY) →
      sfPropOomToWctx wctx 15#32 mX K := by
    intro mX R_w K hmX hK
    dsimp only [sfPropOomToWctx]; rw [ite_eq_left rfl]
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hmX; framecalc using hmX,
      fun mY hmY => hK mY (by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; framecalc using hmY)⟩
  -- Helper: OOM exit after `sfPropOomToWctx` (werr' = 1#32)
  have hOomRet : ∀ (stX : DecodeSt) (exX : Bag) (mX : Mem 64),
      lkDecodeModel.PreservesRoots st stX R0 →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < R0 q)) st.1 stX.1 →
      (lkDecodeModel.inv rt stX (bagAdd exX R0) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ Fnb) mX →
      Q (0#32, ()) mX := by
    intro stX exX mX hpX hleX hmX
    have hpr : LkDecodePreservesReach st stX (bagAdd envData.bag roots)
        (fun q => q = tcSt ∨ q = wctx ∨ q = envP ∨ ∀ mF, F mF → q ∈ mF) :=
      ⟨⟨fun q v hq hd => hpX.1 q v (hSubER q hq) hd, fun p sz tk _ hl => hpX.2 p sz tk hl⟩,
       fun p o hr ho => hleX p o (heapReach_mono_roots hSubER hr) ho⟩
    have hwfX : LkHeapWf stX.1 :=
      (lkDecodeInv_to_twoZoneExt_rc (m := mX) (by framecalc using hmX)).2.2.1
    have hEnvX : UnivDeclStepTotalSafeBase.sfSafeEnvInv stX envP envData :=
      sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
        ⟨fun q v hq hd => hpX.1 q v (hSubER q (bagAdd_pos_left hq)) hd,
         fun p sz tk _ hl => hpX.2 p sz tk hl⟩ hwfX
    have hMvX : UnivSafeAddIndGlueBase.sfSafeMvTcInv stX tcSt mvEnv mvTc :=
      sfSafeMvTcInv_preserve (KeepRaw := fun _ => True) hMvTc
        ⟨fun q v hq hd => hpX.1 q v (by dsimp only [R0, bagAdd]; omega) hd,
         fun p sz tk _ hl => hpX.2 p sz tk hl⟩
    have hmX1 : (lkDecodeModel.inv rt stX (bagAdd exX R0) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
          uc pi cpi cenv cver ⋆
        envData.mem stX envP ⋆ mvTc.mem stX tcSt rt 0#64 mvEnv ⋆ Fnb) mX := by
      have h1 := sep_mono (P := envData.mem st envP) (fun _ h => envMem_mono_gl hpX.2 h)
        (by fperm hmX)
      have h2 := sep_mono (P := mvTc.mem st tcSt rt 0#64 mvEnv) (fun _ h => tcMem_mono_gl hpX.2 h)
        (by fperm h1)
      fperm h2
    exact hQ 0#32 1#32 stX exX mvTc mvEnv mX hpr hEnvX hMvX (fun h => absurd rfl h)
      (by dsimp only [R0, Fnb] at hmX1; framecalc using hmX1)
  -- Helper: OOM cleanup chain `dec(1#64); dec(1#64); dec(baMk)` returning `0#32` with `werr' =
  -- 1#32`
  have hOomDec11Ba : ∀ (baMk : BitVec 64) (stX : DecodeSt) (exX : Bag) (mX : Mem 64),
      lkDecodeModel.PreservesRoots st stX R0 →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < R0 q)) st.1 stX.1 →
      (lkDecodeModel.inv rt stX (bagAdd (bagSingle baMk) (bagAdd exX R0)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
         uc pi cpi cenv cver ⋆
       envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ Fnb) mX →
      lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ mA =>
        lkCps lkDecReachSpec (rt, 1#64, ()) (fun _ mB =>
          lkCps lkDecReachSpec (rt, baMk, ()) (fun _ mC => Q (0#32, ()) mC) mB) mA) mX := by
    intro baMk stX exX mX hpX hleX hmX
    refine nb5_decReach_one (by fperm hmX :
        (lkDecodeModel.inv rt stX (bagAdd (bagSingle baMk) (bagAdd exX R0)) ⋆
         (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 1#32
            uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆ Fnb)) mX)
      fun _ stA exA mA hpA hleA hmA =>
      nb5_decReach_one hmA fun _ stB exB mB hpB hleB hmB => ?_
    have hbgB : bagAdd exB (bagAdd exA (bagAdd (bagSingle baMk) (bagAdd exX R0))) =
        bagAdd (bagSingle baMk) (bagAdd (bagAdd exB (bagAdd exA exX)) R0) := by
      funext q; simp only [bagAdd]; omega
    rw [hbgB] at hmB
    refine ⟨stB, bagAdd (bagAdd exB (bagAdd exA exX)) R0, _, hmB,
      fun _ stC exC mC hpC hleC hmC => ?_⟩
    have hpAC := (hpA.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans
      ((hpB.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))).trans
        (hpC.mono fun _ h => bagAdd_pos_right h))
    have hleAC : LkHeapLeOn (HeapReach st.1 (fun q => 0 < R0 q)) st.1 stC.1 :=
      lkHeapLeOn_reach_trans hleX (lkHeapLeOn_reach_trans
        (fun p o h hr => hleA p o (heapReach_mono_roots
          (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) h) hr)
        (lkHeapLeOn_reach_trans
          (fun p o h hr => hleB p o (heapReach_mono_roots
            (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) h) hr)
          (fun p o h hr => hleC p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) h) hr)))
    have hbgC : bagAdd exC (bagAdd (bagAdd exB (bagAdd exA exX)) R0) =
        bagAdd (bagAdd exC (bagAdd exB (bagAdd exA exX))) R0 := by
      funext q; simp only [bagAdd]; omega
    rw [hbgC] at hmC
    exact hOomRet stC _ mC (hpX.trans hpAC) hleAC (by fperm hmC)
  -- Step 1: `lk_inc baMkNm` then `lk_expr_mk_const(rt, baMkNm, 1#64)`
  refine lkDecodeInv_inc_live (lkDecodeDen_liveAt (v := .name baNm) hBaL) hm0
    fun st1 m1 hp1 _ hle1 hm1 => ?_
  have hLe01 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < R0 q)) st.1 st1.1 :=
    fun p o _ ho => hle1 p o trivial ho
  have hBa1 : lkDecodeModel.den st1 baMkNm (.name baNm) :=
    ⟨hbaNe, liveNameIn_mono hle1 hBaL⟩
  have hNil1 : lkDecodeModel.den st1 1#64 (.levelList []) := ⟨by decide, rfl⟩
  have hm1c : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle baMkNm) (bagAdd (bagSingle 1#64) R0)) ⋆
      Fcall) m1 := by
    obtain ⟨mA, mB, hu, hd, ⟨w1, hrl1, hnd1, hrc1, hwm1⟩, hFc⟩ := sep_iff.mp hm1
    refine sep_iff.mpr ⟨mA, mB, hu, hd, ⟨w1, fun q hq => ?_, hnd1, fun q obj hq => ?_, hwm1⟩, hFc⟩
    · by_cases hq1 : q = 1#64
      · subst hq1; exact Or.inr (Or.inl (by decide))
      · exact hrl1 q (by simp [bagAdd, bagSingle, hq1] at hq ⊢; exact hq)
    · have hq1 : q ≠ 1#64 := fun heq => by
        subst heq; have := (w1.objWf 1#64 obj (Or.inl hq)).2.1; cases this
      have hb : bagAdd (bagSingle baMkNm) (bagAdd (bagSingle 1#64) R0) q =
          bagAdd (bagSingle baMkNm) R0 q := by simp [bagAdd, bagSingle, hq1]
      rw [hb]; exact hrc1 q obj hq
  refine ⟨st1, R0, baNm, [], Fcall, hBa1, hNil1, hm1c, ?_, ?_⟩
  · -- OOM in `lk_expr_mk_const`
    intro st2 ex2 m2 hp2 hle2 hm2
    dsimp only; rw [ite_eq_left rfl]
    refine hPropOom (by dsimp only [Fcall] at hm2; framecalc using hm2) fun m3 hm3 =>
      hOomRet st2 ex2 m3 (hp1.trans hp2) (lkHeapLeOn_reach_trans hLe01 hle2)
        (by dsimp only [Fnb]; framecalc using hm3)
  · -- Success: `baMk` denotes `.const baNm []`
    intro baMk st2 m2 hbaMk0 hp2 hle2 hBaMkD hm2
    dsimp only; rw [ite_eq_right hbaMk0]
    have hp02 := hp1.trans hp2
    have hLe02 : LkHeapLeOn (HeapReach st.1 (fun q => 0 < R0 q)) st.1 st2.1 :=
      lkHeapLeOn_reach_trans hLe01 (fun p o _ ho => hle2 p o trivial ho)
    -- Step 2: read `b0Nat` from `trBuf + 8`, call `mkAppBn(rt, baMk, b0Nat)` -> `eB0`
    have hB0_2 : LiveNatIn st2.1 b0N n0 :=
      liveNatIn_mono_on hLe02 (heapReach_mono_roots hSubR hRB0) hB0
    have hRBaMk2 : HeapReach st2.1 (fun q => 0 < bagAdd (bagSingle baMk) R0 q) baMk :=
      TwoZoneReach.root (bagAdd_pos_left (bagSingle_pos baMk))
    refine ⟨b0N, _,
      (by dsimp only [Fcall, Fnb] at hm2; unfold lkSfNativeBinTrigMem at hm2; framecalc using hm2),
      lkSfNbMkAppBorrowedNatSpec_total_safe hBaMkD.2 hB0_2 hRBaMk2 hm2
        fun eB0 st3 ex3 m3 hp3 hle3 hEB0L hm3 => ?_⟩
    have hp03 := hp02.trans (hp3.mono fun _ h => bagAdd_pos_right h)
    have hLe03 := lkHeapLeOn_reach_trans hLe02
      (fun p o h hr => hle3 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) h) hr)
    by_cases heb0 : eB0 = 0#64
    · rw [ite_eq_left heb0]; subst heb0
      unfold bagOfOptPtr at hm3; rw [ite_eq_left rfl, bagAdd_empty_left] at hm3
      refine hPropOom (by dsimp only [Fcall] at hm3; framecalc using hm3) fun m4 hm4 => ?_
      have hbg : bagAdd ex3 (bagAdd (bagSingle baMk) R0) =
          bagAdd (bagSingle baMk) (bagAdd ex3 R0) := by funext q; simp only [bagAdd]; omega
      rw [hbg] at hm4
      refine ⟨st3, bagAdd ex3 R0, _, by framecalc using hm4, fun _ st4 ex4 m4' hp4 hle4 hm4' => ?_⟩
      have hbg4 : bagAdd ex4 (bagAdd ex3 R0) = bagAdd (bagAdd ex4 ex3) R0 := by
        funext q; simp only [bagAdd]; omega
      rw [hbg4] at hm4'
      exact hOomRet st4 _ m4' (hp03.trans (hp4.mono fun _ h => bagAdd_pos_right h))
        (lkHeapLeOn_reach_trans hLe03
          (fun p o h hr => hle4 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) h) hr))
        (by dsimp only [Fnb]; framecalc using hm4')
    rw [ite_eq_right heb0]
    have hbo0 : bagOfOptPtr eB0 = bagSingle eB0 := by unfold bagOfOptPtr; rw [ite_eq_right heb0]
    rw [hbo0] at hm3
    obtain ⟨eB0V, heB0L3⟩ := hEB0L heb0
    -- Step 3: read `b1Nat` from `trBuf + 16`, call `mkAppBn(rt, baMk, b1Nat)` -> `eB1`
    have hBaMk3 : LiveExprIn st3.1 baMk (.const baNm []) :=
      liveExprIn_mono_on hle3 (fun _ _ hr hs => TwoZoneReach.step hr hs) hRBaMk2 hBaMkD.2
    have hB1_3 : LiveNatIn st3.1 b1N n1 :=
      liveNatIn_mono_on hLe03 (heapReach_mono_roots hSubR hRB1) hB1
    have hRBaMk3 : HeapReach st3.1
        (fun q => 0 < bagAdd (bagSingle eB0) (bagAdd ex3 (bagAdd (bagSingle baMk) R0)) q) baMk :=
      TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos baMk))))
    refine ⟨b1N, _,
      (by dsimp only [Fcall, Fnb] at hm3; unfold lkSfNativeBinTrigMem at hm3; framecalc using hm3),
      lkSfNbMkAppBorrowedNatSpec_total_safe hBaMk3 hB1_3 hRBaMk3 hm3
        fun eB1 st4 ex4 m4 hp4 hle4 hEB1L hm4 => ?_⟩
    have hp04 := hp03.trans (hp4.mono fun _ h =>
      bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h)))
    have hLe04 := lkHeapLeOn_reach_trans hLe03
      (fun p o h hr => hle4 p o (heapReach_mono_roots
        (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) h) hr)
    by_cases heb1 : eB1 = 0#64
    · rw [ite_eq_left heb1]; subst heb1
      unfold bagOfOptPtr at hm4; rw [ite_eq_left rfl, bagAdd_empty_left] at hm4
      refine hPropOom (by dsimp only [Fcall] at hm4; framecalc using hm4) fun m5 hm5 => ?_
      have hbg : bagAdd ex4 (bagAdd (bagSingle eB0) (bagAdd ex3 (bagAdd (bagSingle baMk) R0))) =
          bagAdd (bagSingle eB0) (bagAdd (bagSingle baMk) (bagAdd (bagAdd ex4 ex3) R0)) := by
        funext q; simp only [bagAdd]; omega
      rw [hbg] at hm5
      refine ⟨st4, bagAdd (bagSingle baMk) (bagAdd (bagAdd ex4 ex3) R0), _,
        by framecalc using hm5, fun _ st5 ex5 m5' hp5 hle5 hm5' => ?_⟩
      have hbg5 : bagAdd ex5 (bagAdd (bagSingle baMk) (bagAdd (bagAdd ex4 ex3) R0)) =
          bagAdd (bagSingle baMk) (bagAdd (bagAdd ex5 (bagAdd ex4 ex3)) R0) := by
        funext q; simp only [bagAdd]; omega
      rw [hbg5] at hm5'
      refine ⟨st5, bagAdd (bagAdd ex5 (bagAdd ex4 ex3)) R0, _, hm5',
        fun _ st6 ex6 m6 hp6 hle6 hm6 => ?_⟩
      have hbg6 : bagAdd ex6 (bagAdd (bagAdd ex5 (bagAdd ex4 ex3)) R0) =
          bagAdd (bagAdd ex6 (bagAdd ex5 (bagAdd ex4 ex3))) R0 := by
        funext q; simp only [bagAdd]; omega
      rw [hbg6] at hm6
      exact hOomRet st6 _ m6
        (hp04.trans ((hp5.mono fun _ h => bagAdd_pos_right (bagAdd_pos_right h)).trans
          (hp6.mono fun _ h => bagAdd_pos_right h)))
        (lkHeapLeOn_reach_trans hLe04 (lkHeapLeOn_reach_trans
          (fun p o h hr => hle5 p o (heapReach_mono_roots
            (fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)) h) hr)
          (fun p o h hr => hle6 p o (heapReach_mono_roots (fun _ hq => bagAdd_pos_right hq) h) hr)))
        (by dsimp only [Fnb]; framecalc using hm6)
    rw [ite_eq_right heb1]
    have hbo1 : bagOfOptPtr eB1 = bagSingle eB1 := by unfold bagOfOptPtr; rw [ite_eq_right heb1]
    rw [hbo1] at hm4
    obtain ⟨eB1V, heB1L4⟩ := hEB1L heb1
    exact nb5_checkProof_tail core hDeqPost hEqSafe hrtNe hshLen hshNe heb0 heb1 hEnv hMvTc
      hShL hRSh hB0 hB1 hRB0 hRB1 hSym hRSym hW hRW hPrf hRPrf hp04 hLe04 hp4 heB0L3 heB1L4
      hPropOom (fun stX exX mX a b hmX => hOomRet stX exX mX a b (by dsimp only [Fnb]; fperm hmX))
      (fun stX exX mX a b hmX => hOomDec11Ba baMk stX exX mX a b (by dsimp only [Fnb]; fperm hmX))
      (by dsimp only [Fcall, Fnb] at hm4; fperm hm4) hQ

end

/-! ## 2. `lk_sf_v2_nb5_run_bin` Total Safety -/

private theorem nb5_allocCopy_mheap {rt sbNat lenSlot : BitVec 64}
    {mObj : Mem 64} {bs : ByteArray} {n : Nat} {rgs : List RegionEntry} {lv : AllocMap}
    {Rf : Mem 64 → Prop} {m0 : Mem 64} {K : Post [i64]}
    (hRo : RoNat mObj sbNat n) (hEnc : encodeBytesU8 bs.data.toList = n)
    (hbsSize : bs.size ≤ qbe3MaxBytes)
    (hm0 : (MultiHeapInv rt rgs lv ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf) m0)
    (hOom : ∀ rgs' vL' m1, SameRegionsGeom rgs rgs' →
      (MultiHeapInv rt rgs' lv ⋆ cell64 lenSlot vL' ⋆ Eq mObj ⋆ Rf) m1 → K (0#64, ()) m1)
    (hOk : ∀ p rgs' cap m1, SameRegionsGeom rgs rgs' →
      p ≠ 0#64 → bs.size ≤ cap → p.toNat + cap < 2 ^ 64 → lv p = none →
      (MultiHeapInv rt rgs' (lv.insert p cap) ⋆ bytes p bs.data.toList ⋆
       region (p + BitVec.ofNat 64 bs.size) (cap - bs.size) ⋆
       cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf) m1 → K (p, ()) m1) :
    lkCps lkSfNbAllocCopyBufRealSpec (rt, sbNat, lenSlot, ()) K m0 := by
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hbsTn : (BitVec.ofNat 64 bs.size).toNat = bs.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let capReq : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size)
    then BitVec.ofNat 64 bs.size else 1#64
  have hcapLe : bs.size ≤ capReq.toNat := by
    dsimp only [capReq]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size) = true
    · rw [ite_eq_left h0, hbsTn]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hbsTn] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨BitVec.ofNat 64 bs.size, MultiHeapInv rt rgs lv ⋆ Eq mObj ⋆ Rf,
    by framecalc using hm0, rgs, lv, cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf,
    by framecalc using hm0, fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨rgs1, cap, hG1, hraw0, _, hcapGe, _, _, _, hnw, hlvNone, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hOom rgs _ m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ (by framecalc using hm1)
  dsimp only; rw [ite_eq_right hraw0]
  have hsp1 := sf_region_split (a := raw) (n₁ := capReq.toNat) (n₂ := cap - capReq.toNat)
    (by omega) (by rw [Nat.add_sub_of_le hcapGe]; fperm hm1)
  obtain ⟨mA, mB, hu, hd, ⟨dst0, hdst0L, hdst0At⟩, hmB⟩ := sep_iff.mp (by fperm hsp1 :
    (region raw capReq.toNat ⋆ _) m1)
  have hm1d : (Eq (dst0.At raw) ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆
      region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
      MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf) m1 := by
    have h0 := sep_iff.mpr ⟨mA, mB, hu, hd, hdst0At.symm, hmB⟩; framecalc using h0
  have hFree : ∀ vL' (bs' : List UInt8) m2, bs'.length = capReq.toNat →
      (Eq (bs'.At raw) ⋆ cell64 lenSlot vL' ⋆ Eq mObj ⋆
       region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
       MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf) m2 →
      lkCps c0MheapFreeSpec (rt, raw, ()) (fun _ m3 => K (0#64, ()) m3) m2 := by
    intro vL' bs' m2 hlen' hm2
    have hrg : (region raw capReq.toNat ⋆
        (region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
         MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ cell64 lenSlot vL' ⋆ Eq mObj ⋆ Rf)) m2 :=
      sep_mono (P := Eq (bs'.At raw)) (fun _ h => ⟨bs', hlen', h.symm⟩) (by fperm hm2)
    have hmg := sf_region_merge (a := raw) (n₁ := capReq.toNat) (n₂ := cap - capReq.toNat)
      (by omega) (by fperm hrg)
    rw [Nat.add_sub_of_le hcapGe] at hmg
    refine ⟨rgs1, lv.insert raw cap, cell64 lenSlot vL' ⋆ Eq mObj ⋆ Rf, ?_⟩
    rw [ite_eq_right hraw0]
    refine ⟨cap, AllocMap.insert_self _ _ _, by framecalc using hmg, fun rgs2 m3 hG2 hm3 => ?_⟩
    have her : AllocMap.erase (lv.insert raw cap) raw = lv := by
      funext q; by_cases hq : q = raw
      · subst hq; simp [AllocMap.erase, hlvNone]
      · simp [AllocMap.erase, AllocMap.insert, hq]
    rw [her] at hm3
    have hG12 : SameRegionsGeom rgs rgs2 := by
      refine ⟨hG2.1.trans hG1.1, fun i hi hi2 => ?_⟩
      have hi1 : i < rgs1.length := by rw [hG1.1]; exact hi
      obtain ⟨a1, b1, c1⟩ := hG1.2 i hi hi1
      obtain ⟨a2, b2, c2⟩ := hG2.2 i hi1 hi2
      exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩
    exact hOom rgs2 vL' m3 hG12 (by framecalc using hm3)
  refine ⟨mObj, n, dst0, BitVec.ofNat 64 bs.size,
    region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
    MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf, hRo, hdst0L, by framecalc using hm1d, ?_, ?_⟩
  · intro cp tl m2 hct _ hEncCp hm2
    dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hcpEqBs : cp = bs.data.toList := by
      have h1 : LeanQbe.T.Native.encodeBytes cp = LeanQbe.T.Native.encodeBytes bs.data.toList := by
        simpa only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native] using
          (hEncCp.trans hEnc.symm)
      have h2 := congrArg LeanQbe.T.Native.decodeBytes h1
      simpa only [LeanQbe.T.Native.decodeBytes_encodeBytes] using h2
    subst hcpEqBs
    have hcpLen : bs.data.toList.length = bs.size := by simp
    have hct' : bs.size + tl.length = capReq.toNat := by simpa [capReq, hcpLen] using hct
    refine ⟨BitVec.ofNat 64 bs.size, _, by rw [← hcpLen]; framecalc using hm2, ?_⟩
    rw [ite_eq_right (by intro h; exact h rfl)]
    have hspAt := Mem.At_append_sep bs.data.toList tl raw (by omega)
    rw [hspAt, hcpLen] at hm2
    have htlR : (region (raw + BitVec.ofNat 64 bs.size) tl.length ⋆
        (region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
         MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ bytes raw bs.data.toList ⋆
         cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf)) m2 :=
      sep_mono (P := Eq (tl.At (raw + BitVec.ofNat 64 bs.size))) (fun _ h => ⟨tl, rfl, h.symm⟩)
        (by
          rw [← hcpLen] at hm2; unfold bytes
          change (Eq (tl.At (raw + BitVec.ofNat 64 bs.size)) ⋆ _) m2; fperm hm2)
    have hmg := sf_region_merge (a := raw + BitVec.ofNat 64 bs.size) (n₁ := tl.length)
      (n₂ := cap - capReq.toNat) (by omega)
      (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.size + tl.length = capReq.toNat by omega]
        fperm htlR)
    rw [show tl.length + (cap - capReq.toNat) = cap - bs.size by omega] at hmg
    exact hOk raw rgs1 cap m2 hG1 hraw0 (by omega) hnw hlvNone (by framecalc using hmg)
  · intro v' m2 hm2
    dsimp only; rw [ite_eq_left rfl]; exact hFree v' dst0 m2 hdst0L (by framecalc using hm2)

public section

/-- Total memory safety of `lk_sf_v2_nb5_run_bin` (buffer allocation, binary invocation,
and result decoding). -/
theorem lkSfV2Nb5RunBin_total_safe {ro : RoState} {Ψ : CodeSpecEnv}
    {rt wctx nctx trBuf tbl b0N b1N fnPtr : BitVec 64}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hn0 : lkDecodeModel.den st b0N (.nat n0)) (hn1 : lkDecodeModel.den st b1N (.nat n1))
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ st' ex' v0' v1' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ outE st' m' (rc : UInt64), outE ≠ 0#64 →
      LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' outE (.expr (.lit (.natVal rc.toNat))) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle outE) roots) ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → Q (outE, ()) m') :
    lkCps (lkSfV2Nb5RunBinSpec ro Ψ lkSfNbAllocCopyBufRealSpec
        (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
        lkNatFromU64Spec lkDecMkNatLitSpec) (rt, wctx, nctx, ()) Q m := by
  let Ff : Mem 64 → Prop := cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepackSp⟩ := lkDecodeInv_split_mObj (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆
      (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Ff)) m)
  have hRo0 : RoNat mObj b0N n0 := lkDecodeObjsRo_roNat hRo hn0.2
  have hRo1 : RoNat mObj b1N n1 := lkDecodeObjsRo_roNat hRo hn1.2
  let RtMeta : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty []
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff) m := by
    dsimp only [RtMeta]; framecalc using hmSp
  have hRepack : ∀ rgs' v0' v1' m',
      (MultiHeapInv rt rgs' w.live ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff) m' →
      (lkDecodeModel.inv rt st roots ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' := by
    intro rgs' v0' v1' m' hm'
    have h1 := hRepackSp rgs' (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Ff) m'
      (by dsimp only [RtMeta] at hm'; framecalc using hm')
    dsimp only [Ff] at h1; framecalc using h1
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hwToNat : (BitVec.ofNat 64 workCap).toNat = workCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEraseIns : ∀ (lv : AllocMap) (p : BitVec 64) (cap : Nat),
      lv p = none → AllocMap.erase (lv.insert p cap) p = lv := fun lv p cap hnone => by
    funext q; by_cases hq : q = p
    · subst hq; simp [AllocMap.erase, hnone]
    · simp [AllocMap.erase, AllocMap.insert, hq]
  have hwpKissat : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      b0 b1 (zeroByteArray workCap) := bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit
  dsimp only [lkSfV2Nb5RunBinSpec, lkCps]
  refine ⟨trBuf, tbl, 0#64, b0N, BitVec.ofNat 64 b0.size, BitVec.ofNat 64 b1.size,
    BitVec.ofNat 64 workCap, _, by framecalc using hm, ?_⟩
  refine nb5_allocCopy_mheap hRo0 hEnc0 (by omega) (by framecalc using hmUnp)
    (fun rgs1 v0' m1 _ hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hOom st bagEmpty v0' (BitVec.ofNat 64 b1.size) m1 (LkDecodePreservesOn.refl _ _ _)
        (by
          rw [bagAdd_empty_left]
          exact hRepack rgs1 v0' (BitVec.ofNat 64 b1.size) m1
            (by dsimp only [RtMeta, Ff]; framecalc using hm1)))
    fun p0 rgs1 cap0 m1 _ hp0 hle0 hnw0 hlv0 hm1 => ?_
  dsimp only; rw [ite_eq_right hp0]
  refine ⟨b1N, _, by framecalc using hm1, ?_⟩
  refine nb5_allocCopy_mheap hRo1 hEnc1 (by omega) (by framecalc using hm1)
    (fun rgs2 v1' m2 _ hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hreg0 : (region p0 b0.size ⋆
          (MultiHeapInv rt rgs2 (w.live.insert p0 cap0) ⋆
           region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
           cell64 (trBuf + 32#64) v1' ⋆ cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff)) m2 :=
        sep_mono (P := bytes p0 b0.data.toList) (fun _ h => ⟨b0.data.toList, by simp, h.symm⟩)
          (by fperm hm2)
      have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
        (by fperm hreg0)
      rw [Nat.add_sub_of_le hle0] at hmg0
      refine ⟨rgs2, w.live.insert p0 cap0,
        cell64 (trBuf + 32#64) v1' ⋆ cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff, ?_⟩
      rw [ite_eq_right hp0]
      refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgs3 m3 _ hm3 => ?_⟩
      rw [hEraseIns w.live p0 cap0 hlv0] at hm3
      exact hOom st bagEmpty (BitVec.ofNat 64 b0.size) v1' m3 (LkDecodePreservesOn.refl _ _ _)
        (by
          rw [bagAdd_empty_left]
          exact hRepack rgs3 (BitVec.ofNat 64 b0.size) v1' m3 (by framecalc using hm3)))
    fun p1 rgs2 cap1 m2 _ hp1 hle1 hnw1 hlv1 hm2 => ?_
  dsimp only; rw [ite_eq_right hp1]
  let Fbuf : Mem 64 → Prop :=
    cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
    cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
    cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
    cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
    cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff
  have hFreeB1B0 : ∀ rgsX mX,
      (MultiHeapInv rt rgsX ((w.live.insert p0 cap0).insert p1 cap1) ⋆
       region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf) mX →
      ∀ (K2 : Mem 64 → Prop),
        (∀ mY, (lkDecodeModel.inv rt st roots ⋆
          cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
          cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) mY → K2 mY) →
        lkCps c0MheapFreeSpec (rt, p1, ()) (fun _ mA =>
          lkCps c0MheapFreeSpec (rt, p0, ()) (fun _ mB => K2 mB) mA) mX := by
    intro rgsX mX hmX K2 hK2
    have hmg1 := sf_region_merge (a := p1) (n₁ := b1.size) (n₂ := cap1 - b1.size) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le hle1] at hmg1
    refine ⟨rgsX, (w.live.insert p0 cap0).insert p1 cap1,
      region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆ Fbuf, ?_⟩
    rw [ite_eq_right hp1]
    refine ⟨cap1, AllocMap.insert_self _ _ _, by framecalc using hmg1, fun rgsA mA _ hmA => ?_⟩
    rw [hEraseIns (w.live.insert p0 cap0) p1 cap1 hlv1] at hmA
    have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
      (by fperm hmA)
    rw [Nat.add_sub_of_le hle0] at hmg0
    refine ⟨rgsA, w.live.insert p0 cap0, Fbuf, ?_⟩; rw [ite_eq_right hp0]
    refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgsB mB _ hmB => ?_⟩
    rw [hEraseIns w.live p0 cap0 hlv0] at hmB
    exact hK2 mB (hRepack rgsB _ _ mB (by dsimp only [Fbuf] at hmB; framecalc using hmB))
  -- Allocate zeroed work buffer (`lkSfNbAllocZeroWorkSpec`)
  dsimp only [lkSfNbAllocZeroWorkSpec, lkCps]
  let capW : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap)
    then BitVec.ofNat 64 workCap else 1#64
  have hcapWLe : workCap ≤ capW.toNat := by
    dsimp only [capW]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap) = true
    · rw [ite_eq_left h0, hwToNat]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hwToNat] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨rgs2, (w.live.insert p0 cap0).insert p1 cap1,
    bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf,
    by dsimp only [Fbuf, RtMeta, Ff]; framecalc using hm2,
    fun pw m3 hresW => ?_⟩
  rcases hresW with ⟨rfl, _, hm3⟩ |
      ⟨rgs3, cap2, _, hpw0, _, hcap2Ge, _, _, _, hnw2, hlv2, hm3⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm3r : (MultiHeapInv rt rgs2 ((w.live.insert p0 cap0).insert p1 cap1) ⋆
        region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
        region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf) m3 := by
      have h0 := sep_mono (P := bytes p0 b0.data.toList) (P' := region p0 b0.size)
        (fun _ h => ⟨b0.data.toList, by simp, h.symm⟩) (by fperm hm3)
      have h1 := sep_mono (P := bytes p1 b1.data.toList) (P' := region p1 b1.size)
        (fun _ h => ⟨b1.data.toList, by simp, h.symm⟩) (by fperm h0)
      fperm h1
    exact hFreeB1B0 rgs2 m3 hm3r _ fun mY hmY =>
      hOom st bagEmpty _ _ mY (LkDecodePreservesOn.refl _ _ _)
        (by rw [bagAdd_empty_left]; exact hmY)
  dsimp only; rw [ite_eq_right hpw0]
  have hwcLe2 : workCap ≤ cap2 := Nat.le_trans hcapWLe hcap2Ge
  have hAfterZero : ∀ m3z,
      (MultiHeapInv rt rgs3 (((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2) ⋆
       bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆
       bytes pw (zeroByteArray workCap).data.toList ⋆
       region (pw + BitVec.ofNat 64 workCap) (cap2 - workCap) ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff) m3z →
      ∃ (fnPtr' : BitVec 64) (Rf : Mem 64 → Prop),
        (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr' ⋆ Rf) (roLoadMem ro.mem m3z) ∧
        Ψ fnPtr' [i64, i64, i64, i64, i64, i64] [i64]
          (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
           pw, BitVec.ofNat 64 workCap, ()) m3z
          (fun (rc, ()) m4 =>
            lkCps c0MheapFreeSpec (rt, pw, ()) (fun _ m5 =>
            lkCps c0MheapFreeSpec (rt, p1, ()) (fun _ m6 =>
            lkCps c0MheapFreeSpec (rt, p0, ()) (fun _ m7 =>
            lkCps lkNatFromU64Spec (rt, rc, ()) (fun (rcNat, ()) m8 =>
              if rcNat = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9 else
              lkCps lkDecMkNatLitSpec (rt, rcNat, ()) (fun (outE, ()) m9 =>
                if outE = 0#64 then sfPropOomToWctx wctx 15#32 m9 fun m10 => Q (0#64, ()) m10
                else Q (outE, ()) m9) m8) m7) m6) m5) m4)
          (fun _ _ _ _ => False) := by
    intro m3z hm3z
    obtain ⟨RfRo, hmRo⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) (by
      dsimp only [Ff] at hm3z; fperm hm3z : (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ _) m3z)
    refine ⟨fnPtr, RfRo, hmRo, hΨNb _ _ _ _ _ _ _
      ⟨bvSolveVerifiedBin, List.mem_cons_self, rfl, rfl, hAddr, ?_⟩⟩
    have hNoWrap3 : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
        (pw, (zeroByteArray workCap).data.toList)] := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [zeroByteArray] <;> omega
    refine ⟨b0, b1, workCap, hwpKissat, _, rfl, rfl, rfl, hp0, hp1, hpw0,
      by omega, hfit, hwLe, hNoWrap3,
      by dsimp only [bytes] at hm3z ⊢; framecalc using hm3z, fun m4 hm4 => ?_⟩
    -- Free `pw`, `p1`, `p0`
    have hmgW := sf_region_merge (a := pw) (n₁ := workCap) (n₂ := cap2 - workCap) (by omega)
      (by fperm hm4)
    rw [Nat.add_sub_of_le hwcLe2] at hmgW
    refine ⟨rgs3, ((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2,
      region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
      region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf, ?_⟩
    rw [ite_eq_right hpw0]
    refine ⟨cap2, AllocMap.insert_self _ _ _,
      by dsimp only [Fbuf, RtMeta, Ff]; framecalc using hmgW, fun rgs4 m5 _ hm5 => ?_⟩
    rw [hEraseIns ((w.live.insert p0 cap0).insert p1 cap1) pw cap2 hlv2] at hm5
    refine hFreeB1B0 rgs4 m5 (by framecalc using hm5) _ fun m7 hm7 => ?_
    -- `lk_nat_from_u64` + `lk_cpp0_mk_nat_lit_expr`
    let rcU64 : UInt64 := evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      b0 b1 workCap hwpKissat
    let Ffin : Mem 64 → Prop :=
      cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F
    refine lkDecodeInv_nat_from_u64 ⟨st, roots, Ffin, by dsimp only [Ffin]; fperm hm7,
      fun st1 ex1 m8 hpr1 hm8 => by
        dsimp only; rw [ite_eq_left rfl]
        exact hOom st1 ex1 _ _ m8 ⟨hpr1.1, fun q sz tk _ hl => hpr1.2 q sz tk hl⟩
          (by dsimp only [Ffin] at hm8; fperm hm8),
      fun rcNat st1 m8 hrc0 hpr1 hrcDen hm8 => ?_⟩
    dsimp only; rw [ite_eq_right hrc0]
    have hPr1 : LkDecodePreservesOn st st1 roots (fun _ => True) :=
      ⟨hpr1.1, fun q sz tk _ hl => hpr1.2 q sz tk hl⟩
    dsimp only [lkDecMkNatLitSpec, lkCpp0MkNatLitExprSpec, lkDecLitMkNatSpec, lkCtor1ObjSpec]
    refine ⟨st1, roots, .nat rcU64.toNat, .lit (.natVal rcU64.toNat), Ffin,
      ⟨rcU64.toNat, rfl, rfl⟩, hrcDen, hm8,
      fun st2 ex2 m9 hpr2 hm9 => by
        dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl]
        exact hOom st2 ex2 _ _ m9
          (hPr1.trans ⟨hpr2.1, fun q sz tk _ hl => hpr2.2 q sz tk hl⟩)
          (by dsimp only [Ffin] at hm9; fperm hm9),
      fun lit st2 m9 hlit0 hpr2 hLitDen hm9 => ?_⟩
    dsimp only; rw [ite_eq_right hlit0]
    have hPr2 : LkDecodePreservesOn st st2 roots (fun _ => True) :=
      hPr1.trans ⟨hpr2.1, fun q sz tk _ hl => hpr2.2 q sz tk hl⟩
    dsimp only [lkDecExprMkLitSpec, lkCtor1ObjSpec]
    refine ⟨st2, roots, .lit (.natVal rcU64.toNat), .expr (.lit (.natVal rcU64.toNat)), Ffin,
      ⟨.natVal rcU64.toNat, rfl, rfl⟩, hLitDen, hm9,
      fun st3 ex3 m10 hpr3 hm10 => by
        rw [ite_eq_left rfl]
        exact hOom st3 ex3 _ _ m10
          (hPr2.trans ⟨hpr3.1, fun q sz tk _ hl => hpr3.2 q sz tk hl⟩)
          (by dsimp only [Ffin] at hm10; fperm hm10),
      fun outE st3 m10 hout0 hpr3 hOutDen hm10 => by
        rw [ite_eq_right hout0]
        exact hOk outE st3 m10 rcU64 hout0
          (hPr2.trans ⟨hpr3.1, fun q sz tk _ hl => hpr3.2 q sz tk hl⟩) hOutDen
          (by dsimp only [Ffin] at hm10; fperm hm10)⟩
  have hspW : region pw cap2 =
      (region pw workCap ⋆ region (pw + BitVec.ofNat 64 workCap) (cap2 - workCap)) :=
    (region_merge_eq (by omega) (by omega)).symm
  rw [hspW] at hm3
  refine ⟨_, by omega, by rw [hwToNat]; framecalc using hm3, fun m3z hm3z => ?_⟩
  dsimp only; rw [ite_eq_right hpw0]
  have hzEq : List.replicate workCap (0 : UInt8) = (zeroByteArray workCap).data.toList := by
    simp [zeroByteArray]
  rw [hwToNat, hzEq] at hm3z
  exact hAfterZero m3z (by dsimp only [RtMeta, Ff]; framecalc using hm3z)


end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2Nb5CheckProof_total_safe
#assert_std3 lkSfV2Nb5RunBin_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Gates
