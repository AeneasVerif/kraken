/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtorsBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtors

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeCheckCtorsBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open UnivTcCicEnvWpBase (liveNameIn_to_lkNameMemAt lkNameMemAt_det_of_wf)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeCheckCtors leaked arch imports: {arch.toList}"

public section

private def v2CcOuterExitPost (st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
    indConst ngPfx ngIdx0 nindices resLvl recNm : BitVec 64)
    (isImp hasPrj hasLE tmpErr0 : BitVec 32) (params ta0 seen0 : List (BitVec 64))
    (lctxNodes : List (BitVec 64)) (H0 : LkHeapMap) (ext0 : AllocMap) (ctorList : List
      LkConstructor)
    (rest : Bag) (F : Mem 64 → Prop) :
    Tup Val [i32, i64, i64] → Mem 64 → Prop :=
  fun (rcF, seenNF, _csF, _) mF =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∃ (ngF : BitVec 64) (teF : BitVec 32) (taF seenF : List (BitVec 64))
      (HF : LkHeapMap) (extF : AllocMap) (edF : LkDecodeEnvData) (tdF : LkDecodeTcStateData),
      taF.length = 32 ∧ seenF.length = 64 ∧ ngF.toNat ≤ ngIdx0.toNat + 2000000 ∧
      LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HF ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extF q = some c) ∧
      (rcF = 0#32 → seenNF.toNat = ctorList.length ∧
        (∀ k (_hk : k < ctorList.length) (hkl : k < seenF.length),
          ∃ nm, LiveNameIn HF (seenF[k]'hkl) nm ∧ HeapReach HF (rcSupp Rkeep) (seenF[k]'hkl)) ∧
        (∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
          v2ForallArity c.type ≤ nparams.toNat + 64)) ∧
      v2IndTcPre st rt pool envRaw stRaw lh ln teF HF extF edF tdF lctxNodes
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taF
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seenF F)) mF

private def v2CcPostLoopExpr (st rt ctors : BitVec 64) (rcF : BitVec 32) (seenNF csF : BitVec 64)
    (Jout : Cont [i32, i64, i64]) : Expr Val Cont [i32] :=
  v2CcOuterGroupExpr st rt ctors
    |> v2KGrpB0 (ts := [i32, i64, i64]) Jout (rcF, seenNF, csF, ())

private def v2CcOuterLoopExpr (st rt ctors : BitVec 64) (Jout : Cont [i32, i64, i64]) :
    Expr Val Cont [i32] :=
  v2CcOuterGroupExpr st rt ctors
    |> v2KGrpE (ts := [i32, i64, i64]) Jout

private theorem v2_cc_post_loop_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors indConst ngPfx ngIdx0
      nindices resLvl recNm seenNF csF : BitVec 64}
    {isImp hasPrj hasLE tmpErr0 rcF : BitVec 32} {params ta0 seen0 lctxNodes : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ctorList : List LkConstructor}
    {indNm : LkName} {rest : Bag} {F : Mem 64 → Prop}
    {Jout : Cont [i32, i64, i64]} {mF : Mem 64}
    (hErase : Γ.Has "lk_env_erase" v2EnvEraseSpec)
    (hindNm0 : LiveNameIn H0 indName indNm)
    (hindNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest)))
      indName)
    (hExit : v2CcOuterExitPost st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
      indConst ngPfx ngIdx0 nindices resLvl recNm isImp hasPrj hasLE tmpErr0 params ta0 seen0
      lctxNodes H0 ext0 ctorList rest F (rcF, seenNF, csF, ()) mF)
    (hQ : ∀ (rc : BitVec 32) (ng' : BitVec 64) (te' : BitVec 32) (ta' seen' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (envData' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
      (m' : Mem 64),
      ta'.length = 32 → seen'.length = 64 → ng'.toNat ≤ ngIdx0.toNat + 2000000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        rest))))
        H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      (∀ q c, ext' q = some c → q = stRaw ∨ q = envRaw ∨ (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
        v2TcCacheBufs td' q = some c ∨
        (∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
            (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen' F)) mX →
          q ∈ mX)) →
      (rc = 0#32 →
        (∀ k (_hk : k < ctorList.length) (hkl : k < seen'.length),
          ∃ nm, LiveNameIn H' (seen'[k]'hkl) nm ∧
            HeapReach H' (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
              (seen'[k]'hkl)) ∧
        (∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
          v2ForallArity c.type ≤ nparams.toNat + 64)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' envData' td' lctxNodes
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen' F)) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2CcPostLoopExpr st rt ctors rcF seenNF csF Jout) mF := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  rcases hExit with ⟨ngF, teF, taF, seenF, HF, extF, edF, tdF,
    htaF, hseenF, hngF, hle0F, hExtKeepF, hOkF, hTcF⟩
  conv => arg 4; whnf
  have hmF_er := hTcF.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hmF_er
  have hindNmF := liveNameIn_mono_on hle0F v2Step hindNmR0 hindNm0
  have hindNmRF := v2RMono hle0F hindNmR0
  sym => fsteps; ftactic =>
    clear hmF_er
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_cc_env_erase_step hErase hTcF hindNmF
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hindNmRF)
      fun _ HE edE mE hleFE _ hTcE => ?_
    have hleFE_k : LkHeapLeOn (HeapReach HF (rcSupp Rkeep)) HF HE :=
      hleFE.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
    have hle0E : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HE :=
      lkHeapLeOn_reach_trans hle0F hleFE_k
    sym => fsteps; ftactic =>
      exact hQ rcF ngF teF taF seenF HE extF edE tdF mE htaF hseenF hngF hle0E hExtKeepF
        (v2_cc_extNew_of_tcPre hTcE)
        (fun hrc0 =>
          have ⟨_, hSeenOk, hArOk⟩ := hOkF hrc0
          ⟨fun k hk hkl => by
            obtain ⟨nm, hnmF, hnmRF⟩ := hSeenOk k hk hkl
            exact ⟨nm, liveNameIn_mono_on hleFE_k v2Step hnmRF hnmF,
              v2RMono hleFE_k hnmRF⟩, hArOk⟩)
        hTcE

private def v2CcOuterInv (st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
    indConst ngPfx ngIdx0 nindices resLvl recNm : BitVec 64)
    (isImp hasPrj hasLE tmpErr0 : BitVec 32) (params ta0 seen0 lctxNodes : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (ctorList : List LkConstructor)
    (rest : Bag) (F : Mem 64 → Prop) :
    (BitVec 32 × BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × LkHeapMap × AllocMap ×
      LkDecodeEnvData × LkDecodeTcStateData) → Mem 64 → Prop :=
  fun ⟨rc, seenN, cs, remC, ngI, teI, taI, seenI, HI, extI, edI, tdI⟩ mI =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    taI.length = 32 ∧ seenI.length = 64 ∧
    seenN.toNat + remC.length = ctorList.length ∧
    ngI.toNat ≤ ngIdx0.toNat + seenN.toNat * 16448 ∧
    LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty) remC cs ∧
    HeapReach HI (rcSupp Rkeep) cs ∧
    LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HI ∧
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c) ∧
    (∀ k (_hk : k < seenN.toNat) (hkl : k < seenI.length),
      ∃ nm, LiveNameIn HI (seenI[k]'hkl) nm ∧ HeapReach HI (rcSupp Rkeep) (seenI[k]'hkl)) ∧
    (rc = 0#32 → ∀ c ∈ ctorList, c ∉ remC →
      nparams.toNat ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ nparams.toNat + 64) ∧
    v2IndTcPre st rt pool envRaw stRaw lh ln teI HI extI edI tdI lctxNodes
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seenI F)) mI

private def v2CcCtorInnerExpr (st rt ctors seenN cs cnmP t0P : BitVec 64)
    (Jout Lout : Cont [i32, i64, i64]) (Jsj : Cont [i32, i64]) : Expr Val Cont [i32] :=
  v2CcOuterLoopExpr st rt ctors Jout
    |> v2KGrpB0 (ts := [i32, i64, i64]) Lout (0#32, seenN, cs, ())
    |> v2KCall (bs := [i32]) (0#32, ()) |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KCall (bs := [i64]) (0#64, ())
    |> v2KCall (bs := [i64]) (cnmP, ())
    |> v2KCall (bs := [i64]) (t0P, ())
    |> v2KGrpB0 (ts := [i32, i64]) Jsj (0#32, 0#64, ())
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2CcSkipToCall "lk_name_eq" 40
    |> v2KCall (bs := [i32]) (0#32, ())
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLet (ts := [i64]) (0#64, ())
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KStore
    |> v2KLet (ts := [i64]) (seenN + 1#64, ())

private def v2CcInnerGroupExpr (st rt ctors seenN cs cnmP t0P lh ln : BitVec 64)
    (Jout Lout : Cont [i32, i64, i64]) (Jsj : Cont [i32, i64]) : Expr Val Cont [i32] :=
  v2CcCtorInnerExpr st rt ctors seenN cs cnmP t0P Jout Lout Jsj
    |> v2CcSkipToCall "lk_dec" 80 |> v2KCall (bs := [i32]) (0#32, ())
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) lh
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ln
    |> v2KCall (bs := []) () |> v2KCall (bs := []) ()

private def v2CcPostInnerExpr (st rt ctors seenN cs cnmP t0P lh ln : BitVec 64)
    (rcF : BitVec 32) (curF iF : BitVec 64)
    (Jout Lout Jin : Cont [i32, i64, i64]) (Jsj : Cont [i32, i64]) : Expr Val Cont [i32] :=
  v2CcInnerGroupExpr st rt ctors seenN cs cnmP t0P lh ln Jout Lout Jsj
    |> v2KGrpB0 (ts := [i32, i64, i64]) Jin (rcF, curF, iF, ())

private def v2CcInnerLoopExpr (st rt ctors seenN cs cnmP t0P lh ln : BitVec 64)
    (Jout Lout Jin : Cont [i32, i64, i64]) (Jsj : Cont [i32, i64]) : Expr Val Cont [i32] :=
  v2CcInnerGroupExpr st rt ctors seenN cs cnmP t0P lh ln Jout Lout Jsj
    |> v2KGrpE (ts := [i32, i64, i64]) Jin

private def v2CcInnerFieldExpr (st rt ctors seenN cs cnmP t0P lh ln cur i domP : BitVec 64)
    (Jout Lout Jin Lin : Cont [i32, i64, i64]) (Jsj Jstep : Cont [i32, i64]) :
    Expr Val Cont [i32] :=
  v2CcInnerLoopExpr st rt ctors seenN cs cnmP t0P lh ln Jout Lout Jin Jsj
    |> v2KGrpB0 (ts := [i32, i64, i64]) Lin (0#32, cur, i, ())
    |> v2KCall (bs := [i32]) (7#32, ()) |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KCall (bs := [i64]) (domP, ())
    |> v2KGrpE (ts := [i32, i64]) Jstep
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) 0#64
    |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE

private def v2CcInnerExitPost (st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
    indConst ngPfx ngIdx0 nindices resLvl recNm ngI : BitVec 64)
    (isImp hasPrj hasLE tmpErr0 : BitVec 32) (params ta0 seen0 seen1 lctxNodes : List (BitVec 64))
    (H0 HI : LkHeapMap) (ext0 : AllocMap) (edI : LkDecodeEnvData) (c0 : LkConstructor)
    (rest : Bag) (F : Mem 64 → Prop) : Tup Val [i32, i64, i64] → Mem 64 → Prop :=
  fun (rcF, curF, iF, _) mF =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∃ (lhF lnF ngF : BitVec 64) (teF : BitVec 32) (taF lctxNF : List (BitVec 64))
      (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData),
      taF.length = 32 ∧ ngF.toNat ≤ ngI.toNat + 16448 ∧
      (rcF = 0#32 → curF ≠ 0#64 ∧ iF.toNat = v2ForallArity c0.type ∧
        iF.toNat ≤ nparams.toNat + 64 ∧ ∃ curFE, LiveExprIn HF curF curFE) ∧
      LiveLctxChainMemSafe HF lctxNodes lh ∧
      LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HF ∧
      LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI HF ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extF q = some c) ∧
      v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HF extF edI tdF lctxNF
        (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taF
          (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)) mF

private def v2CcInnerInv (st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
    indConst ngPfx ngIdx0 nindices resLvl recNm ngI : BitVec 64)
    (isImp hasPrj hasLE tmpErr0 : BitVec 32) (params ta0 seen0 seen1 lctxNodes : List (BitVec 64))
    (H0 HI : LkHeapMap) (ext0 : AllocMap) (edI : LkDecodeEnvData) (c0 : LkConstructor)
    (rest : Bag) (F : Mem 64 → Prop) :
    (BitVec 32 × BitVec 64 × BitVec 64 × LkExpr × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData) →
    Mem 64 → Prop :=
  fun ⟨_rc, cur, i, curE, lhL, lnL, ngL, teL, taL, lctxNL, HL, extL, tdL⟩ mL =>
    let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
    taL.length = 32 ∧ i.toNat ≤ nparams.toNat + 64 ∧
    i.toNat + v2ForallArity curE = v2ForallArity c0.type ∧
    ngL.toNat ≤ ngI.toNat + (i.toNat - nparams.toNat) * 257 ∧
    cur ≠ 0#64 ∧ LiveExprIn HL cur curE ∧
    LiveLctxChainMemSafe HL lctxNodes lh ∧
    (∀ x, x ∈ lctxNodes → x ∈ lctxNL) ∧
    LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 HL ∧
    LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI HL ∧
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extL q = some c) ∧
    v2IndTcPre st rt pool envRaw stRaw lhL lnL teL HL extL edI tdL lctxNL
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngL nindices params taL
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)) mL

private theorem v2_cc_post_inner_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors indConst ngPfx ngIdx0
      nindices resLvl recNm seenN cs c0P cnmP t0P tlP ngI curF iF : BitVec 64}
    {isImp hasPrj hasLE tmpErr0 rcF : BitVec 32}
    {params ta0 seen0 seen1 lctxNodes : List (BitVec 64)}
    {H0 HI : LkHeapMap} {ext0 : AllocMap} {edI : LkDecodeEnvData}
    {indNm : LkName} {indConstE : LkExpr}
    {ctorList restC : List LkConstructor} {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {Jout Lout Jin : Cont [i32, i64, i64]} {Jsj : Cont [i32, i64]} {mF : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hseenL1 : seen1.length = 64)
    (hseenSum : seenN.toNat + (c0 :: restC).length = ctorList.length)
    (hsn1 : (seenN + 1#64).toNat = seenN.toNat + 1)
    (hngI : ngI.toNat ≤ ngIdx0.toNat + seenN.toNat * 16448)
    (hindNm0 : LiveNameIn H0 indName indNm)
    (hindNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H0 lctxNodes fid ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hcCons0 : LkTwoZoneCtor HI LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hcsR0 : HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cs)
    (hedTl0 : TwoZoneEdge HI LkPersistMap.empty cs tlP)
    (htlL0 : LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty)
      restC tlP)
    (hSeenLive1 : ∀ k (_hk : k < (seenN + 1#64).toNat) (hkl : k < seen1.length),
      ∃ nm, LiveNameIn HI (seen1[k]'hkl) nm ∧
        HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (seen1[k]'hkl))
    (hArDone : ∀ c ∈ ctorList, c ∉ c0 :: restC →
      nparams.toNat ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ nparams.toNat + 64)
    (hExit : v2CcInnerExitPost st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
      indConst ngPfx ngIdx0 nindices resLvl recNm ngI isImp hasPrj hasLE tmpErr0 params ta0 seen0
      seen1 lctxNodes H0 HI ext0 edI c0 rest F (rcF, curF, iF, ()) mF)
    (ihO : ∀ (s : BitVec 32 × BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × BitVec 32 ×
        List (BitVec 64) × List (BitVec 64) × LkHeapMap × AllocMap ×
        LkDecodeEnvData × LkDecodeTcStateData) (m : Mem 64),
      s.2.2.2.1.length < (c0 :: restC).length → True →
      v2CcOuterInv st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
        indConst ngPfx ngIdx0 nindices resLvl recNm isImp hasPrj hasLE tmpErr0 params ta0 seen0
        lctxNodes H0 ext0 ctorList rest F s m →
      Lout (s.1, s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CcPostInnerExpr st rt ctors seenN cs cnmP t0P lh ln rcF curF iF Jout Lout Jin Jsj) mF := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  rcases hExit with ⟨lhF, lnF, ngF, teF, taF, lctxNF, HF, extF, tdF,
    htaF, hngF, hrcFOk, hSavedF, hle0F, hleIF_k, hExtKeepF, hTcF⟩
  conv => arg 4; whnf
  refine wp_join_group (ts := [i32])
    (fun (rc1, _) mA => mA = mF ∧ (rc1 = 0#32 → rcF = 0#32 ∧ nparams.toNat ≤ iF.toNat))
    (fun _Ja (rc1, _) mA ⟨hmA, hrc1Ok⟩ => by
      subst hmA
      refine wp_join_group (ts := [i32])
        (fun (rc2, _) mB => ∃ (taB : List (BitVec 64)) (HB : LkHeapMap),
          taB.length = 32 ∧ (rc2 = 0#32 → rc1 = 0#32) ∧ LiveLctxChainMemSafe HB lctxNodes lh ∧
          LkHeapLeOn (HeapReach HF (rcSupp (bagAdd tdF.bag (bagAdd edI.bag (bagAdd (v2BagOfOptPtr
            lhF)
            (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
              rest)))))))) HF HB ∧
          v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HB extF edI tdF lctxNF
            (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
              rest)))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taB
              (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)) mB)
        (fun _Jb (rc2, _) mB ⟨taB, HB, htaB, hrc2Ok, hSavedB, hleFB, hTcB⟩ => by
          refine wp_join_group (ts := [])
            (fun _ mC => ∃ (HC : LkHeapMap), LiveLctxChainMemSafe HC lctxNodes lh ∧
              LkHeapLeOn (HeapReach HF (rcSupp Rkeep)) HF HC ∧
              v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HC extF edI tdF lctxNF
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest))
                (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taB
                  (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F))
                    mC)
            (fun _Jc _ mC ⟨HC, hSavedC, hleFC_k, hTcC⟩ => by
              have hLhFNe := (v2_pos_lctx_live_info hTcC.2.2.2.2.2.2.2.1).1
              have hmC_l : (cell64 (st + 168#64) lhF ⋆ cell64 (st + 176#64) lnF ⋆
                  (LkTwoZoneExtInv rt HC LkPersistMap.empty extF ⋆ cell64 st rt ⋆
                   cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teF ⋆
                   cell64 (st + 184#64) pool ⋆
                   sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                   v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taB
                     (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)
                       ⋆
                   tdF.mem (HC, extF) stRaw rt pool envRaw ⋆ edI.mem (HC, extF) envRaw)) mC := by
                have hm := hTcC.2.2.2.2.2.2.2.2.2.2.2
                unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm;
                  simp only [BitVec.add_assoc] at hm; fperm hm
              sym => fsteps; ftactic =>
                rename_i _ _ mC1 hmC1
                have hInvC1 : v2HeapInv HC (bagAdd tdF.bag (bagAdd edI.bag (bagAdd (v2BagOfOptPtr
                  lh)
                    (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
                  have hEq : bagAdd tdF.bag (bagAdd edI.bag (bagAdd (v2BagOfOptPtr lhF)
                      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
                      bagAdd tdF.bag (bagAdd edI.bag (bagAdd (v2BagOfOptPtr lh)
                        (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
                    funext q; simp only [bagAdd]; omega
                  exact hEq ▸ hTcC.2.2.2.2.2.2.2.2.1
                have hSpC1 := v2_cc_split_upd (lh2 := lh) (ln2 := ln) (e2 := teF) (ng2 := ngF)
                  (ta2 := taB) (seen2 := seen1) rfl rfl hTcC.2.2.2.2.2.2.2.2.2.1
                have hFrC1 : LkExtFramed extF (v2IndTcSliceMem st rt pool envRaw stRaw lh ln teF HC
                  extF edI tdF
                    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taB
                      (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1
                        F))) :=
                  fun q c hq mx hmx => v2ExtFramed_of_split (H := HC) (rt := rt) (pool :=
                    pool) hSpC1 q c hq mx
                    (by unfold v2IndTcSliceMem at hmx; fperm hmx)
                have hTcC1 : v2IndTcPre st rt pool envRaw stRaw lh ln teF HC extF edI tdF lctxNodes
                    (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2BagOfOptPtr ngPfx) rest))
                    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taB
                      (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1
                        F)) mC1 :=
                  ⟨hTcC.1, hTcC.2.1, hTcC.2.2.1, hTcC.2.2.2.1, hTcC.2.2.2.2.1, hTcC.2.2.2.2.2.1,
                   hTcC.2.2.2.2.2.2.1, hSavedC, hInvC1, hSpC1, hFrC1, by
                     unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem;
                       simp only [BitVec.add_assoc]; fperm hmC1⟩
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec hLhFNe hTcC1 fun _ HD mD hleCD hTcD => ?_
                have hleCD_k : LkHeapLeOn (HeapReach HC (rcSupp Rkeep)) HC HD :=
                  hleCD.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                have hleFD_k := lkHeapLeOn_reach_trans hleFC_k hleCD_k
                have hle0D_k := lkHeapLeOn_reach_trans hle0F hleFD_k
                have hleID_k := lkHeapLeOn_reach_trans hleIF_k hleFD_k
                have hLhD : LkLiveHeapInv rt HD mD :=
                  lkTwoZoneExt_to_liveHeapInv (by have hm := hTcD.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                    (LkTwoZoneExtInv rt HD LkPersistMap.empty extF ⋆
                      _) mD) hTcD.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                have hcConsD := lkTwoZoneCtor_monoOn hleID_k.to_lkHeapMonoOn hcsR0 hcCons0
                have ⟨_, _, _, hGetTlD⟩ := v2_ctor_obj_cell64 (rt := rt) hcConsD (k := 1) (by
                  simp) (by simp)
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine hGetTlD (by decide) mD hLhD _ _ ?_
                  have ihO_b : Unit → _ := fun () => ihO; clear ihO
                  sym => fsteps; ftactic =>
                    exact ihO_b () (rc2, seenN + 1#64, tlP, restC, ngF, teF, taB, seen1, HD, extF,
                      edI, tdF)
                      mD (by simp) trivial
                      ⟨htaB, hseenL1, by rw [hsn1]; simp only [List.length_cons] at hseenSum; omega,
                        by rw [hsn1]; omega,
                        lkListRealizes_monoOn hleID_k.to_lkHeapMonoOn v2Step
                          (fun _ _ hp hc => by
                            rcases hc with ⟨np, tp, hcc, hn, ht⟩
                            exact ⟨np, tp, lkTwoZoneCtor_monoOn hleID_k.to_lkHeapMonoOn hp hcc,
                              liveNameIn_mono_on hleID_k v2Step
                                (TwoZoneReach.step hp (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) hn,
                              liveExprIn_mono_on hleID_k v2Step
                                (TwoZoneReach.step hp (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) ht⟩)
                          (TwoZoneReach.step hcsR0 hedTl0) htlL0,
                        v2RMono hleID_k (TwoZoneReach.step hcsR0 hedTl0),
                        hle0D_k, hExtKeepF,
                        fun k hk hkl => by
                          obtain ⟨nm, hnmI, hnmRI⟩ := hSeenLive1 k hk hkl
                          exact ⟨nm, liveNameIn_mono_on hleID_k v2Step hnmRI hnmI,
                            v2RMono hleID_k hnmRI⟩,
                        fun hrc20 c hc hnot => by
                          by_cases hceq : c = c0
                          · subst hceq
                            have h1 := hrc1Ok (hrc2Ok hrc20)
                            have h2 := hrcFOk h1.1
                            omega
                          · exact hArDone c hc (fun hmem => by
                              rcases List.mem_cons.mp hmem with rfl | hr
                              · exact hceq rfl
                              · exact hnot hr),
                        hTcD⟩)
            (fun Jc hJc => by
              by_cases hcur0 : curF = 0#64
              · subst hcur0; sym => fsteps; ftactic =>
                  exact ⟨HB, hSavedB,
                    hleFB.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp,
                    v2_pos_tcPre_rebag (fun q => by
                      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcB⟩
              · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hcur0 hTcB fun _ HC mC hleBC hTcC => ?_
                  have hleBC_k : LkHeapLeOn (HeapReach HB (rcSupp Rkeep)) HB HC :=
                    hleBC.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                  have hleFC_k := lkHeapLeOn_reach_trans
                    (hleFB.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp) hleBC_k
                  sym => fsteps; ftactic =>
                    exact ⟨HC, v2_ct_lctx_mono_bag hleBC_k (fun q => by
                      simp only [Rkeep, bagAdd]; omega) hSavedB,
                      hleFC_k, hTcC⟩))
        (fun Jb hJb => by
          by_cases hrc10 : rc1 = 0#32
          · subst hrc10
            obtain ⟨rfl, _⟩ := hrc1Ok rfl
            obtain ⟨hcurNe, _, _, curFE, hcurFE⟩ := hrcFOk rfl
            have hIndCF := liveExprIn_mono_on hle0F v2Step hIndCR0 hIndC0
            have hIndCRF := v2RMono hle0F hIndCR0
            have hParF : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
                ∃ pe, LiveExprIn HF (params[k]'hkl) pe ∧
                  HeapReach HF (rcSupp (bagAdd tdF.bag (bagAdd edI.bag (bagAdd (v2BagOfOptPtr lhF)
                    (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
                      ngPfx) rest))))))) (params[k]'hkl) := by
              intro k hk hkl
              obtain ⟨fid, hfk0, _, hfkR0⟩ := hPar0 k hk hkl
              exact ⟨.fvar fid, liveExprIn_mono_on hle0F v2Step hfkR0 hfk0,
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (v2RMono hle0F hfkR0)⟩
            have hindNmF := liveNameIn_mono_on hle0F v2Step hindNmR0 hindNm0
            have hindNmRF := v2RMono hle0F hindNmR0
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_valid_app_step hValApp hnpLe hniLe hpL htaF hTcF hcurFE
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
                  simp only [bagSingle, ↓reduceIte]; omega))
                hIndCF (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndCRF)
                hindNmF (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hindNmRF)
                hParF fun vid taB mB _ htaB hTcB => ?_
              by_cases hv2 : vid = 2#32
              · subst hv2; sym => fsteps; ftactic =>
                  exact ⟨taB, HF, htaB, (fun h => by cases h), hSavedF, LkHeapLeOn.refl _ HF, hTcB⟩
              · by_cases hv0 : vid = 0#32
                · subst hv0; sym => fsteps; ftactic =>
                    exact ⟨taB, HF, htaB, (fun h => by cases h), hSavedF, LkHeapLeOn.refl _ HF,
                      hTcB⟩
                · sym => fsteps; ftactic =>
                    exact ⟨taB, HF, htaB, fun _ => rfl, hSavedF, LkHeapLeOn.refl _ HF, hTcB⟩
          · sym => fsteps; ftactic =>
              exact ⟨taF, HF, htaF, fun h => absurd h hrc10, hSavedF, LkHeapLeOn.refl _ HF, hTcF⟩))
    (fun Ja hJa => by
      obtain ⟨_, hmF_np⟩ := v2_cc_frame_np hTcF
      by_cases hrc0 : rcF = 0#32
      · subst hrc0
        by_cases hilt : iF.toNat < nparams.toNat
        · have hult : iF.ult nparams = true := by simpa [BitVec.ult] using hilt
          sym => fsteps; ftactic => exact ⟨rfl, fun h => by cases h⟩
        · have hultF : iF.ult nparams = false := by simp [BitVec.ult]; omega
          sym => fsteps; ftactic => exact ⟨rfl, fun _ => ⟨rfl, by omega⟩⟩
      · sym => fsteps; ftactic => exact ⟨rfl, fun h => absurd h hrc0⟩)

private abbrev v2CcRkeep (lh ngPfx : BitVec 64) (rest : Bag) : Bag :=
  bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)

private abbrev v2CcExtKeepFn (st rt pool envRaw stRaw lh ln lparams nparams indName origTy
    ctors indConst ngPfx ngIdx0 nindices resLvl recNm : BitVec 64)
    (isImp hasPrj hasLE tmpErr0 : BitVec 32) (params ta0 seen0 : List (BitVec 64))
    (ext0 extL : AllocMap) (F : Mem 64 → Prop) : Prop :=
  ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
      (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
    q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extL q = some c

private theorem v2_cc_reach_ptr {H : LkHeapMap} {R : Bag} {p : BitVec 64}
    (hp : p ≠ 0#64) (hin : ∀ q, v2BagOfOptPtr p q ≤ R q) : HeapReach H (fun q => 0 < R q) p :=
  TwoZoneReach.root (by
    have h := hin p; simp only [v2BagOfOptPtr] at h; rw [ite_eq_right hp] at h
    simp only [bagSingle, ↓reduceIte] at h; omega)

private theorem v2_cc_reach_mono {H : LkHeapMap} {R1 R2 : Bag} {p : BitVec 64}
    (hsub : ∀ q, R1 q ≤ R2 q) (hp : HeapReach H (fun q => 0 < R1 q) p) :
    HeapReach H (fun q => 0 < R2 q) p :=
  heapReach_mono_roots (fun q hq => by have := hsub q; omega) hp

private theorem v2_cc_anti_bag {H H' : LkHeapMap} {R1 R2 : Bag}
    (hle : LkHeapLeOn (HeapReach H (fun q => 0 < R2 q)) H H') (hsub : ∀ q, R1 q ≤ R2 q) :
    LkHeapLeOn (HeapReach H (fun q => 0 < R1 q)) H H' :=
  hle.anti fun _ hp => v2_cc_reach_mono hsub hp

private theorem v2_cc_inner_field_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors indConst ngPfx ngIdx0
      nindices resLvl recNm seenN cs cnmP t0P ngI cur i domP lhL lnL ngL : BitVec 64}
    {isImp hasPrj hasLE tmpErr0 teL : BitVec 32}
    {params ta0 seen0 seen1 taL lctxNodes lctxNL : List (BitVec 64)}
    {H0 HI HL : LkHeapMap} {ext0 extL : AllocMap}
    {edI : LkDecodeEnvData} {tdL : LkDecodeTcStateData}
    {indNm pfxNm un : LkName} {indConstE domE bodyE : LkExpr} {bi : LkBinderInfo} {uRes : LkLevel}
    {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {Jout Lout Jin Lin : Cont [i32, i64, i64]} {Jsj Jstep : Cont [i32, i64]} {mL : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hSort : Γ.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hGeq : Γ.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hPos : Γ.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hs0 : seen0.length = 64)
    (htaL : taL.length = 32) (hseenL1 : seen1.length = 64)
    (hNgBud : ngIdx0.toNat + 2000000 ≤ 0xFFFFFFFF)
    (hseenLt : seenN.toNat < 64) (hngI : ngI.toNat ≤ ngIdx0.toNat + seenN.toNat * 16448)
    (hiGe : nparams.toNat ≤ i.toNat) (hiLe : i.toNat ≤ nparams.toNat + 64)
    (hArSum : i.toNat + v2ForallArity (.forallE un domE bodyE bi) = v2ForallArity c0.type)
    (hngL : ngL.toNat ≤ ngI.toNat + (i.toNat - nparams.toNat) * 257)
    (hindNm0 : LiveNameIn H0 indName indNm)
    (hindNmR0 : HeapReach H0 (rcSupp (v2CcRkeep lh ngPfx rest)) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (v2CcRkeep lh ngPfx rest)) indConst)
    (hResL0 : LiveLevelIn H0 resLvl uRes)
    (hResLR0 : HeapReach H0 (rcSupp (v2CcRkeep lh ngPfx rest)) resLvl)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H0 lctxNodes fid ∧
        HeapReach H0 (rcSupp (v2CcRkeep lh ngPfx rest)) (params[k]'hkl))
    (hcurNe : cur ≠ 0#64) (hcurL : LiveExprIn HL cur (.forallE un domE bodyE bi))
    (hdomL : LiveExprIn HL domP domE) (hedDom : TwoZoneEdge HL LkPersistMap.empty cur domP)
    (hSavedL : LiveLctxChainMemSafe HL lctxNodes lh)
    (hSubLctx : ∀ x, x ∈ lctxNodes → x ∈ lctxNL)
    (hle0L : LkHeapLeOn (HeapReach H0 (rcSupp (v2CcRkeep lh ngPfx rest))) H0 HL)
    (hleIL : LkHeapLeOn (HeapReach HI (rcSupp (v2CcRkeep lh ngPfx rest))) HI HL)
    (hExtKeepL : v2CcExtKeepFn st rt pool envRaw stRaw lh ln lparams nparams indName origTy
      ctors indConst ngPfx ngIdx0 nindices resLvl recNm isImp hasPrj hasLE tmpErr0 params ta0
      seen0 ext0 extL F)
    (hTcL : v2IndTcPre st rt pool envRaw stRaw lhL lnL teL HL extL edI tdL lctxNL
      (bagAdd (v2BagOfOptPtr cur) (v2CcRkeep lh ngPfx rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngL nindices params taL
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)) mL)
    (hJin : ∀ v m, v2CcInnerExitPost st rt pool envRaw stRaw lh ln lparams nparams indName origTy
      ctors indConst ngPfx ngIdx0 nindices resLvl recNm ngI isImp hasPrj hasLE tmpErr0 params ta0
      seen0 seen1 lctxNodes H0 HI ext0 edI c0 rest F v m → Jin v m)
    (hJstep : ∀ v m, (∃ curNE lhN lnN ngN teN taN lctxNN HN extN tdN,
      v2ForallArity curNE < v2ForallArity (.forallE un domE bodyE bi) ∧
      v2CcInnerInv st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors indConst
        ngPfx ngIdx0 nindices resLvl recNm ngI isImp hasPrj hasLE tmpErr0 params ta0 seen0 seen1
        lctxNodes H0 HI ext0 edI c0 rest F
        (v.1, v.2.1, i + 1#64, curNE, lhN, lnN, ngN, teN, taN, lctxNN, HN, extN, tdN) m) →
      Jstep v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CcInnerFieldExpr st rt ctors seenN cs cnmP t0P lh ln cur i domP Jout Lout Jin Lin Jsj
        Jstep) mL := by
  let Rfull := bagAdd edI.bag (bagAdd (v2BagOfOptPtr lhL) (bagAdd (v2BagOfOptPtr cur)
    (v2CcRkeep lh ngPfx rest)))
  let ExL : Mem 64 → Prop :=
    v2IndPosExtraMem st pool nparams indName indConst ngPfx ngL nindices params taL
      (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)
  conv => arg 4; whnf
  have hSubGe : (i - nparams).toNat = i.toNat - nparams.toNat := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  obtain ⟨_, hmL_np⟩ := v2_cc_frame_np hTcL
  by_cases hfLt : i.toNat - nparams.toNat < 64
  rotate_left
  · have hgeT : (64#64 : BitVec 64).ule (i - nparams) = true := by simp [BitVec.ule]; omega
    sym => fsteps; ftactic =>
      exact hJin _ _ ⟨lhL, lnL, ngL, teL, taL, lctxNL, HL, extL, tdL, htaL, by omega,
        (fun h => by cases h), hSavedL, hle0L, hleIL, hExtKeepL, hTcL⟩
  have hgeF : (64#64 : BitVec 64).ule (i - nparams) = false := by simp [BitVec.ule]; omega
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps; ftactic =>
    clear hmL_np
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_st_tc_infer_step hInfer hTcL hdomL
      (TwoZoneReach.step (v2_cc_reach_ptr hcurNe (fun q => by simp only [bagAdd]; omega)) hedDom)
      fun dty te1 H1 ext1 td1 m1 hPresL1 hdty0 hdtyOk hTc1 => ?_
    have hleL1_k : LkHeapLeOn (HeapReach HL (rcSupp (v2CcRkeep lh ngPfx rest))) HL H1 :=
      v2_cc_anti_bag hPresL1.2 (fun q => by simp only [bagAdd]; omega)
    have hle01 := lkHeapLeOn_reach_trans hle0L hleL1_k
    have hleI1 := lkHeapLeOn_reach_trans hleIL hleL1_k
    have hKeep1 := v2_cc_pres_extKeep (ta2 := taL) (seen2 := seen1) (by omega) (by omega)
      hExtKeepL hPresL1
    have hSaved1 := v2_ct_lctx_mono_bag hleL1_k
      (fun q => by simp only [v2CcRkeep, bagAdd]; omega) hSavedL
    by_cases hdtyZ : dty = 0#64
    · subst hdtyZ
      obtain ⟨_, hm1_te⟩ := v2_cc_frame_te hTc1
      sym => fsteps; ftactic =>
        exact ⟨lhL, lnL, ngL, te1, taL, lctxNL, H1, ext1, td1, htaL, by omega,
          fun h => absurd h (hdty0 rfl), hSaved1, hle01, hleI1, hKeep1,
          v2_pos_tcPre_rebag (fun q => by
            simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc1⟩
    obtain ⟨_, dtyE, hdtyE⟩ := hdtyOk hdtyZ
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_st_tc_ensure_sort_step hSort hTc1 hdtyE
        (v2_cc_reach_ptr hdtyZ (fun q => by simp only [bagAdd]; omega))
        fun ds te2 H2 ext2 td2 m2 hPres12 hds0 hdsOk hTc2 => ?_
      have hTc2_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr dty) (bagAdd (v2BagOfOptPtr ds)
        (bagAdd (v2BagOfOptPtr cur) (v2CcRkeep lh ngPfx rest))))
        (fun q => by simp only [bagAdd]; omega) hTc2
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_dec_extra_step hDec hdtyZ hTc2_s fun _ H3 m3 hle23 hTc3 => ?_
        have hle13_full : LkHeapLeOn (HeapReach H1 (rcSupp Rfull)) H1 H3 :=
          lkHeapLeOn_reach_trans
            (v2_cc_anti_bag hPres12.2 (fun q => by simp only [Rfull, bagAdd]; omega))
            (v2_cc_anti_bag hle23 (fun q => by simp only [Rfull, bagAdd]; omega))
        have hleL3_full : LkHeapLeOn (HeapReach HL (rcSupp Rfull)) HL H3 :=
          lkHeapLeOn_reach_trans hPresL1.2 hle13_full
        have hleL3_k : LkHeapLeOn (HeapReach HL (rcSupp (v2CcRkeep lh ngPfx rest))) HL H3 :=
          v2_cc_anti_bag hleL3_full (fun q => by simp only [Rfull, bagAdd]; omega)
        have hle03 := lkHeapLeOn_reach_trans hle0L hleL3_k
        have hleI3 := lkHeapLeOn_reach_trans hleIL hleL3_k
        have hKeep3 := v2_cc_pres_extKeep (ta2 := taL) (seen2 := seen1) (by omega) (by omega)
          hKeep1 hPres12
        have hSaved3 := v2_ct_lctx_mono_bag hleL3_k
          (fun q => by simp only [v2CcRkeep, bagAdd]; omega) hSavedL
        by_cases hdsZ : ds = 0#64
        · subst hdsZ
          obtain ⟨_, hm3_te⟩ := v2_cc_frame_te hTc3
          sym => fsteps; ftactic =>
            exact ⟨lhL, lnL, ngL, te2, taL, lctxNL, H3, ext2, td2, htaL, by omega,
              fun h => absurd h (hds0 rfl), hSaved3, hle03, hleI3, hKeep3,
              v2_pos_tcPre_rebag (fun q => by
                simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc3⟩
        obtain ⟨_, uDs, hdsSort2⟩ := hdsOk hdsZ
        have hdsSort3 : LiveExprIn H3 ds (.sort uDs) :=
          liveExprIn_mono_on hle23 v2Step
            (v2_cc_reach_ptr hdsZ (fun q => by simp only [bagAdd]; omega)) hdsSort2
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (ts := [i32])
            (fun (rcI, _) m4 => rcI = 0#32 ∧ ∃ H4,
              LkHeapLeOn (HeapReach H3 (rcSupp Rfull)) H3 H4 ∧
              v2IndTcPre st rt pool envRaw stRaw lhL lnL te2 H4 ext2 edI td2 lctxNL
                (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur)
                  (v2CcRkeep lh ngPfx rest))) ExL m4) ?_ ?_
          rotate_left
          · intro Jimp hJimp
            obtain ⟨_, hm3_imp⟩ := (v2_cc_frame_extra hTc3).1
            by_cases himp : isImp = 0#32
            rotate_left
            · sym => fsteps; ftactic => exact ⟨rfl, H3, LkHeapLeOn.refl _ H3, hTc3⟩
            subst himp
            obtain ⟨uP, huL, _, hedU, hGetU⟩ := v2_sort_level_get (rt := rt) hdsSort3
            have hLh3 : LkLiveHeapInv rt H3 m3 :=
              lkTwoZoneExt_to_liveHeapInv (by have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext2 ⋆ _) m3)
                hTc3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            have hResL3 := liveLevelIn_mono_on hle03 v2Step hResLR0 hResL0
            have hResLR3 := v2RMono hle03 hResLR0
            obtain ⟨_, hm3_g⟩ := (v2_cc_frame_extra hTc3).2.1
            sym => fsteps; ftactic =>
              clear hm3_g
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine hGetU m3 hLh3 _ _ ?_
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_cc_level_is_geq_step hGeq hTc3 hResL3
                  (v2_cc_reach_mono (fun q => by simp only [bagAdd]; omega) hResLR3)
                  huL (TwoZoneReach.step (v2_cc_reach_ptr hdsZ
                    (fun q => by simp only [bagAdd]; omega)) hedU)
                  fun geq H4 m4 hle34 _ hTc4 => ?_
                have hle34_s : LkHeapLeOn (HeapReach H3 (rcSupp Rfull)) H3 H4 :=
                  v2_cc_anti_bag hle34 (fun q => by simp only [Rfull, bagAdd]; omega)
                have hDsErr : ∀ {H5 : LkHeapMap} {m5 : Mem 64} {rcE : BitVec 32}, rcE ≠ 0#32 →
                    LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd td2.bag Rfull))) H4 H5 →
                    v2IndTcPre st rt pool envRaw stRaw lhL lnL te2 H5 ext2 edI td2 lctxNL
                      (bagAdd (v2BagOfOptPtr cur) (v2CcRkeep lh ngPfx rest)) ExL m5 →
                    v2CcInnerExitPost st rt pool envRaw stRaw lh ln lparams nparams indName origTy
                      ctors indConst ngPfx ngIdx0 nindices resLvl recNm ngI 0#32 hasPrj hasLE
                      tmpErr0 params ta0 seen0 seen1 lctxNodes H0 HI ext0 edI c0 rest F
                      (rcE, cur, i, ()) m5 := by
                  intro H5 m5 rcE hrcNe hle45 hTc5
                  have hle35_k : LkHeapLeOn (HeapReach H3 (rcSupp (v2CcRkeep lh ngPfx rest)))
                      H3 H5 :=
                    lkHeapLeOn_reach_trans
                      (v2_cc_anti_bag hle34_s (fun q => by simp only [Rfull, bagAdd]; omega))
                      (v2_cc_anti_bag hle45 (fun q => by simp only [Rfull, bagAdd]; omega))
                  exact ⟨lhL, lnL, ngL, te2, taL, lctxNL, H5, ext2, td2, htaL, by omega,
                    fun h => absurd h hrcNe, v2_ct_lctx_mono_bag hle35_k
                      (fun q => by simp only [v2CcRkeep, bagAdd]; omega) hSaved3,
                    lkHeapLeOn_reach_trans hle03 hle35_k, lkHeapLeOn_reach_trans hleI3 hle35_k,
                    hKeep3, hTc5⟩
                by_cases hgeq2 : geq = 2#32
                · subst hgeq2; sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hdsZ hTc4 fun _ H5 m5 hle45 hTc5 => ?_
                    sym => fsteps; ftactic => exact hDsErr (by decide) hle45 hTc5
                by_cases hgeq0 : geq = 0#32
                rotate_left
                · sym => fsteps; ftactic => exact ⟨rfl, H4, hle34_s, hTc4⟩
                subst hgeq0
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_group (ts := [i32])
                    (fun (rcG, _) mG => rcG = 0#32 ∧ ∃ H4',
                      LkHeapLeOn (HeapReach H3 (rcSupp Rfull)) H3 H4' ∧
                      v2IndTcPre st rt pool envRaw stRaw lhL lnL te2 H4' ext2 edI td2 lctxNL
                        (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur)
                          (v2CcRkeep lh ngPfx rest))) ExL mG)
                    (fun _Jg (rcG, _) mG hG => by sym => fsteps; ftactic => exact hG) ?_
                  intro Jg hJg
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_join_group (ts := [i32, i32])
                      (fun (rcP0, _, _) mP => rcP0 = 0#32 ∧
                        v2IndTcPre st rt pool envRaw stRaw lhL lnL te2 H4 ext2 edI td2 lctxNL
                          (bagAdd (v2BagOfOptPtr ds) (bagAdd (v2BagOfOptPtr cur)
                            (v2CcRkeep lh ngPfx rest))) ExL mP)
                      ?_ ?_
                    rotate_left
                    · intro Jp hJp
                      obtain ⟨_, hm4_fl⟩ := (v2_cc_frame_extra hTc4).2.2.1
                      by_cases hle0 : hasLE = 0#32 ∧ hasPrj = 0#32
                      · rcases hle0 with ⟨rfl, rfl⟩
                        have hResR3' : HeapReach H3 (rcSupp (bagAdd td2.bag (bagAdd edI.bag
                            (bagAdd (v2BagOfOptPtr lhL) (bagAdd (v2BagOfOptPtr ds)
                              (bagAdd (v2BagOfOptPtr cur) (v2CcRkeep lh ngPfx rest))))))) resLvl :=
                          v2_cc_reach_mono (fun q => by simp only [bagAdd]; omega) hResLR3
                        have hResL4 := liveLevelIn_mono_on hle34 v2Step hResR3' hResL3
                        have hResLR4 := v2RMono hle34 hResR3'
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_cc_level_unary_step hNormZ hTc4 hResL4 hResLR4
                            fun z0 m4z _ hTc4z => ?_
                          by_cases hz2 : z0 = 2#32
                          · subst hz2; sym => fsteps; ftactic =>
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]
                              refine v2_pos_dec_extra_step hDec hdsZ hTc4z
                                fun _ H5 m5 hle45 hTc5 => ?_
                              sym => fsteps; ftactic => exact hDsErr (by decide) hle45 hTc5
                          · sym => fsteps; ftactic => exact ⟨rfl, hTc4z⟩
                      · by_cases h1 : hasLE = 0#32
                        · subst h1
                          have h2 : hasPrj ≠ 0#32 := fun h => hle0 ⟨rfl, h⟩
                          sym => fsteps; ftactic => exact ⟨rfl, hTc4⟩
                        · sym => fsteps; ftactic => exact ⟨rfl, hTc4⟩
                    rintro _Jp ⟨rcP0, pok, ⟨⟩⟩ mP ⟨hrcP0, hTcP⟩
                    subst hrcP0
                    by_cases hpok0 : pok = 0#32
                    · subst hpok0; sym => fsteps; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec hdsZ hTcP fun _ H5 m5 hle45 hTc5 => ?_
                        sym => fsteps; ftactic => exact hDsErr (by decide) hle45 hTc5
                    · sym => fsteps; ftactic => exact ⟨rfl, H4, hle34_s, hTcP⟩
          rintro _Jimp ⟨rcI, ⟨⟩⟩ m4 ⟨hrcI, H4, hle34, hTc4⟩
          subst hrcI
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hdsZ hTc4 fun _ H5 m5 hle45 hTc5 => ?_
          have hleL5_full : LkHeapLeOn (HeapReach HL (rcSupp Rfull)) HL H5 :=
            lkHeapLeOn_reach_trans hleL3_full (lkHeapLeOn_reach_trans hle34
              (v2_cc_anti_bag hle45 (fun q => by simp only [Rfull, bagAdd]; omega)))
          have hleL5_k : LkHeapLeOn (HeapReach HL (rcSupp (v2CcRkeep lh ngPfx rest))) HL H5 :=
            v2_cc_anti_bag hleL5_full (fun q => by simp only [Rfull, bagAdd]; omega)
          have hle05 := lkHeapLeOn_reach_trans hle0L hleL5_k
          have hleI5 := lkHeapLeOn_reach_trans hleIL hleL5_k
          have hdomR_L : HeapReach HL (rcSupp Rfull) domP := TwoZoneReach.step
            (v2_cc_reach_ptr hcurNe (fun q => by simp only [Rfull, bagAdd]; omega)) hedDom
          have hdom5 := liveExprIn_mono_on hleL5_full v2Step hdomR_L hdomL
          have hdomR5 : HeapReach H5 (rcSupp (bagAdd edI.bag (bagAdd (v2BagOfOptPtr lhL)
              (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfOptPtr lh) rest)))))) domP :=
            v2_cc_reach_mono (fun q => by simp only [Rfull, bagAdd]; omega)
              (v2RMono hleL5_full hdomR_L)
          have hIndC5 := liveExprIn_mono_on hle05 v2Step hIndCR0 hIndC0
          have hIndCR5 := v2RMono hle05 hIndCR0
          have hindNm5 := liveNameIn_mono_on hle05 v2Step hindNmR0 hindNm0
          have hindNmR5 := v2RMono hle05 hindNmR0
          have hpfx5 := liveNameIn_mono_on hle05 v2Step (v2_cc_reach_ptr
            (v2_pos_liveName_ne_zero hPfx0)
            (fun q => by simp only [bagAdd]; omega)) hPfx0
          have hPar5 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
              ∃ pe, LiveExprIn H5 (params[k]'hkl) pe ∧
                HeapReach H5 (rcSupp (bagAdd edI.bag (bagAdd (v2BagOfOptPtr lhL)
                  (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                    (bagAdd (v2BagOfOptPtr lh) rest)))))) (params[k]'hkl) := by
            intro k hk hkl
            obtain ⟨fid, hfk0, _, hfkR0⟩ := hPar0 k hk hkl
            exact ⟨.fvar fid, liveExprIn_mono_on hle05 v2Step hfkR0 hfk0,
              v2_cc_reach_mono (fun q => by simp only [bagAdd]; omega)
                (v2RMono hle05 hfkR0)⟩
          have hTc5_p := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh) rest)))
            (fun q => by simp only [v2CcRkeep, bagAdd]; omega) hTc5
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_cc_check_pos_step hPos hNgNe hnpLe hniLe hpL htaL (by omega)
              hTc5_p hdom5 hdomR5 hIndC5
              (v2_cc_reach_mono (fun q => by simp only [bagAdd]; omega) hIndCR5)
              hindNm5
              (v2_cc_reach_mono (fun q => by simp only [bagAdd]; omega) hindNmR5)
              hpfx5 hPar5 fun rcP te6 ng6 ta6 H6 ext6 td6 m6 hta6 hng6 hPres56 hTc6 => ?_
            have hleL6_full : LkHeapLeOn (HeapReach HL (rcSupp Rfull)) HL H6 :=
              lkHeapLeOn_reach_trans hleL5_full
                (v2_cc_anti_bag hPres56.2 (fun q => by
                  simp only [Rfull, bagAdd]; omega))
            have hleL6_k : LkHeapLeOn (HeapReach HL (rcSupp (v2CcRkeep lh ngPfx rest))) HL H6 :=
              v2_cc_anti_bag hleL6_full (fun q => by simp only [Rfull, bagAdd]; omega)
            have hle06 := lkHeapLeOn_reach_trans hle0L hleL6_k
            have hleI6 := lkHeapLeOn_reach_trans hleIL hleL6_k
            have hKeep6 := v2_cc_pres_extKeep (ta2 := ta6) (seen2 := seen1) (by omega) (by omega)
              hKeep3 hPres56
            have hSaved6 := v2_ct_lctx_mono_bag hleL6_k
              (fun q => by simp only [v2CcRkeep, bagAdd]; omega) hSavedL
            by_cases hrcP0 : rcP ≠ 0#32
            · sym => fsteps; ftactic =>
                exact ⟨lhL, lnL, ng6, te6, ta6, lctxNL, H6, ext6, td6, hta6, by omega,
                  fun h => absurd h hrcP0, hSaved6, hle06, hleI6, hKeep6,
                  v2_pos_tcPre_rebag (fun q => by simp only [bagAdd]; omega) hTc6⟩
            have hrcPz : rcP = 0#32 := Classical.not_not.mp hrcP0; subst hrcPz
            have hcur6 := liveExprIn_mono_on hleL6_full v2Step
              (v2_cc_reach_ptr hcurNe (fun q => by simp only [Rfull, bagAdd]; omega)) hcurL
            have hpfx6 := liveNameIn_mono_on hle06 v2Step (v2_cc_reach_ptr
              (v2_pos_liveName_ne_zero hPfx0)
              (fun q => by simp only [bagAdd]; omega)) hPfx0
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_st_mk_local_step hMkLoc hNgNe (by omega) hpfx6 hcur6
                (v2_cc_reach_ptr hcurNe (fun q => by simp only [bagAdd]; omega))
                hTc6 fun loc H7 lh7 ln7 ng7 lctxN7 m7 hle67 hng7 _ hlocOk hTc7 => ?_
              have hng7Le : ng7.toNat ≤ ngI.toNat + (i.toNat + 1 - nparams.toNat) * 257 := by
                rcases hng7 with rfl | rfl
                · omega
                · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega
              have hle67_k : LkHeapLeOn (HeapReach H6 (rcSupp (v2CcRkeep lh ngPfx rest))) H6 H7 :=
                v2_cc_anti_bag hle67 (fun q => by simp only [v2CcRkeep, bagAdd]; omega)
              have hle07 := lkHeapLeOn_reach_trans hle06 hle67_k
              have hleI7 := lkHeapLeOn_reach_trans hleI6 hle67_k
              have hSaved7 := v2_ct_lctx_mono_bag hle67_k
                (fun q => by simp only [v2CcRkeep, bagAdd]; omega) hSaved6
              by_cases hlocZ : loc = 0#64
              · subst hlocZ; sym => fsteps; ftactic =>
                  exact ⟨lh7, ln7, ng7, te6, ta6, lctxN7, H7, ext6, td6, hta6, by omega,
                    (fun h => by cases h), hSaved7, hle07, hleI7, hKeep6,
                    v2_pos_tcPre_rebag (fun q => by
                      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc7⟩
              obtain ⟨fidL, hlocE, hEqN7, _⟩ := hlocOk hlocZ
              have hcur7 := liveExprIn_mono_on hle67 v2Step
                (v2_cc_reach_ptr hcurNe (fun q => by simp only [bagAdd]; omega)) hcur6
              obtain ⟨bP7, hbL7, hedB7, hGetB7⟩ := v2_pos_forall_body_get (rt := rt) hcur7
              have hLh7 : LkLiveHeapInv rt H7 m7 :=
                lkTwoZoneExt_to_liveHeapInv (by have hm := hTc7.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                  (LkTwoZoneExtInv rt H7 LkPersistMap.empty ext6 ⋆ _) m7)
                  hTc7.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine hGetB7 m7 hLh7 _ _ ?_
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_inst1_step hInst hbL7 (TwoZoneReach.step
                    (v2_cc_reach_ptr hcurNe (fun q => by simp only [bagAdd]; omega)) hedB7)
                    hlocE (v2_cc_reach_ptr hlocZ (fun q => by simp only [bagAdd]; omega))
                    hTc7 fun nxt H8 m8 hle78 hnxtE hTc8 => ?_
                  have hTc8_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr loc)
                    (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt)
                      (v2CcRkeep lh ngPfx rest))))
                    (fun q => by simp only [v2CcRkeep, bagAdd]; omega) hTc8
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hlocZ hTc8_s fun _ H9 m9 hle89 hTc9 => ?_
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_pos_dec_extra_step hDec hcurNe hTc9 fun _ H10 m10 hle910 hTc10 => ?_
                      have hle710_k : LkHeapLeOn (HeapReach H7 (rcSupp (v2CcRkeep lh ngPfx rest)))
                          H7 H10 :=
                        lkHeapLeOn_reach_trans (hle78.anti fun _ _ => trivial)
                          (lkHeapLeOn_reach_trans
                            (v2_cc_anti_bag hle89 (fun q => by simp only [bagAdd]; omega))
                            (v2_cc_anti_bag hle910 (fun q => by simp only [bagAdd]; omega)))
                      have hle010 := lkHeapLeOn_reach_trans hle07 hle710_k
                      have hleI10 := lkHeapLeOn_reach_trans hleI7 hle710_k
                      have hSaved10 := v2_ct_lctx_mono_bag hle710_k
                        (fun q => by simp only [v2CcRkeep, bagAdd]; omega) hSaved7
                      by_cases hnxtZ : nxt = 0#64
                      · subst hnxtZ; sym => fsteps; ftactic =>
                          exact ⟨lh7, ln7, ng7, te6, ta6, lctxN7, H10, ext6, td6, hta6, by omega,
                            (fun h => by cases h), hSaved10, hle010, hleI10, hKeep6, hTc10⟩
                      have hle810_n : LkHeapLeOn (HeapReach H8 (rcSupp (bagAdd td6.bag
                          (bagAdd edI.bag (bagAdd (v2BagOfOptPtr lh7) (bagAdd (v2BagOfOptPtr nxt)
                            (v2CcRkeep lh ngPfx rest))))))) H8 H10 :=
                        lkHeapLeOn_reach_trans
                          (v2_cc_anti_bag hle89 (fun q => by simp only [bagAdd]; omega)) hle910
                      have hnxtE10 : LiveExprIn H10 nxt (bodyE.instantiatePure 0 [.fvar fidL]
                          false) :=
                        liveExprIn_mono_on hle810_n v2Step
                          (v2_cc_reach_ptr hnxtZ (fun q => by simp only [bagAdd]; omega))
                          (hnxtE hnxtZ)
                      sym => fsteps; ftactic =>
                        exact ⟨bodyE.instantiatePure 0 [.fvar fidL] false, lh7, ln7, ng7, te6, ta6,
                          lctxN7, H10, ext6, td6,
                          by rw [v2ForallArity_instPure]; simp only [v2ForallArity]; omega,
                          hta6, by rw [hi1]; omega,
                          by
                            rw [hi1, v2ForallArity_instPure]; simp only [v2ForallArity] at hArSum;
                            omega,
                          by rw [hi1]; omega, hnxtZ, hnxtE10, hSaved10,
                          fun x hx => by rw [hEqN7]; exact List.mem_cons_of_mem _ (hSubLctx x hx),
                          hle010, hleI10, hKeep6, hTc10⟩

private theorem v2_cc_inner_loop_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors indConst ngPfx ngIdx0
      nindices resLvl recNm seenN cs cnmP t0P ngI : BitVec 64}
    {isImp hasPrj hasLE tmpErr0 teA : BitVec 32}
    {params ta0 seen0 taI seen1 lctxNodes : List (BitVec 64)}
    {H0 HI HA : LkHeapMap} {ext0 extA : AllocMap}
    {edI : LkDecodeEnvData} {tdA : LkDecodeTcStateData}
    {indNm pfxNm : LkName} {indConstE : LkExpr} {uRes : LkLevel}
    {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {Jout Lout Jin : Cont [i32, i64, i64]} {Jsj : Cont [i32, i64]} {mA : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hLctxTy : Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hDefEq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hSort : Γ.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hGeq : Γ.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hPos : Γ.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hs0 : seen0.length = 64)
    (htaI : taI.length = 32) (hseenL1 : seen1.length = 64)
    (hNgBud : ngIdx0.toNat + 2000000 ≤ 0xFFFFFFFF)
    (hseenLt : seenN.toNat < 64) (hngI : ngI.toNat ≤ ngIdx0.toNat + seenN.toNat * 16448)
    (hindNm0 : LiveNameIn H0 indName indNm)
    (hindNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hResL0 : LiveLevelIn H0 resLvl uRes)
    (hResLR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      resLvl)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxNodes lh)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H0 lctxNodes fid ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (ht0Ne : t0P ≠ 0#64) (ht0A : LiveExprIn HA t0P c0.type)
    (hle0A : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 HA)
    (hleIA : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) HI HA)
    (hExtKeepA : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extA q = some c)
    (hTcA : v2IndTcPre st rt pool envRaw stRaw lh ln teA HA extA edI tdA lctxNodes
      (bagAdd (v2BagOfOptPtr t0P) (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)) mA)
    (hJin : ∀ v m, v2CcInnerExitPost st rt pool envRaw stRaw lh ln lparams nparams indName origTy
      ctors
      indConst ngPfx ngIdx0 nindices resLvl recNm ngI isImp hasPrj hasLE tmpErr0 params ta0 seen0
      seen1 lctxNodes H0 HI ext0 edI c0 rest F v m → Jin v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CcInnerLoopExpr st rt ctors seenN cs cnmP t0P lh ln Jout Lout Jin Jsj) mA := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  let invIn := v2CcInnerInv st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
    indConst ngPfx ngIdx0 nindices resLvl recNm ngI isImp hasPrj hasLE tmpErr0 params ta0 seen0
    seen1 lctxNodes H0 HI ext0 edI c0 rest F
  refine wp_while_record (ts := [i32, i64, i64])
    (α := BitVec 32 × BitVec 64 × BitVec 64 × LkExpr × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32
      ×
      List (BitVec 64) × List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => v2ForallArity s.2.2.2.1) (fun _ =>
      True) invIn emp
    (fun _L hL => hL (0#32, t0P, 0#64, c0.type, lh, ln, ngI, teA, taI, lctxNodes, HA, extA,
      tdA) mA trivial
      (by
        rw [sep_emp];
        exact ⟨htaI, by simp, by simp, by simp, ht0Ne, ht0A, hTcA.2.2.2.2.2.2.2.1, fun _ h => h,
          hle0A, hleIA, hExtKeepA, hTcA⟩))
    fun Lin ⟨rc, cur, i, curE, lhL, lnL, ngL, teL, taL, lctxNL, HL, extL, tdL⟩ mL _ hmL ihIn => ?_
  rw [sep_emp] at hmL
  rcases hmL with ⟨htaL, hiLe, hArSum, hngL, hcurNe, hcurL, hSavedL, hSubLctx, hle0L, hleIL,
    hExtKeepL, hTcL⟩
  dsimp only [Blocks.get]
  have hLhL : LkLiveHeapInv rt HL mL :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hTcL.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt HL LkPersistMap.empty extL ⋆ _) mL) hTcL.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨_, _, tagL, htagLe, hTagL, _, hFor7L⟩ := v2_pos_expr_info (rt := rt) hcurL
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine hTagL mL hLhL _ _ ?_
  by_cases h7 : tagL = 7
  · subst h7
    obtain ⟨un, domE, bodyE, bi, _, domP, bP, rfl, _, hdomL, hbL, _, hedDom, hedB, hGetDom,
      hGetB⟩ := hFor7L rfl
    by_cases hrc0 : rc = 0#32
    · subst hrc0
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine hGetDom mL hLhL _ _ ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (ts := [i32, i64])
            (fun (rcN, curN, _) mN =>
              ∃ curNE lhN lnN ngN teN taN lctxNN HN extN tdN,
                v2ForallArity curNE < v2ForallArity (.forallE un domE bodyE bi) ∧
                invIn (rcN, curN, i + 1#64, curNE, lhN, lnN, ngN, teN, taN, lctxNN, HN, extN,
                  tdN) mN)
            (fun _Jstep (rcN, curN, _) mN ⟨curNE, lhN, lnN, ngN, teN, taN, lctxNN, HN, extN, tdN,
              hlt, hInvN⟩ => by
              have ihIn_b : Unit → _ := fun () => ihIn; clear ihIn
              sym => fsteps; ftactic =>
                exact ihIn_b () (rcN, curN, i + 1#64, curNE, lhN, lnN, ngN, teN, taN, lctxNN, HN,
                  extN, tdN)
                  mN (by dsimp only; exact hlt) trivial (by rw [sep_emp]; exact hInvN))
            (fun Jstep hJstep => by
              obtain ⟨_, hmL_np⟩ := v2_cc_frame_np hTcL
              by_cases hilt : i.toNat < nparams.toNat
              -- Parameter branch (`i < st->nparams`): `pty = lctx_get_type(params[i].0); is_def_eq;
              -- inst1; dec;`
              ·
                have hult : i.ult nparams = true := by simpa [BitVec.ult] using hilt
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hiLt16 : i.toNat < params.length := by omega
                have hIdxDiv : (i * 8#64).toNat / 8 = i.toNat := by
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega
                have hGetEq : params[(i * 8#64).toNat / 8]'(by omega) = params[i.toNat]'hiLt16 := by
                  congr 1
                obtain ⟨fidP, hpi0, hpiMem0, hpiR0⟩ := hPar0 i.toNat hilt hiLt16
                have hpiL : LiveExprIn HL (params[i.toNat]'hiLt16) (.fvar fidP) :=
                  liveExprIn_mono_on hle0L v2Step hpiR0 hpi0
                have hpiRL := v2RMono hle0L hpiR0
                obtain ⟨fidPtr, hfidL, hedFid, hGetFid⟩ := v2_fvar_id_get (rt := rt) hpiL
                have hLhR0 : lh ≠ 1#64 → HeapReach H0 (rcSupp Rkeep) lh := fun _ =>
                  TwoZoneReach.root (by
                  have hne0 := (v2_pos_lctx_live_info hSavedL).1
                  simp only [rcSupp, Rkeep, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0];
                    simp only [bagSingle, ↓reduceIte]; omega)
                have hpiMemL : v2FvarInLctx HL lctxNL fidP := by
                  obtain ⟨p, dp, np, hpIn, hc, hent⟩ := v2FvarInLctx_mono hle0L hLctx0 hLhR0 hpiMem0
                  exact ⟨p, dp, np, hSubLctx p hpIn, hc, hent⟩
                clear hmL_np
                obtain ⟨_, hmL_par⟩ := v2_cc_frame_np_par hTcL
                sym => fsteps; ftactic =>
                  clear hmL_par; rw [hGetEq]
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine hGetFid mL hLhL _ _ ?_
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_cc_lctx_get_type_step hLctxTy hTcL hfidL
                      (TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega) hpiRL) hedFid)
                      hpiMemL fun pty ptyE hptyL hptyR => ?_
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_st_tc_is_def_eq_step hDefEq hTcL hdomL
                        (TwoZoneReach.step (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
                          simp only [bagSingle, ↓reduceIte]; omega)) hedDom)
                        hptyL (heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hptyR)
                        fun deq te1 H1 ext1 td1 m1 hPresL1 _ hTc1 => ?_
                      have hleL1_k : LkHeapLeOn (HeapReach HL (rcSupp Rkeep)) HL H1 :=
                        hPresL1.2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                      have hle01 := lkHeapLeOn_reach_trans hle0L hleL1_k
                      have hleI1 := lkHeapLeOn_reach_trans hleIL hleL1_k
                      have hKeep1 := v2_cc_pres_extKeep (ta2 := taL) (seen2 := seen1) (by omega) (by
                        omega) hExtKeepL hPresL1
                      have hSaved1 := v2_ct_lctx_mono_bag hleL1_k (fun q => by
                        simp only [Rkeep, bagAdd]; omega) hSavedL
                      obtain ⟨_, hm1_te⟩ := v2_cc_frame_te hTc1
                      by_cases hte1 : te1 ≠ 0#32
                      · sym => fsteps; ftactic =>
                          exact ⟨lhL, lnL, ngL, te1, taL, lctxNL, H1, ext1, td1, htaL, by omega,
                            fun h => absurd h hte1, hSaved1, hle01, hleI1, hKeep1, hTc1⟩
                      · have hte10 : te1 = 0#32 := Classical.not_not.mp hte1; subst hte10
                        by_cases hdeq0 : deq = 0#32
                        · subst hdeq0; sym => fsteps; ftactic =>
                            exact ⟨lhL, lnL, ngL, 0#32, taL, lctxNL, H1, ext1, td1, htaL, by omega,
                              (fun h => by cases h), hSaved1, hle01, hleI1, hKeep1, hTc1⟩
                        · have hcur1 := liveExprIn_mono_on hPresL1.2 v2Step
                            (TwoZoneReach.root (by
                              simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
                              simp only [bagSingle, ↓reduceIte]; omega)) hcurL
                          obtain ⟨bP1, hbL1, hedB1, hGetB1⟩ := v2_pos_forall_body_get (rt :=
                            rt) hcur1
                          have hLh1 : LkLiveHeapInv rt H1 m1 :=
                            lkTwoZoneExt_to_liveHeapInv (by
                              have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
                                _) m1) hTc1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                          have hpi1 : LiveExprIn H1 (params[i.toNat]'hiLt16) (.fvar fidP) :=
                            liveExprIn_mono_on hle01 v2Step hpiR0 hpi0
                          have hpiR1 := v2RMono hle01 hpiR0
                          obtain ⟨_, hm1_par⟩ := v2_cc_frame_par hTc1
                          sym => fsteps; ftactic =>
                            clear hm1_te
                            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                            refine hGetB1 m1 hLh1 _ _ ?_
                            sym => fsteps; ftactic =>
                              clear hm1_par; rw [hGetEq]
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]
                              refine v2_pos_inst1_step hInst hbL1
                                (TwoZoneReach.step (TwoZoneReach.root (by
                                  simp only [rcSupp, bagAdd, v2BagOfOptPtr];
                                  rw [ite_eq_right hcurNe]; simp only [bagSingle,
                                  ↓reduceIte]; omega)) hedB1)
                                hpi1 (heapReach_mono_roots (fun q hq => by
                                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hpiR1)
                                hTc1 fun nxt H2 m2 hle12 hnxtE hTc2 => ?_
                              have hTc2_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
                                (bagAdd (v2BagOfOptPtr nxt) (bagAdd (v2BagOfOptPtr lh) (bagAdd
                                  (v2BagOfOptPtr ngPfx) rest))))
                                (fun q => by simp only [bagAdd]; omega) hTc2
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                refine v2_pos_dec_extra_step hDec hcurNe hTc2_s fun _ H3 m3 hle23
                                  hTc3 => ?_
                                have hle13_k : LkHeapLeOn (HeapReach H1 (rcSupp Rkeep)) H1 H3 :=
                                  lkHeapLeOn_reach_trans (hle12.anti fun _ _ => trivial)
                                    (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                                have hle03 := lkHeapLeOn_reach_trans hle01 hle13_k
                                have hleI3 := lkHeapLeOn_reach_trans hleI1 hle13_k
                                have hSaved3 := v2_ct_lctx_mono_bag hle13_k (fun q => by
                                  simp only [Rkeep, bagAdd]; omega) hSaved1
                                by_cases hnxtZ : nxt = 0#64
                                · subst hnxtZ; sym => fsteps; ftactic =>
                                    exact ⟨lhL, lnL, ngL, 0#32, taL, lctxNL, H3, ext1, td1, htaL, by
                                      omega,
                                      (fun h => by cases h), hSaved3, hle03, hleI3, hKeep1, hTc3⟩
                                · have hnxtE3 := liveExprIn_mono_on hle23 v2Step
                                    (TwoZoneReach.root (by
                                      simp only [rcSupp, bagAdd, v2BagOfOptPtr];
                                      rw [ite_eq_right hnxtZ]; simp only [bagSingle, ↓reduceIte];
                                      omega))
                                    (hnxtE hnxtZ)
                                  sym => fsteps; ftactic =>
                                    exact ⟨bodyE.instantiatePure 0 [.fvar fidP] false, lhL, lnL,
                                      ngL, 0#32,
                                      taL, lctxNL, H3, ext1, td1,
                                      by
                                        rw [v2ForallArity_instPure]; simp only [v2ForallArity];
                                        omega,
                                      htaL, by rw [hi1]; omega,
                                      by
                                        rw [hi1, v2ForallArity_instPure];
                                        simp only [v2ForallArity] at hArSum; omega,
                                      by
                                        have h0 : (i + 1#64).toNat - nparams.toNat = 0 := by
                                          rw [hi1]; omega
                                        have h1 : i.toNat - nparams.toNat = 0 := by omega
                                        rw [h0]; rw [h1] at hngL; exact hngL,
                                      hnxtZ, hnxtE3, hSaved3, hSubLctx, hle03, hleI3, hKeep1, hTc3⟩
              -- Non-parameter field branch (`i ≥ st->nparams`): delegate to `v2_cc_inner_field_wp`!
              ·
                have hultF : i.ult nparams = false := by simp [BitVec.ult]; omega
                sym => fstep; fstep; fstep; fstep; ftactic =>
                  clear hmL_np
                  exact v2_cc_inner_field_wp (ctors := ctors) (seenN := seenN) (cs := cs)
                    (cnmP := cnmP) (t0P := t0P) (Jout := Jout) (Lout := Lout) (Jin := Jin)
                    (Lin := Lin) (Jsj := Jsj) (Jstep := Jstep)
                    hDec hGet hInst hInfer hSort hGeq hNormZ hPos hMkLoc
                    hNgNe hnpLe hniLe hpL hta0 hs0 htaL hseenL1 hNgBud hseenLt hngI
                    (by omega) hiLe hArSum hngL hindNm0 hindNmR0 hIndC0 hIndCR0 hResL0 hResLR0
                    hPfx0 hPar0 hcurNe hcurL hdomL hedDom hSavedL hSubLctx hle0L hleIL hExtKeepL
                    hTcL hJin hJstep)
    · sym => fsteps; ftactic =>
        exact ⟨lhL, lnL, ngL, teL, taL, lctxNL, HL, extL, tdL, htaL, by omega,
          fun h => absurd h hrc0, hSavedL, hle0L, hleIL, hExtKeepL, hTcL⟩
  · have hne7 : BitVec.ofNat 32 tagL ≠ 7#32 := fun h => h7 (by
      have := congrArg BitVec.toNat h; simp at this; omega)
    have hAr0 : v2ForallArity curE = 0 := v2_cc_forall_arity_zero hLhL hcurL h7 hTagL htagLe
    sym => fsteps; ftactic =>
      exact ⟨lhL, lnL, ngL, teL, taL, lctxNL, HL, extL, tdL, htaL, by omega,
        fun _ => ⟨hcurNe, by omega, hiLe, curE, hcurL⟩, hSavedL, hle0L, hleIL, hExtKeepL, hTcL⟩

private theorem v2_cc_ctor_inner_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors indConst ngPfx ngIdx0
      nindices resLvl recNm seenN cs c0P cnmP t0P tlP ngI : BitVec 64}
    {isImp hasPrj hasLE tmpErr0 teI : BitVec 32}
    {params ta0 seen0 taI seen1 lctxNodes : List (BitVec 64)}
    {H0 HI : LkHeapMap} {ext0 extI : AllocMap}
    {edI : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
    {lps : List LkName} {indNm pfxNm : LkName} {indConstE : LkExpr} {uRes : LkLevel}
    {ctorList restC : List LkConstructor} {c0 : LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {Jout Lout : Cont [i32, i64, i64]} {Jsj : Cont [i32, i64]} {mS1 : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hLoose : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hNoMv : Γ.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec)
    (hTcChk : Γ.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hLctxTy : Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hDefEq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hSort : Γ.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hGeq : Γ.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hPos : Γ.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hncLe : ctorList.length ≤ 64) (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hs0 : seen0.length = 64)
    (htaI : taI.length = 32) (hseenL1 : seen1.length = 64)
    (hNgBud : ngIdx0.toNat + 2000000 ≤ 0xFFFFFFFF)
    (hseenSum : seenN.toNat + (c0 :: restC).length = ctorList.length)
    (hsn1 : (seenN + 1#64).toNat = seenN.toNat + 1)
    (hngI : ngI.toNat ≤ ngIdx0.toNat + seenN.toNat * 16448)
    (hlps0 : LiveLpsIn H0 lparams lps)
    (hlpsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      lparams)
    (hindNm0 : LiveNameIn H0 indName indNm)
    (hindNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hResL0 : LiveLevelIn H0 resLvl uRes)
    (hResLR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      resLvl)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxNodes lh)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H0 lctxNodes fid ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hcCons : LkTwoZoneCtor HI LkPersistMap.empty cs 1 [c0P, tlP] [])
    (_hcnmL : LiveNameIn HI cnmP c0.name) (ht0L : LiveExprIn HI t0P c0.type)
    (_hcnmR : HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cnmP)
    (ht0R : HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      t0P)
    (hcsR : HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      cs)
    (hedTl : TwoZoneEdge HI LkPersistMap.empty cs tlP)
    (htlL : LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty)
      restC tlP)
    (hle0I : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 HI)
    (hExtKeepI : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c)
    (hSeenLive1 : ∀ k (_hk : k < (seenN + 1#64).toNat) (hkl : k < seen1.length),
      ∃ nm, LiveNameIn HI (seen1[k]'hkl) nm ∧
        HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (seen1[k]'hkl))
    (hArDone : ∀ c ∈ ctorList, c ∉ c0 :: restC →
      nparams.toNat ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ nparams.toNat + 64)
    (hTcS1 : v2IndTcPre st rt pool envRaw stRaw lh ln teI HI extI edI tdI lctxNodes
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen1 F)) mS1)
    (hJout : ∀ v m, v2CcOuterExitPost st rt pool envRaw stRaw lh ln lparams nparams indName origTy
      ctors
      indConst ngPfx ngIdx0 nindices resLvl recNm isImp hasPrj hasLE tmpErr0 params ta0 seen0
      lctxNodes H0 ext0 ctorList rest F v m → Jout v m)
    (ihO : ∀ (s : BitVec 32 × BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × BitVec 32 ×
        List (BitVec 64) × List (BitVec 64) × LkHeapMap × AllocMap ×
        LkDecodeEnvData × LkDecodeTcStateData) (m : Mem 64),
      s.2.2.2.1.length < (c0 :: restC).length → True →
      v2CcOuterInv st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
        indConst ngPfx ngIdx0 nindices resLvl recNm isImp hasPrj hasLE tmpErr0 params ta0 seen0
        lctxNodes H0 ext0 ctorList rest F s m →
      Lout (s.1, s.2.1, s.2.2.1, ()) m) :
    wp Γ Q (fun _ _ _ _ => False) (v2CcCtorInnerExpr st rt ctors seenN cs cnmP t0P Jout Lout Jsj)
      mS1 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hseenLt : seenN.toNat < 64 := by simp only [List.length_cons] at hseenSum; omega
  conv => arg 4; whnf
  -- 1. `check_structural`, `has_loose_bvars`, `check_no_mvar_fvar`, `tc_check`, `dec chk`
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_cc_check_struct_step hStruct hTcS1 ht0L
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) ht0R)
    fun sr m1 hTc1 => ?_
  by_cases hsr : sr ≠ 0#32
  · by_cases hsr15 : sr = 15#32
    · subst hsr15; sym => fsteps; ftactic =>
        exact ⟨ngI, teI, taI, seen1, HI, extI, edI, tdI, htaI, hseenL1, by omega, hle0I, hExtKeepI,
          (fun h => by cases h), hTc1⟩
    · sym => fsteps; ftactic =>
        exact ⟨ngI, teI, taI, seen1, HI, extI, edI, tdI, htaI, hseenL1, by omega, hle0I, hExtKeepI,
          (fun h => by cases h), hTc1⟩
  · have hsr0 : sr = 0#32 := Classical.not_not.mp hsr; subst hsr0
    have hLh1 : LkLiveHeapInv rt HI m1 :=
      lkTwoZoneExt_to_liveHeapInv (by have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
        (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) m1) hTc1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hLoose; dsimp only [vals, Arg.val]
      refine v2_expr_has_loose_bvars_spec hLh1 ht0L fun lb => ?_
      by_cases hlb : lb ≠ 0#32
      · sym => fsteps; ftactic =>
          exact ⟨ngI, teI, taI, seen1, HI, extI, edI, tdI, htaI, hseenL1, by
            omega, hle0I, hExtKeepI,
            (fun h => by cases h), hTc1⟩
      · have hlb0 : lb = 0#32 := Classical.not_not.mp hlb; subst hlb0
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hNoMv; dsimp only [vals, Arg.val]
          refine ⟨rt, HI, c0.type, hLh1, ht0L, fun nf _ => ?_⟩
          by_cases hnf : nf ≠ 0#32
          · sym => fsteps; ftactic =>
              exact ⟨ngI, teI, taI, seen1, HI, extI, edI, tdI, htaI, hseenL1, by
                omega, hle0I, hExtKeepI,
                fun h => absurd h hnf, hTc1⟩
          · have hnf0 : nf = 0#32 := Classical.not_not.mp hnf; subst hnf0
            have hlpsI := liveLpsIn_mono_on hle0I v2Step hlpsR0 hlps0
            have hlpsRI := v2RMono hle0I hlpsR0
            obtain ⟨_, hm1_lp⟩ := (v2_cc_frame_extra hTc1).2.2.2.1
            sym => fsteps; ftactic =>
              clear hm1_lp
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_st_tc_check_step hTcChk hTc1 ht0L
                (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) ht0R)
                hlpsI (heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hlpsRI)
                fun chk te2 H2 ext2 td2 m2 hPresI2 hchk0 _ hTc2 => ?_
              have hleI2_k : LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI H2 :=
                hPresI2.2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
              have hle02 := lkHeapLeOn_reach_trans hle0I hleI2_k
              have hKeep2 := v2_cc_pres_extKeep (ta2 := taI) (seen2 := seen1) (by omega) (by
                omega) hExtKeepI hPresI2
              by_cases hchkZ : chk = 0#64
              · subst hchkZ
                obtain ⟨_, hm2_te⟩ := v2_cc_frame_te hTc2
                sym => fsteps; ftactic =>
                  exact ⟨ngI, te2, taI, seen1, H2, ext2, edI, td2, htaI, hseenL1, by
                    omega, hle02, hKeep2,
                    fun h => absurd h (hchk0 rfl),
                    v2_pos_tcPre_rebag (fun q => by
                      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc2⟩
              · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hchkZ hTc2 fun _ H3 m3 hle23 hTc3 => ?_
                  have hle23_k : LkHeapLeOn (HeapReach H2 (rcSupp Rkeep)) H2 H3 :=
                    hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                  have hleI3 := lkHeapLeOn_reach_trans hleI2_k hle23_k
                  have hle03 := lkHeapLeOn_reach_trans hle0I hleI3
                  -- 2. `saved_head = st->lctx.head; saved_num = st->lctx.num_indices;
                  -- lk_inc(saved_head); lk_inc(t0);`
                  obtain ⟨hLhNe, hLhObj, hLhR⟩ := v2_pos_lctx_live_info hTc3.2.2.2.2.2.2.2.1
                  obtain ⟨_, hm3_l⟩ := v2_cc_frame_lctx hTc3
                  sym => fsteps; ftactic =>
                    clear hm3_l
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_inc_step hInc hLhNe hTc3 hLhObj
                      (hLhR.imp id (fun h => h.imp id (fun f => f _ (fun q => by
                        simp only [bagAdd]; omega))))
                      fun m4 hle34 hTc4 => ?_
                    let H4 := LkHeapMap.incAtN H3 lh 1
                    have hle34_k : LkHeapLeOn (HeapReach H3 (rcSupp Rkeep)) H3 H4 :=
                      hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                    have hleI4 := lkHeapLeOn_reach_trans hleI3 hle34_k
                    have ht0_4 := liveExprIn_mono_on hleI4 v2Step ht0R ht0L
                    have ht0R4 := v2RMono hleI4 ht0R
                    have ht0Ne := (v2_pos_expr_info (rt := rt) ht0_4).1
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_pos_inc_step hInc ht0Ne hTc4 (v2_pos_liveExpr_liveObj ht0_4)
                        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) ht0R4)))
                        fun m5 hle45 hTc5 => ?_
                      let H5 := LkHeapMap.incAtN H4 t0P 1
                      have hle45_k : LkHeapLeOn (HeapReach H4 (rcSupp Rkeep)) H4 H5 :=
                        hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                      have hleI5 := lkHeapLeOn_reach_trans hleI4 hle45_k
                      have hle05 := lkHeapLeOn_reach_trans hle0I hleI5
                      have ht0_5 := liveExprIn_mono_on hleI5 v2Step ht0R ht0L
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group (ts := [i32, i64, i64])
                          (v2CcInnerExitPost st rt pool envRaw stRaw lh ln lparams nparams indName
                            origTy ctors
                            indConst ngPfx ngIdx0 nindices resLvl recNm ngI isImp hasPrj hasLE
                              tmpErr0
                            params ta0 seen0 seen1 lctxNodes H0 HI ext0 edI c0 rest F)
                          (fun Jin (rcF, curF, iF, _) mF hExit =>
                            v2_cc_post_inner_wp (cnmP := cnmP) (t0P := t0P) (Jout := Jout) (Lout :=
                              Lout) (Jin := Jin) (Jsj := Jsj)
                              hDec hGet hValApp hnpLe hniLe hpL hseenL1 hseenSum hsn1 hngI
                              hindNm0 hindNmR0 hIndC0 hIndCR0 hPar0 hcCons hcsR hedTl htlL
                                hSeenLive1 hArDone hExit ihO)
                          (fun Jin hJin =>
                            v2_cc_inner_loop_wp (cs := cs) (cnmP := cnmP) (Jout := Jout) (Lout :=
                              Lout) (Jin := Jin) (Jsj := Jsj)
                              hDec hGet hTag hLctxTy hDefEq hInst hInfer hSort hGeq hNormZ hPos
                                hMkLoc
                              hNgNe hnpLe hniLe hpL hta0 hs0 htaI hseenL1 hNgBud hseenLt hngI
                              hindNm0 hindNmR0 hIndC0 hIndCR0 hResL0 hResLR0 hLctx0 hPfx0 hPar0
                              ht0Ne ht0_5 hle05 hleI5 hKeep2 hTc5 hJin)

private theorem v2_cc_outer_loop_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors indConst ngPfx ngIdx0
      nindices resLvl recNm : BitVec 64}
    {isImp hasPrj hasLE tmpErr0 : BitVec 32} {params ta0 seen0 lctxNodes : List (BitVec 64)}
    {H0 H8 : LkHeapMap} {ext0 ext7 : AllocMap} {ed7 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {lps : List LkName} {indNm recNmV pfxNm : LkName} {indConstE : LkExpr}
    {uRes : LkLevel} {ctorList : List LkConstructor} {rest : Bag} {F : Mem 64 → Prop}
    {Jout : Cont [i32, i64, i64]} {m8 : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hEnvCont : Γ.Has "lk_env_contains" v2EnvContainsSpec)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hLoose : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hNoMv : Γ.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec)
    (hTcChk : Γ.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hLctxTy : Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hDefEq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hSort : Γ.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hGeq : Γ.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hPos : Γ.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hncLe : ctorList.length ≤ 64) (hpL : params.length = 16) (htaL0 : ta0.length = 32)
    (hseenL0 : seen0.length = 64) (hNgBud : ngIdx0.toNat + 2000000 ≤ 0xFFFFFFFF)
    (hlps0 : LiveLpsIn H0 lparams lps)
    (hlpsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      lparams)
    (hindNm0 : LiveNameIn H0 indName indNm)
    (hindNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) indName)
    (hctors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hctorsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) ctors)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      indConst)
    (hResL0 : LiveLevelIn H0 resLvl uRes)
    (hResLR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      resLvl)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
      rest))) recNm)
    (hLctx0 : LiveLctxChainMemSafe H0 lctxNodes lh)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H0 lctxNodes fid ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          (params[k]'hkl))
    (hle08_k : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest)))) H0 H8)
    (hExtKeep7 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) mX →
      q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext7 q = some c)
    (hTc8 : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr0 H8 ext7 ed7 td0 lctxNodes
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2CcExtraMem st lparams origTy ctors resLvl recNm isImp hasPrj hasLE seen0 F)) m8)
    (hJout : ∀ v m, v2CcOuterExitPost st rt pool envRaw stRaw lh ln lparams nparams indName origTy
      ctors
      indConst ngPfx ngIdx0 nindices resLvl recNm isImp hasPrj hasLE tmpErr0 params ta0 seen0
      lctxNodes H0 ext0 ctorList rest F v m → Jout v m) :
    wp Γ Q (fun _ _ _ _ => False) (v2CcOuterLoopExpr st rt ctors Jout) m8 := by
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  let invO := v2CcOuterInv st rt pool envRaw stRaw lh ln lparams nparams indName origTy ctors
    indConst ngPfx ngIdx0 nindices resLvl recNm isImp hasPrj hasLE tmpErr0 params ta0 seen0
    lctxNodes H0 ext0 ctorList rest F
  have hctors8 : LkListRealizes H8 LkPersistMap.empty (LkConstructor.Realizes H8 LkPersistMap.empty)
      ctorList ctors :=
    lkListRealizes_monoOn hle08_k.to_lkHeapMonoOn v2Step
      (fun _ _ hp hc => by
        rcases hc with ⟨np, tp, hcc, hn, ht⟩
        exact ⟨np, tp, lkTwoZoneCtor_monoOn hle08_k.to_lkHeapMonoOn hp hcc,
          liveNameIn_mono_on hle08_k v2Step
            (TwoZoneReach.step hp (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) hn,
          liveExprIn_mono_on hle08_k v2Step
            (TwoZoneReach.step hp (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) ht⟩)
      hctorsR0 hctors0
  have hctorsR8 := v2RMono hle08_k hctorsR0
  refine wp_while_record (ts := [i32, i64, i64])
    (α := BitVec 32 × BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × LkHeapMap × AllocMap ×
      LkDecodeEnvData × LkDecodeTcStateData)
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => s.2.2.2.1.length) (fun _ => True) invO emp
    (fun _L hL => hL (0#32, 0#64, ctors, ctorList, ngIdx0, tmpErr0, ta0, seen0, H8, ext7, ed7, td0)
      m8 trivial (by
        rw [sep_emp]
        exact ⟨htaL0, hseenL0, by simp, by simp, hctors8, hctorsR8, hle08_k, hExtKeep7,
          fun _ hk => by simp at hk, fun _ c hc hnot => absurd hc hnot, hTc8⟩))
    fun Lout ⟨rc, seenN, cs, remC, ngI, teI, taI, seenI, HI, extI, edI, tdI⟩ mI _ hmI ihO => ?_
  rw [sep_emp] at hmI
  rcases hmI with ⟨htaI, hseenI, hseenSum, hngI, hcsL, hcsR, hle0I, hExtKeepI, hSeenLiveI, hArDone,
    hTcI⟩
  dsimp only [Blocks.get]
  apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
  cases remC with
  | nil =>
    have hcs1 : cs = 1#64 := hcsL
    subst hcs1; rw [ite_eq_left (by decide)]
    sym => fsteps; ftactic =>
      exact ⟨ngI, teI, taI, seenI, HI, extI, edI, tdI, htaI, hseenI, by
        simp only [List.length_nil] at hseenSum; omega, hle0I,
        hExtKeepI, fun hrc0 => ⟨by simp at hseenSum; omega, by
          have hsEq : seenN.toNat = ctorList.length := by simp at hseenSum; omega
          simpa [hsEq] using hSeenLiveI, fun c hc => hArDone hrc0 c hc (by simp)⟩, hTcI⟩
  | cons c0 restC =>
    rcases hcsL with ⟨c0P, tlP, hcCons, ⟨cnmP, t0P, hcCtor, hcnmL, ht0L⟩, htlL⟩
    rw [ite_eq_right (by rw [hcCons.2.1]; decide)]
    by_cases hrc0 : rc = 0#32
    · subst hrc0
      have hLhI : LkLiveHeapInv rt HI mI :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI)
            hTcI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have ⟨hedC0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by
        simp)
      have ⟨hedTl, _, _, hGetTl⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by
        simp)
      have ⟨hedCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 0) (by simp) (by
        simp)
      have ⟨hedT0, _, hGetT0, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 1) (by simp) (by
        simp)
      have hcnmR : HeapReach HI (rcSupp Rkeep) cnmP := TwoZoneReach.step (TwoZoneReach.step hcsR
        hedC0) hedCnm
      have ht0R : HeapReach HI (rcSupp Rkeep) t0P := TwoZoneReach.step (TwoZoneReach.step hcsR
        hedC0) hedT0
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine hGetC0 (by decide) mI hLhI _ _ ?_
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hCnm; dsimp only [vals, Arg.val]
          refine hGetCnm mI hLhI _ _ ?_
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hCty; dsimp only [vals, Arg.val]
            refine hGetT0 mI hLhI _ _ ?_
            sym => fsteps_nogrp; ftactic =>
              -- `while (sj < seen_n)` duplicate-ctor-name check!
              refine wp_join_group (ts := [i32, i64])
                (fun (rcS, _, _) mS => mS = mI)
                (fun Jsj (rcS, _, _) mS hmS => by
                  subst hmS
                  by_cases hrcS : rcS = 0#32
                  · subst hrcS
                    obtain ⟨_, hmS_ec⟩ := (v2_cc_frame_extra hTcI).2.2.2.2.2.1
                    sym => fsteps; ftactic =>
                      clear hmS_ec
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_st_env_contains_step hEnvCont hTcI hcnmL
                        (heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hcnmR)
                        fun cDup => ?_
                      by_cases hcDup : cDup ≠ 0#32
                      · sym => fsteps; ftactic =>
                          exact ⟨ngI, teI, taI, seenI, HI, extI, edI, tdI, htaI, hseenI, by omega,
                            hle0I, hExtKeepI, (fun h => by cases h), hTcI⟩
                      · have hcDup0 : cDup = 0#32 := Classical.not_not.mp hcDup; subst hcDup0
                        obtain ⟨_, hmS_rn⟩ := (v2_cc_frame_extra hTcI).2.2.2.2.2.2.1
                        have hRecNmI := liveNameIn_mono_on hle0I v2Step hRecNmR0 hRecNm0
                        have hRecNmRI := v2RMono hle0I hRecNmR0
                        sym => fsteps; ftactic =>
                          clear hmS_rn
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_cc_name_eq_step hNEq hTcI hcnmL
                            (heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hcnmR)
                            hRecNmI
                            (heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hRecNmRI) ?_
                          by_cases hEqRec : c0.name = recNmV
                          · rw [ite_eq_left hEqRec]; sym => fsteps; ftactic =>
                              exact ⟨ngI, teI, taI, seenI, HI, extI, edI, tdI, htaI, hseenI, by
                                omega,
                                hle0I, hExtKeepI, (fun h => by cases h), hTcI⟩
                          · rw [ite_eq_right hEqRec]
                            have hsnLt64 : seenN.toNat < seenI.length := by simp at hseenSum; omega
                            have hsnDiv : (seenN * 8#64).toNat / 8 = seenN.toNat := by
                              rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                                Nat.mod_eq_of_lt (by omega)]; omega
                            have hsn1 : (seenN + 1#64).toNat = seenN.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hmS_st : (array64 (st + 1584#64) seenI ⋆
                                (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ cell64 st rt ⋆
                                 cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                                 cell (t := i32) (st + 164#64) teI ⋆
                                   sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                                 cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                                 cell64 (st + 104#64) indConst ⋆
                                   sfNameGenMem (st + 192#64) ngPfx ngI ⋆
                                 cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
                                 array64 (st + 2096#64) taI ⋆ cell64 (st + 40#64) lparams ⋆
                                 cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
                                 cell64 (st + 112#64) resLvl ⋆ cell64 (st + 128#64) recNm ⋆
                                 cell (t := i32) (st + 140#64) isImp ⋆ cell (t :=
                                   i32) (st + 148#64) hasPrj ⋆
                                 cell (t := i32) (st + 156#64) hasLE ⋆
                                 tdI.mem (HI, extI) stRaw rt pool envRaw ⋆ edI.mem (HI,
                                   extI) envRaw ⋆ F)) mS := by
                              have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2
                              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                v2CcExtraMem at hm; fperm hm
                            sym => fsteps; ftactic =>
                              rename_i mS1 pk hpk _ hmS1
                              rw [hsnDiv] at hpk; subst hpk
                              let seen1 := seenI.set seenN.toNat cnmP
                              have hseenL1 : seen1.length = 64 := by simp [seen1, hseenI]
                              have hSeenLive1 : ∀ k (_hk : k < (seenN + 1#64).toNat) (hkl : k <
                                seen1.length),
                                  ∃ nm, LiveNameIn HI (seen1[k]'hkl) nm ∧
                                    HeapReach HI (rcSupp Rkeep) (seen1[k]'hkl) := by
                                intro k hk hkl
                                by_cases hke : k = seenN.toNat
                                · subst hke; simp only [seen1,
                                    List.getElem_set_self]; exact ⟨c0.name, hcnmL, hcnmR⟩
                                · rw [List.getElem_set_ne (by omega)]
                                  exact hSeenLiveI k (by omega) (by omega)
                              have hTcS1 := v2_cc_tcPre_upd (ta2 := taI) (seen2 := seen1) rfl (by
                                omega) hTcI
                                hTcI.2.2.2.2.2.2.2.1 hTcI.2.2.2.2.2.2.2.2.1
                                (by
                                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                    v2CcExtraMem; fperm hmS1)
                              exact v2_cc_ctor_inner_wp (Jout := Jout) (Lout := Lout) (Jsj := Jsj)
                                hInc hDec hGet hStruct hLoose hNoMv hTcChk hTag hLctxTy hDefEq hInst
                                hInfer hSort hGeq hNormZ hPos hMkLoc hValApp
                                hNgNe hnpLe hniLe hncLe hpL htaL0 hseenL0 htaI hseenL1 hNgBud
                                  hseenSum hsn1 hngI
                                hlps0 hlpsR0 hindNm0 hindNmR0 hIndC0 hIndCR0 hResL0 hResLR0 hLctx0
                                  hPfx0 hPar0
                                hcCons hcnmL ht0L hcnmR ht0R hcsR hedTl htlL hle0I hExtKeepI
                                  hSeenLive1
                                (hArDone rfl) hTcS1 hJout
                                (fun s m h1 h2 hInv => ihO s m h1 h2 (by rw [sep_emp]; exact hInv))
                  · sym => fsteps; ftactic =>
                      exact ⟨ngI, teI, taI, seenI, HI, extI, edI, tdI, htaI, hseenI, by omega,
                        hle0I, hExtKeepI, fun h => absurd h hrcS, hTcI⟩)
                (fun Jsj hJsj => by
                  let invSj : (BitVec 64) → Mem 64 → Prop := fun sj mS => mS = mI ∧
                    sj.toNat ≤ seenN.toNat
                  refine wp_while_record (ts := [i64]) (α := BitVec 64) (fun s => (s, ()))
                    (fun s => seenN.toNat - s.toNat) (fun _ => True) invSj emp
                    (fun _L hL => hL 0#64 mI trivial (by rw [sep_emp]; exact ⟨rfl, by simp⟩))
                    fun _L sj mS _ hmS ihSj => ?_
                  have ihSj_b : Unit → _ := fun () => ihSj; clear ihSj
                  rw [sep_emp] at hmS; rcases hmS with ⟨rfl, hsjLe⟩
                  dsimp only [Blocks.get]
                  by_cases hsjLt : sj.toNat < seenN.toNat
                  · have hsjUlt : sj.ult seenN = true := by simpa [BitVec.ult] using hsjLt
                    have hsjLt64 : sj.toNat < seenI.length := by simp at hseenSum; omega
                    have hIdxDiv : (sj * 8#64).toNat / 8 = sj.toNat := by
                      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega)]; omega
                    have hGetEq : seenI[(sj * 8#64).toNat / 8]'(by omega) =
                      seenI[sj.toNat]'hsjLt64 := by
                      congr 1
                    obtain ⟨_, hmI_sj⟩ := (v2_cc_frame_extra hTcI).2.2.2.2.2.2.2
                    sym => fsteps; ftactic =>
                      clear hmI_sj
                      rw [hGetEq]
                      obtain ⟨snmV, hsnmL, hsnmR⟩ := hSeenLiveI sj.toNat hsjLt hsjLt64
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_cc_name_eq_step hNEq hTcI hsnmL
                        (heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hsnmR)
                        hcnmL
                        (heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hcnmR) ?_
                      by_cases hEqNm : snmV = c0.name
                      · rw [ite_eq_left hEqNm]; sym => fsteps; ftactic => exact rfl
                      · rw [ite_eq_right hEqNm]
                        have hsj1 : (sj + 1#64).toNat = sj.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        sym => fsteps; ftactic =>
                          exact ihSj_b () (sj + 1#64) mS (by rw [hsj1]; omega) trivial (by
                            rw [sep_emp]; exact ⟨rfl, by omega⟩)
                  · have hsjUltF : sj.ult seenN = false := by simp [BitVec.ult]; omega
                    sym => fsteps; ftactic => exact rfl)
    · sym => fsteps; ftactic =>
        exact ⟨ngI, teI, taI, seenI, HI, extI, edI, tdI, htaI, hseenI, by omega,
          hle0I, hExtKeepI, fun h => absurd h hrc0, hTcI⟩

theorem lk_v2_ind_check_ctors_wp (Γ : Env) {rt pool : BitVec 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec) (hAx : Γ.Has "lk_ax_val_mk" v2AxValMkSpec)
    (hCiAx : Γ.Has "lk_cinfo_mk_ax"
      (v2CinfoMkSpec (fun H v p => LkAxiomVal.Realizes H LkPersistMap.empty v p)
        LkConstInfo.axInfo))
    (hEnvAdd : Γ.Has "lk_env_add_const" v2EnvAddConstSpec)
    (hEnvEr : Γ.Has "lk_env_erase" v2EnvEraseSpec)
    (hEnvCont : Γ.Has "lk_env_contains" v2EnvContainsSpec)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hLoose : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hNoMv : Γ.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec)
    (hTcChk : Γ.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hLctxTy : Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hDefEq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hSort : Γ.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hGeq : Γ.Has "lk_level_is_geq" v2LevelIsGeqSpec)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hPos : Γ.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec) :
    ∀ xs m Q, lkV2IndCheckCtorsSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_check_ctors.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_check_ctors]; rintro ⟨st, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh, ln, lparams, nparams, indName, origTy, ctors, indConst, ngPfx, ngIdx0,
      nindices, resLvl, recNm, isImp, hasPrj, hasLE, tmpErr0, params, ta0, seen0,
      H0, ext0, envData0, td0, lctxNodes, rest, lps, indNm, recNmV, pfxNm, origTyE, indConstE,
      uRes, ctorList, F,
      hNgNe, hnpLe, hniLe, hncLe, hpL, htaL0, hseenL0, hNgBud,
      hlps0, hlpsR0, hindNm0, hindNmR0, horig0, horigR0, hctors0, hctorsR0,
      hIndC0, hIndCR0, hResL0, hResLR0, hRecNm0, hRecNmR0, hPfx0, hPar0, hTc0, hQ⟩
  unfold Func.wp lk_v2_ind_check_ctors_body
  let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hIndNmNe := v2_pos_liveName_ne_zero hindNm0
  have hLpsNe := (v2_liveLps_liveObj hlps0).1
  have hOrigNe := (v2_pos_expr_info (rt := rt) horig0).1
  -- 1. `lk_inc(st->ind_name); lk_inc(st->lparams); lk_inc(st->orig_ty);`
  have hm0_u := hTc0.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm0_u
  sym => fsteps; ftactic =>
    clear hm0_u
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_inc_step hInc hIndNmNe hTc0 (v2_liveName_liveObj hindNm0)
      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hindNmR0)))
      fun m1 hle01 hTc1 => ?_
    let H1 := LkHeapMap.incAtN H0 indName 1
    have hle01_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H1 :=
      hle01.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
    have hlps1 := liveLpsIn_mono_on hle01_k v2Step hlpsR0 hlps0
    have hlpsR1 := v2RMono hle01_k hlpsR0
    have hm1_u := hTc1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm1_u
    sym => fsteps; ftactic =>
      clear hm1_u
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hLpsNe hTc1 (v2_liveLps_liveObj hlps1).2
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hlpsR1)))
        fun m2 hle12 hTc2 => ?_
      let H2 := LkHeapMap.incAtN H1 lparams 1
      have hle02_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H2 :=
        lkHeapLeOn_reach_trans hle01_k
          (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
      have horig2 := liveExprIn_mono_on hle02_k v2Step horigR0 horig0
      have horigR2 := v2RMono hle02_k horigR0
      have hm2_u := hTc2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm2_u
      sym => fsteps; ftactic =>
        clear hm2_u
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_inc_step hInc hOrigNe hTc2 (v2_pos_liveExpr_liveObj horig2)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) horigR2)))
          fun m3 hle23 hTc3 => ?_
        let H3 := LkHeapMap.incAtN H2 origTy 1
        have hle03_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H3 :=
          lkHeapLeOn_reach_trans hle02_k
            (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
        have hindNm3 := liveNameIn_mono_on hle03_k v2Step hindNmR0 hindNm0
        have hlps3 := liveLpsIn_mono_on hle03_k v2Step hlpsR0 hlps0
        have horig3 := liveExprIn_mono_on hle03_k v2Step horigR0 horig0
        have hTc3_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr indName)
          (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr origTy) (bagAdd (v2BagOfOptPtr
            ngPfx) rest))))
          (fun q => by simp only [bagAdd]; omega) hTc3
        have hm3_u := hTc3_s.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm3_u
        sym => fsteps; ftactic =>
          clear hm3_u
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_cc_cval_mk_step hCval hIndNmNe hLpsNe hOrigNe hTc3_s hindNm3 hlps3 horig3
            fun cval H4 m4 hle34 hcv4 hTc4 => ?_
          have hle04_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H4 :=
            lkHeapLeOn_reach_trans hle03_k
              (hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
          by_cases hcv0 : cval = 0#64
          · subst hcv0
            have hTc4' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) rest)
              (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc4
            sym => fsteps; ftactic =>
              exact hQ 15#32 ngIdx0 tmpErr0 ta0 seen0 H4 ext0 envData0 td0 m4 htaL0 hseenL0 (by
                omega)
                hle04_k (fun _ _ _ _ h => h) (v2_cc_extNew_of_tcPre hTc4') (fun h => by
                  cases h) hTc4'
          · sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_cc_ax_val_mk_step hAx hcv0 hTc4 (hcv4 hcv0) fun aval H5 m5 hle45 hav5
                hTc5 => ?_
              have hle05_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H5 :=
                lkHeapLeOn_reach_trans hle04_k
                  (hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
              by_cases hav0 : aval = 0#64
              · subst hav0
                have hTc5' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) rest)
                  (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc5
                sym => fsteps; ftactic =>
                  exact hQ 15#32 ngIdx0 tmpErr0 ta0 seen0 H5 ext0 envData0 td0 m5 htaL0 hseenL0 (by
                    omega)
                    hle05_k (fun _ _ _ _ h => h) (v2_cc_extNew_of_tcPre hTc5') (fun h => by
                      cases h) hTc5'
              · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_cc_cinfo_mk_ax_step hCiAx hav0 hTc5 (hav5 hav0) fun aci H6 m6 hle56 hci6
                    hTc6 => ?_
                  have hle06_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H6 :=
                    lkHeapLeOn_reach_trans hle05_k
                      (hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                  by_cases haci0 : aci = 0#64
                  · subst haci0
                    have hTc6' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) rest)
                      (fun q => by
                        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc6
                    sym => fsteps; ftactic =>
                      exact hQ 15#32 ngIdx0 tmpErr0 ta0 seen0 H6 ext0 envData0 td0 m6 htaL0 hseenL0
                        (by omega)
                        hle06_k (fun _ _ _ _ h => h) (v2_cc_extNew_of_tcPre hTc6') (fun h => by
                          cases h) hTc6'
                  · have hm6_u := hTc6.2.2.2.2.2.2.2.2.2.2.2
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CcExtraMem at hm6_u
                    sym => fsteps; ftactic =>
                      clear hm6_u
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_cc_env_add_const_step hEnvAdd hTc6 (fun _ h => by
                        cases h) (hci6 haci0)
                        (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right haci0];
                          simp only [bagSingle, ↓reduceIte]; omega))
                        fun arc H7 ext7 ed7 m7 hsub67 hExtKeep7 _ hTc7 => ?_
                      have hle07_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H7 :=
                        lkHeapLeOn_reach_trans hle06_k (hsub67.anti fun _ _ => trivial)
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec haci0 hTc7 fun _ H8 m8 hle78 hTc8 => ?_
                        have hle08_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H8 :=
                          lkHeapLeOn_reach_trans hle07_k
                            (hle78.anti fun p hp => heapReach_mono_roots (fun q hq => by
                              simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp)
                        by_cases harc : arc = 0#32
                        · subst harc
                          obtain ⟨_, hm8_cs⟩ := (v2_cc_frame_extra hTc8).2.2.2.2.1
                          sym => fsteps_nogrp; ftactic =>
                            clear hm8_cs
                            refine wp_join_group (ts := [i32, i64, i64])
                              (v2CcOuterExitPost st rt pool envRaw stRaw lh ln lparams nparams
                                indName origTy ctors
                                indConst ngPfx ngIdx0 nindices resLvl recNm isImp hasPrj hasLE
                                  tmpErr0
                                params ta0 seen0 lctxNodes H0 ext0 ctorList rest F)
                              (fun Jout (rcF, seenNF, csF, _) mF hExit =>
                                v2_cc_post_loop_wp (Jout := Jout) hEnvEr hindNm0 hindNmR0 hExit hQ)
                              (fun Jout hJout =>
                                v2_cc_outer_loop_wp (Jout := Jout) hInc hDec hEnvCont hScal hGet
                                  hCnm hCty hNEq
                                  hStruct hLoose hNoMv hTcChk hTag hLctxTy hDefEq hInst hInfer hSort
                                    hGeq hNormZ
                                  hPos hMkLoc hValApp hNgNe hnpLe hniLe hncLe hpL htaL0 hseenL0
                                    hNgBud
                                  hlps0 hlpsR0 hindNm0 hindNmR0 hctors0 hctorsR0 hIndC0 hIndCR0
                                    hResL0 hResLR0
                                  hRecNm0 hRecNmR0 hTc0.2.2.2.2.2.2.2.1 hPfx0 hPar0 hle08_k (fun q c
                                    hq _ => hExtKeep7 q c hq) hTc8 hJout)
                        · by_cases hdup : arc = 1#32
                          · subst hdup; sym => fsteps; ftactic =>
                              exact hQ 2#32 ngIdx0 tmpErr0 ta0 seen0 H8 ext7 ed7 td0 m8 htaL0
                                hseenL0 (by omega)
                                hle08_k (fun q c hq _ => hExtKeep7 q c hq) (v2_cc_extNew_of_tcPre
                                  hTc8) (fun h => by cases h) hTc8
                          · sym => fsteps; ftactic =>
                              exact hQ 15#32 ngIdx0 tmpErr0 ta0 seen0 H8 ext7 ed7 td0 m8 htaL0
                                hseenL0 (by omega)
                                hle08_k (fun q c hq _ => hExtKeep7 q c hq) (v2_cc_extNew_of_tcPre
                                  hTc8) (fun h => by cases h) hTc8

end

#assert_std3 lk_v2_ind_check_ctors_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtors
