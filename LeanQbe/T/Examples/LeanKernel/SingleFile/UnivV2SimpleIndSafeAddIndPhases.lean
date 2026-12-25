/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndBase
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndPhases

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeCheckRecBase UnivV2SimpleIndSafeAddIndBase
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeAddIndPhases leaked arch imports: {arch.toList}"

public section

/-! ## 1. Shared Full-State Predicate for Phase Transitions (`v2AiStateInv`) -/

/-- Full `LkSimpleIndSt` + `(H, ext, ed, td)` state predicate shared across Phases 1–6 and
cleanup (`v2_ai_finish_wp`). -/
@[expose] def v2AiStateInv
    (rt pool envRaw st stRaw hooks : BitVec 64)
    (lparams nparams indType indName origTy ctors nctors : BitVec 64)
    (stCap : Nat) (H0 : LkHeapMap) (ext0 : AllocMap) (R0 : Bag) (mF_actual : Mem 64)
    (levels indConst resLvl elimLvl recNm : BitVec 64)
    (isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32)
    (lh ln ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64)
    (params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr
      lctxN : List (BitVec 64))
    (H : LkHeapMap) (ext : AllocMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData)
    (m : Mem 64) : Prop :=
  let stBag := v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj recNm elimLvl
    resLvl indConst levels lh ngPfx
  let stMem :=
    v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
      nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec tmpErr ⋆
    v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
    v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
      vVec xs rulesArr stRaw ⋆
    region (st + 4952#64) (stCap - 4952)
  ext st = some stCap ∧
  params.length = 16 ∧ indices.length = 16 ∧ minors.length = 64 ∧ added.length = 68 ∧
  seenCtors.length = 64 ∧ tmpArgs.length = 32 ∧ tmpIdxs.length = 16 ∧ uIdxs.length = 16 ∧
  bU.length = 64 ∧ uVec.length = 64 ∧ vVec.length = 64 ∧ xs.length = 32 ∧
  rulesArr.length = 64 ∧
  nMin.toNat ≤ 64 ∧ nIdxInit.toNat ≤ 16 ∧ nPInit.toNat ≤ 16 ∧ nAdd.toNat ≤ 68 ∧
  (∀ k (_hk : k < nAdd.toNat) (hkl : k < added.length),
    ∃ nm, LiveNameIn H (added[k]'hkl) nm ∧
      HeapReach H (rcSupp (bagAdd stBag R0)) (added[k]'hkl)) ∧
  LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H ∧
  (∀ q c, (q = stRaw ∨ q = envRaw ∨ q ∈ mF_actual) →
    q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext q = some c) ∧
  sfSafeEnvInv (H, ext) envRaw ed ∧ sfSafeTcInv (H, ext) stRaw envRaw td ∧
  v2EnvRecArityOk (H, ext) ed ∧ td.ngIdx.toNat ≤ 0xFFFFFFFF ∧
  LiveLctxChainMemSafe H lctxN lh ∧
  v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd stBag R0))) ∧
  v2ExtFramedSplit ext 0#64 stRaw envRaw ed td (stMem ⋆ Eq mF_actual) ∧
  (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
   td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ stMem ⋆ Eq mF_actual) m

/-- Helper converting `v2AiStateInv` into `v2IndTcPre` on the `v2RecFullExtraMem` layout. -/
private theorem v2_ai_state_to_tcPre_recFull
    {rt pool envRaw st stRaw hooks lparams nparams indType indName origTy
      ctors nctors levels indConst resLvl elimLvl recNm lh ln ngPfx ngIdx nPInit nIdx nIdxInit
      mMaj mC nMin nAdd tmpFv : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr
      lctxN : List (BitVec 64)}
    {stCap : Nat} {H0 H : LkHeapMap} {ext0 ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {R0 : Bag}
    {mF_actual m : Mem 64}
    (hrtNe : rt ≠ 0#64) (hcap : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64)
    (hSt : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec tmpErr
      lh ln ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv
      params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr lctxN
      H ext ed td m) :
    let F_rem := cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
      cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
      cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
      cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
      cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 208#64) nPInit ⋆
      array64 (st + 1584#64) seenCtors ⋆ region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
    let R_rest := bagAdd (v2BagOfArrPrefix nMin.toNat minors)
      (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
        (bagAdd (v2BagOfArrPrefix nPInit.toNat params)
          (bagAdd (v2BagOfOptPtr mC) (bagAdd (v2BagOfOptPtr mMaj)
            (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
              (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
                (bagAdd (v2BagOfOptPtr levels) R0)))))))))
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) R_rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nIdx params tmpArgs
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tmpIdxs uIdxs bU uVec vVec xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F_rem))) m := by
  have hCtxNe : st + 4912#64 ≠ 0#64 := by bv_omega
  have hLctxNe : st + 168#64 ≠ 0#64 := by bv_omega
  have hPerm : ∀ mx, (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName
      origTy ctors nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE
      isRec tmpErr ⋆
    v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
    v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
      vVec xs rulesArr stRaw ⋆
    region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) mx ↔
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nIdx params tmpArgs
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tmpIdxs uIdxs bU uVec vVec xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr
            (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
             cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 112#64) resLvl ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
             cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
             cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 208#64) nPInit ⋆
             array64 (st + 1584#64) seenCtors ⋆ region (st + 4952#64) (stCap - 4952) ⋆
               Eq mF_actual)))) mx := by
    intro mx
    unfold v2IndStHdrMem v2IndStCtxMem v2IndStArrsMem v2IndTcOuterMem v2IndPosExtraMem
      v2RecBuildExtraMem v2RecFullExtraMem
    constructor <;> (intro h; fperm h)
  rcases hSt with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hEnv, hTc, hAr, hNg, hLc, hInv, hSp, hm⟩
  have hInv' : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nMin.toNat minors)
        (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
          (bagAdd (v2BagOfArrPrefix nPInit.toNat params)
            (bagAdd (v2BagOfOptPtr mC) (bagAdd (v2BagOfOptPtr mMaj)
              (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
                (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
                  (bagAdd (v2BagOfOptPtr levels) R0)))))))))))))) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2IndStBag minors indices params nMin nIdxInit
        nPInit mC mMaj recNm elimLvl resLvl indConst levels lh ngPfx) R0)) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nMin.toNat minors)
            (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
              (bagAdd (v2BagOfArrPrefix nPInit.toNat params)
                (bagAdd (v2BagOfOptPtr mC) (bagAdd (v2BagOfOptPtr mMaj)
                  (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
                    (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
                      (bagAdd (v2BagOfOptPtr levels) R0))))))))))))) := by
      funext q; simp only [v2IndStBag, bagAdd]; omega
    exact hEq ▸ hInv
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nIdx params tmpArgs
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tmpIdxs uIdxs bU uVec vVec xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr
              (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
               cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
                 cell64 (st + 112#64) resLvl ⋆
               cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
               cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
               cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 208#64) nPInit ⋆
               array64 (st + 1584#64) seenCtors ⋆ region (st + 4952#64) (stCap - 4952) ⋆
                 Eq mF_actual))))) := by
    intro q c hq; rcases hSp q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · right; right; right; right; right; intro mx hmx; exact hF mx ((hPerm mx).2 hmx)
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H ext ed td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nIdx params tmpArgs
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tmpIdxs uIdxs bU uVec vVec xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr
            (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
             cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 112#64) resLvl ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
             cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
             cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 208#64) nPInit ⋆
             array64 (st + 1584#64) seenCtors ⋆ region (st + 4952#64) (stCap - 4952) ⋆
               Eq mF_actual))))) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H ext ed td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nIdx params tmpArgs
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tmpIdxs uIdxs bU uVec vVec xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr
              (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
               cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
                 cell64 (st + 112#64) resLvl ⋆
               cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
               cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
               cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 208#64) nPInit ⋆
               array64 (st + 1584#64) seenCtors ⋆ region (st + 4952#64) (stCap - 4952) ⋆
                 Eq mF_actual))))) m := by
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm :
      ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
          nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
            tmpErr ⋆
        v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
        v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
          vVec xs rulesArr stRaw ⋆
        region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) ⋆
       (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
         ed.mem (H, ext) envRaw)) m)
    have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, (hPerm m1).1 hm1, hm2⟩
    unfold v2IndTcSliceMem; fperm h1
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLc, hInv', hSp', hFr', hm'⟩

/-- Inverse helper converting `v2IndTcPre` on `v2RecFullExtraMem` back into `v2AiStateInv`. -/
private theorem v2_ai_tcPre_recFull_to_state
    {rt pool envRaw st stRaw hooks lparams nparams indType indName origTy
      ctors nctors levels indConst resLvl elimLvl recNm lh ln ngPfx ngIdx nPInit nIdx nIdxInit
      mMaj mC nMin nAdd tmpFv : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr
      lctxN : List (BitVec 64)}
    {stCap : Nat} {H0 H : LkHeapMap} {ext0 ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {R0 : Bag}
    {mF_actual m : Mem 64}
    (hextSt : ext st = some stCap)
    (hpL : params.length = 16) (hiL : indices.length = 16) (hmL : minors.length = 64)
    (haL : added.length = 68) (hsL : seenCtors.length = 64) (htaL : tmpArgs.length = 32)
    (htiL : tmpIdxs.length = 16) (huiL : uIdxs.length = 16) (hbL : bU.length = 64)
    (huL : uVec.length = 64) (hvL : vVec.length = 64) (hxL : xs.length = 32)
    (hrL : rulesArr.length = 64)
    (hnMin : nMin.toNat ≤ 64) (hnIdx : nIdxInit.toNat ≤ 16)
    (hnP : nPInit.toNat ≤ 16) (hnAdd : nAdd.toNat ≤ 68)
    (hAddedLive : ∀ k (_hk : k < nAdd.toNat) (hkl : k < added.length),
      ∃ nm, LiveNameIn H (added[k]'hkl) nm ∧
        HeapReach H (rcSupp (bagAdd (v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj
          recNm elimLvl resLvl indConst levels lh ngPfx) R0)) (added[k]'hkl))
    (hle0 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hKeep0 : ∀ q c, (q = stRaw ∨ q = envRaw ∨ q ∈ mF_actual) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext q = some c)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nMin.toNat minors)
        (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
          (bagAdd (v2BagOfArrPrefix nPInit.toNat params)
            (bagAdd (v2BagOfOptPtr mC) (bagAdd (v2BagOfOptPtr mMaj)
              (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
                (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
                  (bagAdd (v2BagOfOptPtr levels) R0)))))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nIdx params tmpArgs
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tmpIdxs uIdxs bU uVec vVec xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr
            (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
             cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 112#64) resLvl ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
             cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
             cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 208#64) nPInit ⋆
             array64 (st + 1584#64) seenCtors ⋆ region (st + 4952#64) (stCap - 4952) ⋆
               Eq mF_actual)))) m) :
    v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec tmpErr
      lh ln ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv
      params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr lctxN
      H ext ed td m := by
  have hPerm : ∀ mx, (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName
      origTy ctors nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE
      isRec tmpErr ⋆
    v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
    v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
      vVec xs rulesArr stRaw ⋆
    region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) mx ↔
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nIdx params tmpArgs
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors tmpIdxs uIdxs bU uVec vVec xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr
            (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
             cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 112#64) resLvl ⋆
             cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
             cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
             cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 208#64) nPInit ⋆
             array64 (st + 1584#64) seenCtors ⋆ region (st + 4952#64) (stCap - 4952) ⋆
               Eq mF_actual)))) mx := by
    intro mx
    unfold v2IndStHdrMem v2IndStCtxMem v2IndStArrsMem v2IndTcOuterMem v2IndPosExtraMem
      v2RecBuildExtraMem v2RecFullExtraMem
    constructor <;> (intro h; fperm h)
  rcases hPre with ⟨_, _, _, hEnv, hTc, hAr, hNg, hLc, hInv, hSp, _, hm⟩
  have hInv' : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2IndStBag minors indices params
      nMin nIdxInit nPInit mC mMaj recNm elimLvl resLvl indConst levels lh ngPfx) R0))) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nMin.toNat minors)
          (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
            (bagAdd (v2BagOfArrPrefix nPInit.toNat params)
              (bagAdd (v2BagOfOptPtr mC) (bagAdd (v2BagOfOptPtr mMaj)
                (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
                  (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
                    (bagAdd (v2BagOfOptPtr levels) R0))))))))))))) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2IndStBag minors indices params nMin nIdxInit
          nPInit mC mMaj recNm elimLvl resLvl indConst levels lh ngPfx) R0)) := by
      funext q; simp only [v2IndStBag, bagAdd]; omega
    exact hEq ▸ hInv
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
          nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
            tmpErr ⋆
        v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
        v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
          vVec xs rulesArr stRaw ⋆
        region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) := by
    intro q c hq; rcases hSp q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · right; right; right; right; right; intro mx hmx; exact hF mx ((hPerm mx).1 (by fperm hmx))
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec tmpErr
           ⋆
       v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
       v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
         vVec xs rulesArr stRaw ⋆
       region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) m := by
    unfold v2IndTcSliceMem at hm
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm :
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr _ ⋆
       (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
         ed.mem (H, ext) envRaw)) m)
    have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, (hPerm m1).2 hm1, hm2⟩
    fperm h1
  exact ⟨hextSt, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
    hnMin, hnIdx, hnP, hnAdd, hAddedLive, hle0, hKeep0, hEnv, hTc, hAr, hNg, hLc, hInv', hSp', hm'⟩

/-! ## 2. Phases 4–6 (`declare_ind_ctors`, `declare_rec`, `check_rec` → `v2_ai_finish_wp`) -/

private theorem v2_ai_extFramed_arr64_upd {ext : AllocMap} {a : BitVec 64}
    {xs1 xs2 : List (BitVec 64)} {F : Mem 64 → Prop} (hl : xs1.length = xs2.length)
    (h : LkExtFramed ext (array64 a xs1 ⋆ F)) : LkExtFramed ext (array64 a xs2 ⋆ F) := by
  induction xs1 generalizing a xs2 F with
  | nil =>
    cases xs2 with
    | nil => exact h
    | cons _ _ => simp at hl
  | cons x1 tl1 ih =>
    cases xs2 with
    | nil => simp at hl
    | cons x2 tl2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [array64_cons] at h ⊢
      have h1 : LkExtFramed ext (cell64 a x1 ⋆ (array64 (a + 8#64) tl1 ⋆ F)) :=
        fun q c hq mx hmx => h q c hq mx (by fperm hmx)
      have h2 := v2_extFramed_cell64_upd (v2 := x2) h1
      have h3 : LkExtFramed ext (array64 (a + 8#64) tl1 ⋆ (cell64 a x2 ⋆ F)) :=
        fun q c hq mx hmx => h2 q c hq mx (by fperm hmx)
      have h4 := ih hl h3
      exact fun q c hq mx hmx => h4 q c hq mx (by fperm hmx)

private theorem v2_ai_phase4_step {Γ : Env} {Q : Post [i32]}
    {rt pool envRaw st stRaw hooks lparams nparams indType indName origTy ctors nctors levels
      indConst resLvl elimLvl recNm lh1 ln1 ngPfx ng3 nPInit1 nIdx1 tmpFv1 : BitVec 64}
    {isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3 : BitVec 32}
    {params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
      lctxN1 : List (BitVec 64)}
    {stCap : Nat} {H0 H4 : LkHeapMap} {ext0 ext4 : AllocMap}
    {ed4 : LkDecodeEnvData} {td4 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indNm : LkName} {origTyE : LkExpr}
    {ctorList : List LkConstructor} {mF_actual m4 : Mem 64}
    (hDeclInd : Γ.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc)
    (hrtNe : rt ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nIdx1.toNat ≤ 16)
    (hncEq : nctors.toNat = ctorList.length) (hncLe : ctorList.length ≤ 64)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hOrig0 : LiveExprIn H0 origTy origTyE) (hOrigR0 : HeapReach H0 (rcSupp R0) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hSeen4 : ∀ k (_hk : k < nctors.toNat) (hkl : k < seen3.length),
      ∃ nm, LiveNameIn H4 (seen3[k]'hkl) nm ∧
        HeapReach H4 (rcSupp (bagAdd (v2IndStBag minors0 indices0 params1 0#64 0#64 nPInit1
          0#64 0#64 recNm elimLvl resLvl indConst levels lh1 ngPfx) R0)) (seen3[k]'hkl))
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hSt4 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3
      lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv1
      params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H4 ext4 ed4 td4 m4)
    (hPost : ∀ (rc4 : BitVec 32) (nAdd4 : BitVec 64) (added4 : List (BitVec 64))
      (H5 : LkHeapMap) (ext5 : AllocMap) (ed5 : LkDecodeEnvData) (m5 : Mem 64),
      let Rbase := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
        (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
          (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
            (bagAdd (v2BagOfOptPtr levels) R0))))))
      nAdd4.toNat ≤ 1 + ctorList.length →
      LkHeapLeOn (HeapReach H4 (rcSupp Rbase)) H4 H5 →
      (∀ k (_hk : k < nAdd4.toNat) (hkl : k < added4.length),
        ∃ nm, LiveNameIn H5 (added4[k]'hkl) nm ∧ HeapReach H5 (rcSupp Rbase) (added4[k]'hkl)) →
      v2AiStateInv rt pool envRaw st stRaw hooks
        lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
        levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3
        lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 nAdd4 tmpFv1
        params1 indices0 minors0 added4 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
        H5 ext5 ed5 td4 m5 →
      Q (rc4, ()) m5) :
    Γ "lk_v2_ind_declare_ind_ctors" [i64] [i32] (st, ()) m4 Q (fun _ _ _ _ => False) := by
  let Rpre := bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
    (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
      (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
        (bagAdd (v2BagOfOptPtr levels) R0)))))
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) Rpre
  rcases hSt4 with ⟨hextSt4, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
    _, _, hnP, _, _, hle04, hKeep04, hEnv4, hTc4, hAr4, hNg4, hLc4, hInv4, hSp4, hm4⟩
  let stBag4 := v2IndStBag minors0 indices0 params1 0#64 0#64 nPInit1 0#64 0#64 recNm elimLvl
    resLvl indConst levels lh1 ngPfx
  let R_di := bagAdd td4.bag (bagAdd stBag4 R0)
  let F_di_outer := cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
    cell64 (st + 56#64) indType ⋆ cell64 (st + 96#64) levels ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 112#64) resLvl ⋆
    cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 128#64) recNm ⋆
    cell (t := i32) (st + 136#64) isNz1 ⋆ cell (t := i32) (st + 164#64) te3 ⋆
    sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng3 ⋆
    cell64 (st + 208#64) nPInit1 ⋆ cell64 (st + 224#64) 0#64 ⋆
    cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆
    cell64 (st + 248#64) 0#64 ⋆ cell64 (st + 264#64) tmpFv1 ⋆
    array64 (st + 272#64) params1 ⋆ array64 (st + 400#64) indices0 ⋆
    array64 (st + 528#64) minors0 ⋆ array64 (st + 2096#64) ta3 ⋆
    array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
    array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
    array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
    array64 (st + 4400#64) rulesArr0 ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
  let F_di := F_di_outer ⋆ td4.mem (H4, ext4) stRaw rt pool envRaw
  have hStMemPerm : ∀ (nA : BitVec 64) (addL : List (BitVec 64)) (mx : Mem 64),
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1
         isRec1 te3 ⋆
       v2IndStCtxMem st lh1 ln1 pool ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 nA tmpFv1 ⋆
       v2IndStArrsMem st params1 indices0 minors0 addL seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0
         rulesArr0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) mx ↔
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 nIdx1 nA addL seen3 F_di_outer mx := by
    intro nA addL mx
    unfold v2IndStHdrMem v2IndStCtxMem v2IndStArrsMem v2DiSliceMem
    dsimp only [F_di_outer]; constructor <;> (intro h; fperm h)
  have hInvDi : v2HeapInv H4 (bagAdd ed4.bag R_di) := by
    have hEq : bagAdd td4.bag (bagAdd ed4.bag (bagAdd stBag4 R0)) = bagAdd ed4.bag R_di := by
      funext q; simp only [R_di, bagAdd]; omega
    exact hEq ▸ hInv4
  have hFrDi : v2EnvExtSplit ext4 envRaw ed4
      (v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 nIdx1 0#64 added0 seen3 F_di) :=
    v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit hSp4) fun _ hq mx hmx => by
      have h1 : (v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
          isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 nIdx1 0#64 added0 seen3 F_di_outer ⋆
          td4.mem (H4, ext4) stRaw rt pool envRaw) mx := by
        unfold v2DiSliceMem at hmx ⊢; dsimp only [F_di] at hmx; fperm hmx
      obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h1
      exact hq mx (sep_iff.mpr ⟨m1, m2, hu, hd, (hStMemPerm 0#64 added0 m1).2 hm1, hm2⟩)
  have hmDi : (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext4 ⋆ ed4.mem (H4, ext4) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 nIdx1 0#64 added0 seen3 F_di) m4 := by
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by fperm hm4 :
      ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
          nctors levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1
          isRec1 te3 ⋆
        v2IndStCtxMem st lh1 ln1 pool ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv1 ⋆
        v2IndStArrsMem st params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0
          rulesArr0 stRaw ⋆
        region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) ⋆
       (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext4 ⋆ td4.mem (H4, ext4) stRaw rt pool envRaw ⋆
        ed4.mem (H4, ext4) envRaw)) m4)
    have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, (hStMemPerm 0#64 added0 m1).1 hm1, hm2⟩
    unfold v2DiSliceMem at h1 ⊢; dsimp only [F_di]; fperm h1
  have hRbaseLe : ∀ q, Rbase q ≤ R_di q := fun q => by
    simp only [Rbase, Rpre, R_di, stBag4, v2IndStBag, bagAdd]; omega
  have hR0ToBase : ∀ q, rcSupp R0 q → rcSupp Rbase q := fun q hq => by
    simp only [rcSupp, Rbase, Rpre, bagAdd] at hq ⊢; omega
  have hR0ToDi : ∀ q, rcSupp R0 q → rcSupp R_di q := fun q hq => by
    simp only [rcSupp, R_di, bagAdd] at hq ⊢; omega
  apply hDeclInd
  refine ⟨rt, pool, envRaw, lparams, nparams, indName, origTy, ctors, nctors,
    isImp1, isK1, hasPrj1, hasEta1, hasLE1, isRec1, nIdx1, 0#64, added0, seen3,
    H4, ext4, R_di, Rbase, ed4, lps, indNm, origTyE, ctorList, F_di,
    hrtNe, haL, hsL, hnpLe, hniLe, hncEq, by omega, by simp; omega, hRbaseLe, hArAll,
    (fun k hk _ => by simp at hk),
    (fun k hk hkl => by
      obtain ⟨nm, hL, hR⟩ := hSeen4 k hk hkl
      exact ⟨nm, hL, heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, R_di, stBag4, bagAdd] at hq ⊢; omega) hR⟩),
    liveLpsIn_mono_on hle04 v2Step hLpsR0 hLps0,
    heapReach_mono_roots hR0ToDi (v2RMono hle04 hLpsR0),
    liveNameIn_mono_on hle04 v2Step hIndNmR0 hIndNm0,
    heapReach_mono_roots hR0ToBase (v2RMono hle04 hIndNmR0),
    liveExprIn_mono_on hle04 v2Step hOrigR0 hOrig0,
    heapReach_mono_roots hR0ToDi (v2RMono hle04 hOrigR0),
    lkListRealizes_monoOn hle04.to_lkHeapMonoOn v2Step
      (fun _ _ hR h => by
        rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
        have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
        have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
        exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle04.to_lkHeapMonoOn hR hc,
          liveNameIn_mono_on hle04 v2Step (TwoZoneReach.step hR h1) hnm,
          liveExprIn_mono_on hle04 v2Step (TwoZoneReach.step hR h2) hty⟩)
      hCtorsR0 hCtors0,
    heapReach_mono_roots hR0ToBase (v2RMono hle04 hCtorsR0),
    hEnv4, hAr4, hInvDi, hFrDi, hmDi,
    fun rc4 nAdd4 added4 H5 ext5 ed5 m5 hadd4L hnAdd4Le hle45 hKeep45 hExtNew45 hAdd5Src
      hEnv5 hAr5 hInv5 _ hm5 => ?_⟩
  have hKeepTd45 : ∀ q c, (∀ mT, td4.mem (H4, ext4) stRaw rt pool envRaw mT → q ∈ mT) →
      ext4 q = some c → ext5 q = some c := fun q c hq heq =>
    hKeep45 q c (Or.inr fun mX hmX => by
      obtain ⟨_, h1⟩ : ∃ R, (td4.mem (H4, ext4) stRaw rt pool envRaw ⋆ R) mX := by
        unfold v2DiSliceMem at hmX; dsimp only [F_di] at hmX; exact ⟨_, by fperm hmX⟩
      exact sep_mem_of_left h1 hq) heq
  have hextSt5 : ext5 st = some stCap :=
    hKeep45 st stCap (Or.inr fun mX hmX => by
      obtain ⟨_, h1⟩ : ∃ R, (cell64 st rt ⋆ R) mX := by
        unfold v2DiSliceMem at hmX; exact ⟨_, by fperm hmX⟩
      exact sep_mem_of_left h1 fun _ => cell64_mem_base) hextSt4
  have hKeep05 : ∀ q c, (q = stRaw ∨ q = envRaw ∨ q ∈ mF_actual) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
      ext0 q = some c → ext5 q = some c := fun q c hq hbd heq0 => by
    rcases hq with rfl | rfl | hq
    · exact hKeepTd45 q c (fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact sep_mem_of_left (by fperm hT : (cell64 q rt ⋆ _) _) fun _ => cell64_mem_base)
        (hKeep04 q c (Or.inl rfl) hbd heq0)
    · exact hKeep45 q c (Or.inl rfl) (hKeep04 q c (Or.inr (Or.inl rfl)) hbd heq0)
    · exact hKeep45 q c (Or.inr fun mX hmX => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mF_actual ⋆ R) mX := by
          unfold v2DiSliceMem at hmX; dsimp only [F_di, F_di_outer] at hmX; exact ⟨_, by fperm hmX⟩
        exact sep_mem_of_left h1 fun _ h => h ▸ hq) (hKeep04 q c (Or.inr (Or.inr hq)) hbd heq0)
  have hle45_base : LkHeapLeOn (HeapReach H4 (rcSupp Rbase)) H4 H5 :=
    hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp] at hq ⊢; have := hRbaseLe q; omega) hp
  have hle05 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H5 :=
    lkHeapLeOn_reach_trans hle04 (hle45.anti fun p hp => heapReach_mono_roots hR0ToDi hp)
  have hTc5 : sfSafeTcInv (H5, ext5) stRaw envRaw td4 :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => False) hTc4
      (lkDecodePreservesOn_of_heapLeOn
        (hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, R_di, bagAdd] at hq ⊢; omega) hp)
        fun _ _ h => False.elim h)
  have hLc5 : LiveLctxChainMemSafe H5 lctxN1 lh1 :=
    v2_ct_lctx_mono_bag (R := v2BagOfOptPtr lh1)
      (hle45.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, R_di, stBag4, v2IndStBag, bagAdd] at hq ⊢; omega) hp)
      (fun _ => Nat.le_refl _) hLc4
  have hInv5' : v2HeapInv H5 (bagAdd td4.bag (bagAdd ed5.bag (bagAdd stBag4 R0))) := by
    have hEq : bagAdd ed5.bag R_di = bagAdd td4.bag (bagAdd ed5.bag (bagAdd stBag4 R0)) := by
      funext q; simp only [R_di, bagAdd]; omega
    exact hEq ▸ hInv5
  have hSp5 : v2ExtFramedSplit ext5 0#64 stRaw envRaw ed5 td4
      ((v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
          nctors levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1
          isRec1 te3 ⋆
        v2IndStCtxMem st lh1 ln1 pool ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 nAdd4 tmpFv1 ⋆
        v2IndStArrsMem st params1 indices0 minors0 added4 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0
          rulesArr0 stRaw ⋆
        region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) := by
    have hSp5_0 := v2_split_of_env_add hSp4 hExtNew45
    intro q c hq; rcases hSp5_0 q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · right; right; right; right; right; intro mx hmx
      let RestDi := v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName
        origTy ctors nctors levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1
        hasLE1 isRec1 te3 ⋆
        sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng3 ⋆
        cell64 (st + 208#64) nPInit1 ⋆ cell64 (st + 216#64) nIdx1 ⋆ cell64 (st + 224#64) 0#64 ⋆
        cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
        cell64 (st + 264#64) tmpFv1 ⋆ array64 (st + 272#64) params1 ⋆
        array64 (st + 400#64) indices0 ⋆ array64 (st + 528#64) minors0 ⋆
        array64 (st + 1584#64) seen3 ⋆ array64 (st + 2096#64) ta3 ⋆
        array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
        array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
        array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
        array64 (st + 4400#64) rulesArr0 ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
      have hA : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
          (cell64 (st + 256#64) 0#64 ⋆ (array64 (st + 1040#64) added0 ⋆ RestDi)) := by
        intro q' c' hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
        split at hq'
        · subst_vars; exact hF m1 (by
            unfold v2IndStCtxMem v2IndStArrsMem; dsimp only [RestDi] at hm1; fperm hm1)
        · cases hq'
      have hB := v2_extFramed_cell64_upd (v2 := nAdd4) hA
      have hC : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
          (array64 (st + 1040#64) added0 ⋆ (cell64 (st + 256#64) nAdd4 ⋆ RestDi)) :=
        fun q' c' hq' m1 hm1 => hB q' c' hq' m1 (by fperm hm1)
      have hD := v2_ai_extFramed_arr64_upd (xs2 := added4) (by omega) hC
      exact hD q 1 (by simp only [AllocMap.insert, ↓reduceIte]) mx
        (by unfold v2IndStCtxMem v2IndStArrsMem at hmx; dsimp only [RestDi]; fperm hmx)
  have hm5' : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
      td4.mem (H5, ext5) stRaw rt pool envRaw ⋆ ed5.mem (H5, ext5) envRaw ⋆
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1
         isRec1 te3 ⋆
       v2IndStCtxMem st lh1 ln1 pool ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 nAdd4 tmpFv1 ⋆
       v2IndStArrsMem st params1 indices0 minors0 added4 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0
         rulesArr0 stRaw ⋆
       region (st + 4952#64) (stCap - 4952)) ⋆ Eq mF_actual) m5 := by
    have h1 := sep_mono (fun _ => v2_tc_mem_mono_ext (HA := H4) (HB := H5) (extA := ext4)
      (extB := ext5) hKeepTd45)
      (by unfold v2DiSliceMem at hm5; dsimp only [F_di] at hm5; fperm hm5 :
        (td4.mem (H4, ext4) stRaw rt pool envRaw ⋆ _) m5)
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp (by
      unfold v2DiSliceMem; fperm h1 :
      (v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
         isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 nIdx1 nAdd4 added4 seen3 F_di_outer ⋆
       (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext5 ⋆
        td4.mem (H5, ext5) stRaw rt pool envRaw ⋆ ed5.mem (H5, ext5) envRaw)) m5)
    have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, (hStMemPerm nAdd4 added4 m1).2 hm1, hm2⟩
    fperm h2
  have hAdded5 : ∀ k (_hk : k < nAdd4.toNat) (hkl : k < added4.length),
      ∃ nm, LiveNameIn H5 (added4[k]'hkl) nm ∧ HeapReach H5 (rcSupp (bagAdd stBag4 R0))
        (added4[k]'hkl) := by
    intro k hk hkl; obtain ⟨nm, hL, hR⟩ := hAdd5Src k hk hkl
    exact ⟨nm, hL, heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, Rbase, Rpre, stBag4, v2IndStBag, bagAdd] at hq ⊢; omega)
      hR⟩
  have hSt5 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3
      lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 nAdd4 tmpFv1
      params1 indices0 minors0 added4 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H5 ext5 ed5 td4 m5 :=
    ⟨hextSt5, hpL, hiL, hmL, hadd4L, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
     by simp, by simp, hnP, by simp at hnAdd4Le; omega, hAdded5, hle05, hKeep05,
     hEnv5, hTc5, hAr5, hNg4, hLc5, hInv5', hSp5, hm5'⟩
  exact hPost rc4 nAdd4 added4 H5 ext5 ed5 m5 (by simp at hnAdd4Le; omega) hle45_base hAdd5Src hSt5

private theorem v2_ai_phase5_step {Γ : Env} {Q : Post [i32]}
    {rt pool envRaw st stRaw hooks lparams nparams indType indName origTy ctors nctors levels
      indConst resLvl elimLvl recNm lh1 ln1 ngPfx ng3 nPInit1 nIdx1 nAdd4 tmpFv1 : BitVec 64}
    {isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3 : BitVec 32}
    {params1 indices0 minors0 added4 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
      lctxN1 : List (BitVec 64)}
    {stCap : Nat} {H0 H4 H5 : LkHeapMap} {ext0 ext5 : AllocMap}
    {ed5 : LkDecodeEnvData} {td4 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indNm recNmV pfxNm : LkName} {origTyE indConstE : LkExpr}
    {lvlUs : List LkLevel} {elimLvlV : LkLevel} {ctorList : List LkConstructor}
    {mF_actual m5 : Mem 64}
    (hDeclRec : Γ.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool))
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nIdx1.toNat ≤ 16) (hncLe : ctorList.length ≤ 64)
    (hng3Le : ng3.toNat ≤ 2000032) (hnAdd4Le : nAdd4.toNat ≤ 1 + ctorList.length)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hOrig0 : LiveExprIn H0 origTy origTyE) (hOrigR0 : HeapReach H0 (rcSupp R0) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hIndC4 : LiveExprIn H4 indConst indConstE)
    (hIndCR4 : HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
      nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
          (bagAdd (v2BagOfOptPtr levels) R0)))))))) indConst)
    (hRecNm4 : LiveNameIn H4 recNm recNmV)
    (hRecNmR4 : HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
      nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
          (bagAdd (v2BagOfOptPtr levels) R0)))))))) recNm)
    (hLvls4 : LiveLevelsIn H4 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR4 : HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
      nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
          (bagAdd (v2BagOfOptPtr levels) R0)))))))) levels)
    (hElim4 : LiveLevelIn H4 elimLvl elimLvlV) (hElimDb : elimLvlV.DepthBounded)
    (hElimR4 : HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
      nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
          (bagAdd (v2BagOfOptPtr levels) R0)))))))) elimLvl)
    (hPfx4 : LiveNameIn H4 ngPfx pfxNm)
    (hPar4 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params1.length),
      ∃ fid, LiveExprIn H4 (params1[k]'hkl) (.fvar fid) ∧
        HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat
          params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
            (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
              (bagAdd (v2BagOfOptPtr levels) R0)))))))) (params1[k]'hkl))
    (hle45 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfOptPtr resLvl)
          (bagAdd (v2BagOfOptPtr indConst) (bagAdd (v2BagOfOptPtr levels) R0))))))))) H4 H5)
    (hAdd5Src : ∀ k (_hk : k < nAdd4.toNat) (hkl : k < added4.length),
      ∃ nm, LiveNameIn H5 (added4[k]'hkl) nm ∧
        HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat
          params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
            (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
              (bagAdd (v2BagOfOptPtr levels) R0)))))))) (added4[k]'hkl))
    (hSt5 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3
      lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 nAdd4 tmpFv1
      params1 indices0 minors0 added4 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H5 ext5 ed5 td4 m5)
    (hPost : ∀ (rc5 te5 : BitVec 32)
      (lh5 ln5 ng5 nIdxInit5 mMaj5 mC5 nMin5 nAdd5 tmpFv5 : BitVec 64)
      (indices5 minors5 added5 ta5 ti5 ui5 bu5 uv5 vv5 xs5 rulesArr5 lctxN5 : List (BitVec 64))
      (H6 : LkHeapMap) (ext6 : AllocMap) (ed6 : LkDecodeEnvData) (td6 : LkDecodeTcStateData)
      (m6 : Mem 64),
      let Rbase := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
        (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
          (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
            (bagAdd (v2BagOfOptPtr levels) R0))))))
      ng5.toNat ≤ ng3.toNat + 2600000 →
      (rc5 = 0#32 →
        LkHeapLeOn (HeapReach H5 (rcSupp Rbase)) H5 H6 ∧
        (∃ mCFid, LiveExprIn H6 mC5 (.fvar mCFid) ∧
          HeapReach H6 (rcSupp (bagAdd (v2IndStBag minors5 indices5 params1 nMin5 nIdxInit5
            nPInit1 mC5 mMaj5 recNm elimLvl resLvl indConst levels lh5 ngPfx) R0)) mC5) ∧
        (∀ k (_hk : k < nMin5.toNat) (hkl : k < minors5.length),
          ∃ fid, LiveExprIn H6 (minors5[k]'hkl) (.fvar fid) ∧
            HeapReach H6 (rcSupp (bagAdd (v2IndStBag minors5 indices5 params1 nMin5 nIdxInit5
              nPInit1 mC5 mMaj5 recNm elimLvl resLvl indConst levels lh5 ngPfx) R0))
              (minors5[k]'hkl))) →
      v2AiStateInv rt pool envRaw st stRaw hooks
        lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
        levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te5
        lh5 ln5 ngPfx ng5 nPInit1 nIdx1 nIdxInit5 mMaj5 mC5 nMin5 nAdd5 tmpFv5
        params1 indices5 minors5 added5 seen3 ta5 ti5 ui5 bu5 uv5 vv5 xs5 rulesArr5 lctxN5
        H6 ext6 ed6 td6 m6 →
      Q (rc5, ()) m6) :
    Γ "lk_v2_ind_declare_rec" [i64] [i32] (st, ()) m5 Q (fun _ _ _ _ => False) := by
  let Rpre := bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
    (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
      (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
        (bagAdd (v2BagOfOptPtr levels) R0)))))
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) Rpre
  have hPre5 := v2_ai_state_to_tcPre_recFull hrtNe hcap4952 hstFit hSt5
  have hPre5' : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te3 H5 ext5 ed5 td4 lctxN1 Rbase
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nIdx1 params1 ta3
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK1 hasLE1 0#64 0#64 nAdd4
            indices0 added4 rulesArr0
            (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
             cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 112#64) resLvl ⋆ cell (t := i32) (st + 136#64) isNz1 ⋆
             cell (t := i32) (st + 140#64) isImp1 ⋆ cell (t := i32) (st + 148#64) hasPrj1 ⋆
             cell (t := i32) (st + 152#64) hasEta1 ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
             cell64 (st + 208#64) nPInit1 ⋆ array64 (st + 1584#64) seen3 ⋆
             region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual)))) m5 :=
    v2_pos_tcPre_rebag (fun q => by
      simp [Rbase, Rpre, bagAdd, v2BagOfArrPrefix, v2BagOfOptPtr, bagEmpty]) hPre5
  have hle05 := hSt5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR0ToBase : ∀ q, rcSupp R0 q → rcSupp Rbase q := fun q hq => by
    simp only [rcSupp, Rbase, Rpre, bagAdd] at hq ⊢; omega
  apply hDeclRec
  refine ⟨envRaw, stRaw, lh1, ln1, nparams, indName, indConst, ngPfx, ng3, nIdx1,
    levels, recNm, tmpFv1, lparams, origTy, ctors, elimLvl, nAdd4, te3, isK1, hasLE1,
    params1, ta3, minors0, ti0, ui0, bu0, uv0, vv0, xs0, indices0, added4, rulesArr0,
    lctxN1, H5, ext5, ed5, td4, Rpre, indNm, recNmV, pfxNm, indConstE, origTyE,
    elimLvlV, lps, lvlUs, ctorList,
    cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
    cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 112#64) resLvl ⋆ cell (t := i32) (st + 136#64) isNz1 ⋆
    cell (t := i32) (st + 140#64) isImp1 ⋆ cell (t := i32) (st + 148#64) hasPrj1 ⋆
    cell (t := i32) (st + 152#64) hasEta1 ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
    cell64 (st + 208#64) nPInit1 ⋆ array64 (st + 1584#64) seen3 ⋆
    region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual,
    by bv_omega, by bv_omega, by bv_omega, hnpLe, hniLe, hncLe, by omega,
    hSt5.2.1, hSt5.2.2.2.2.2.2.1, hSt5.2.2.2.1, hSt5.2.2.2.2.2.2.2.1,
    hSt5.2.2.2.2.2.2.2.2.1, hSt5.2.2.2.2.2.2.2.2.2.1, hSt5.2.2.2.2.2.2.2.2.2.2.1,
    hSt5.2.2.2.2.2.2.2.2.2.2.2.1, hSt5.2.2.2.2.2.2.2.2.2.2.2.2.1, hSt5.2.2.1,
    hSt5.2.2.2.2.1, hSt5.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by omega, hArAll,
    liveLpsIn_mono_on hle05 v2Step hLpsR0 hLps0,
    heapReach_mono_roots hR0ToBase (v2RMono hle05 hLpsR0),
    liveExprIn_mono_on hle05 v2Step hOrigR0 hOrig0,
    heapReach_mono_roots hR0ToBase (v2RMono hle05 hOrigR0),
    lkListRealizes_monoOn hle05.to_lkHeapMonoOn v2Step
      (fun _ _ hR h => by
        rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
        have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
        have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
        exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle05.to_lkHeapMonoOn hR hc,
          liveNameIn_mono_on hle05 v2Step (TwoZoneReach.step hR h1) hnm,
          liveExprIn_mono_on hle05 v2Step (TwoZoneReach.step hR h2) hty⟩)
      hCtorsR0 hCtors0,
    heapReach_mono_roots hR0ToBase (v2RMono hle05 hCtorsR0),
    liveNameIn_mono_on hle05 v2Step hIndNmR0 hIndNm0,
    heapReach_mono_roots hR0ToBase (v2RMono hle05 hIndNmR0),
    liveExprIn_mono_on hle45 v2Step hIndCR4 hIndC4, v2RMono hle45 hIndCR4,
    liveNameIn_mono_on hle45 v2Step hRecNmR4 hRecNm4, v2RMono hle45 hRecNmR4,
    liveLevelsIn_mono_on hle45 v2Step hLvlsR4 hLvls4, hLvlDb, v2RMono hle45 hLvlsR4,
    liveLevelIn_mono_on hle45 v2Step hElimR4 hElim4, hElimDb, v2RMono hle45 hElimR4,
    liveNameIn_mono_on hle45 v2Step
      (TwoZoneReach.root (by
        have hne : ngPfx ≠ 0#64 := by
          cases pfxNm with
          | anonymous => rw [hPfx4]; decide
          | str _ _ => rcases hPfx4 with ⟨_, _, hc, _⟩; exact hc.1
          | num _ _ => rcases hPfx4 with ⟨_, _, hc, _⟩; exact hc.1
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega))
      hPfx4,
    (fun k hk hkl => by
      obtain ⟨fid, hL, hR⟩ := hPar4 k hk hkl
      exact ⟨fid, liveExprIn_mono_on hle45 v2Step hR hL, v2RMono hle45 hR⟩),
    hAdd5Src, hPre5',
    fun rc5 te5 lh5 ln5 ng5 mC5 nMin5 tmpFv5 nIdxInit5 mMaj5 nAdd5
      ta5 minors5 ti5 ui5 bu5 uv5 vv5 xs5 indices5 added5 rulesArr5 lctxN5
      H6 ext6 ed6 td6 m6 hta5 hmin5 hti5 hui5 hbu5 huv5 hvv5 hxs5 hidx5 hadd5 hrul5
      hnIdx5 hnMin5 hnAdd5 hng5Le hle56 hKeep56 hAdded6 hOk6 hTc6 => ?_⟩
  have hStInOuter : ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te3
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nIdx1 params1 ta3
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK1 hasLE1 0#64 0#64 nAdd4
            indices0 added4 rulesArr0
            (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
             cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 112#64) resLvl ⋆ cell (t := i32) (st + 136#64) isNz1 ⋆
             cell (t := i32) (st + 140#64) isImp1 ⋆ cell (t := i32) (st + 148#64) hasPrj1 ⋆
             cell (t := i32) (st + 152#64) hasEta1 ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
             cell64 (st + 208#64) nPInit1 ⋆ array64 (st + 1584#64) seen3 ⋆
             region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual)))) mX → st ∈ mX :=
    fun mX hmX => by
      obtain ⟨_, h1⟩ : ∃ R, (cell64 st rt ⋆ R) mX := by
        unfold v2IndTcOuterMem at hmX; exact ⟨_, by fperm hmX⟩
      exact sep_mem_of_left h1 fun _ => cell64_mem_base
  have hextSt6 : ext6 st = some stCap :=
    hKeep56 st stCap (Or.inr (Or.inr hStInOuter)) ⟨hstNe, by omega, hstFit⟩ hSt5.1
  have hKeep06 : ∀ q c, (q = stRaw ∨ q = envRaw ∨ q ∈ mF_actual) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
      ext0 q = some c → ext6 q = some c := fun q c hq hbd heq0 => by
    rcases hq with rfl | rfl | hq
    · exact hKeep56 q c (Or.inl rfl) hbd
        (hSt5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q c (Or.inl rfl) hbd heq0)
    · exact hKeep56 q c (Or.inr (Or.inl rfl)) hbd
        (hSt5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q c (Or.inr (Or.inl rfl)) hbd heq0)
    · exact hKeep56 q c (Or.inr (Or.inr fun mX hmX => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mF_actual ⋆ R) mX := by
          unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem at hmX
          exact ⟨_, by fperm hmX⟩
        exact sep_mem_of_left h1 fun _ h => h ▸ hq))
        hbd (hSt5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q c (Or.inr (Or.inr hq)) hbd heq0)
  have hle06 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H6 :=
    lkHeapLeOn_reach_trans hle05
      (hle56.anti fun p hp => heapReach_mono_roots hR0ToBase hp)
  let stBag6 := v2IndStBag minors5 indices5 params1 nMin5 nIdxInit5 nPInit1 mC5 mMaj5
    recNm elimLvl resLvl indConst levels lh5 ngPfx
  have hR6ToStBag : ∀ q, rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin5.toNat minors5)
      (bagAdd (v2BagOfArrPrefix nIdxInit5.toNat indices5)
        (bagAdd (v2BagOfOptPtr mC5) (v2BagOfOptPtr mMaj5)))) Rbase) q →
      rcSupp (bagAdd stBag6 R0) q := fun q hq => by
    simp only [rcSupp, Rbase, Rpre, stBag6, v2IndStBag, bagAdd] at hq ⊢; omega
  have hAdded6' : ∀ k (_hk : k < nAdd5.toNat) (hkl : k < added5.length),
      ∃ nm, LiveNameIn H6 (added5[k]'hkl) nm ∧ HeapReach H6 (rcSupp (bagAdd stBag6 R0))
        (added5[k]'hkl) := by
    intro k hk hkl; obtain ⟨nm, hL, hR⟩ := hAdded6 k hk hkl
    exact ⟨nm, hL, heapReach_mono_roots hR6ToStBag hR⟩
  have hTc6' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
    (bagAdd (v2BagOfArrPrefix nMin5.toNat minors5)
      (bagAdd (v2BagOfArrPrefix nIdxInit5.toNat indices5)
        (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
          (bagAdd (v2BagOfOptPtr mC5) (bagAdd (v2BagOfOptPtr mMaj5)
            (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
              (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
                (bagAdd (v2BagOfOptPtr levels) R0)))))))))))
    (fun q => by simp only [Rpre, bagAdd]; omega) hTc6
  have hSt6 := v2_ai_tcPre_recFull_to_state hextSt6
    hSt5.2.1 hidx5 hmin5 hadd5 hSt5.2.2.2.2.2.1 hta5 hti5 hui5 hbu5 huv5 hvv5 hxs5 hrul5
    (by omega) (by omega) hSt5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
    hAdded6' hle06 hKeep06 hTc6'
  exact hPost rc5 te5 lh5 ln5 ng5 nIdxInit5 mMaj5 mC5 nMin5 nAdd5 tmpFv5
    indices5 minors5 added5 ta5 ti5 ui5 bu5 uv5 vv5 xs5 rulesArr5 lctxN5
    H6 ext6 ed6 td6 m6 hng5Le
    (fun h50 => by
      obtain ⟨⟨fid, hmL, hmR⟩, hMin⟩ := hOk6 h50
      exact ⟨hle56, ⟨fid, hmL, heapReach_mono_roots hR6ToStBag hmR⟩,
        fun k hk hkl => by
          obtain ⟨f, hL, hR⟩ := hMin k hk hkl; exact ⟨f, hL, heapReach_mono_roots hR6ToStBag hR⟩⟩)
    hSt6

private theorem v2_ai_phase6_step {Γ : Env} {Q : Post [i32]}
    {rt pool envRaw st stRaw hooks lparams nparams indType indName origTy ctors nctors levels
      indConst resLvl elimLvl recNm lh5 ln5 ngPfx ng3 ng5 nPInit1 nIdx1 nIdxInit5 mMaj5 mC5 nMin5
      nAdd5 tmpFv5 : BitVec 64}
    {isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te5 : BitVec 32}
    {params1 indices5 minors5 added5 seen3 ta5 ti5 ui5 bu5 uv5 vv5 xs5 rulesArr5
      lctxN5 : List (BitVec 64)}
    {stCap : Nat} {H0 H4 H6 : LkHeapMap} {ext0 ext6 : AllocMap}
    {ed6 : LkDecodeEnvData} {td6 : LkDecodeTcStateData} {R0 : Bag}
    {indNm recNmV pfxNm : LkName} {indConstE : LkExpr}
    {lvlUs : List LkLevel} {ctorList : List LkConstructor} {mF_actual m6 : Mem 64}
    (hCheckRec : Γ.Has "lk_v2_ind_check_rec" (lkV2IndCheckRecSpec rt pool))
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nIdx1.toNat ≤ 16) (hncLe : ctorList.length ≤ 64)
    (hng3Le : ng3.toNat ≤ 2000032) (hng5Le : ng5.toNat ≤ ng3.toNat + 2600000)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hIndC4 : LiveExprIn H4 indConst indConstE)
    (hIndCR4 : HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
      nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
          (bagAdd (v2BagOfOptPtr levels) R0)))))))) indConst)
    (hRecNm4 : LiveNameIn H4 recNm recNmV)
    (hRecNmR4 : HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
      nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
          (bagAdd (v2BagOfOptPtr levels) R0)))))))) recNm)
    (hLvls4 : LiveLevelsIn H4 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR4 : HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix
      nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
        (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
          (bagAdd (v2BagOfOptPtr levels) R0)))))))) levels)
    (hPfx4 : LiveNameIn H4 ngPfx pfxNm)
    (hPar4 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params1.length),
      ∃ fid, LiveExprIn H4 (params1[k]'hkl) (.fvar fid) ∧
        HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat
          params1) (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
            (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
              (bagAdd (v2BagOfOptPtr levels) R0)))))))) (params1[k]'hkl))
    (hle46 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx)
      (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1) (bagAdd (v2BagOfOptPtr recNm)
        (bagAdd (v2BagOfOptPtr elimLvl) (bagAdd (v2BagOfOptPtr resLvl)
          (bagAdd (v2BagOfOptPtr indConst) (bagAdd (v2BagOfOptPtr levels) R0))))))))) H4 H6)
    (hmC6 : ∃ mCFid, LiveExprIn H6 mC5 (.fvar mCFid) ∧
      HeapReach H6 (rcSupp (bagAdd (v2IndStBag minors5 indices5 params1 nMin5 nIdxInit5
        nPInit1 mC5 mMaj5 recNm elimLvl resLvl indConst levels lh5 ngPfx) R0)) mC5)
    (hMin6 : ∀ k (_hk : k < nMin5.toNat) (hkl : k < minors5.length),
      ∃ fid, LiveExprIn H6 (minors5[k]'hkl) (.fvar fid) ∧
        HeapReach H6 (rcSupp (bagAdd (v2IndStBag minors5 indices5 params1 nMin5 nIdxInit5
          nPInit1 mC5 mMaj5 recNm elimLvl resLvl indConst levels lh5 ngPfx) R0))
          (minors5[k]'hkl))
    (hSt6 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te5
      lh5 ln5 ngPfx ng5 nPInit1 nIdx1 nIdxInit5 mMaj5 mC5 nMin5 nAdd5 tmpFv5
      params1 indices5 minors5 added5 seen3 ta5 ti5 ui5 bu5 uv5 vv5 xs5 rulesArr5 lctxN5
      H6 ext6 ed6 td6 m6)
    (hPost : ∀ (rc6 te6 : BitVec 32) (ng6 : BitVec 64)
      (ta6 ti6 bu6 : List (BitVec 64)) (H7 : LkHeapMap) (ext7 : AllocMap)
      (td7 : LkDecodeTcStateData) (m7 : Mem 64),
      v2AiStateInv rt pool envRaw st stRaw hooks
        lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
        levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te6
        lh5 ln5 ngPfx ng6 nPInit1 nIdx1 nIdxInit5 mMaj5 mC5 nMin5 nAdd5 tmpFv5
        params1 indices5 minors5 added5 seen3 ta6 ti6 ui5 bu6 uv5 vv5 xs5 rulesArr5 lctxN5
        H7 ext7 ed6 td7 m7 →
      Q (rc6, ()) m7) :
    Γ "lk_v2_ind_check_rec" [i64] [i32] (st, ()) m6 Q (fun _ _ _ _ => False) := by
  let Rpre := bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
    (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
      (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
        (bagAdd (v2BagOfOptPtr levels) R0)))))
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) Rpre
  have hPre6 := v2_ai_state_to_tcPre_recFull hrtNe hcap4952 hstFit hSt6
  let stBag6 := v2IndStBag minors5 indices5 params1 nMin5 nIdxInit5 nPInit1 mC5 mMaj5
    recNm elimLvl resLvl indConst levels lh5 ngPfx
  let R_rest6 := bagAdd (v2BagOfArrPrefix nMin5.toNat minors5)
    (bagAdd (v2BagOfArrPrefix nIdxInit5.toNat indices5)
      (bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
        (bagAdd (v2BagOfOptPtr mC5) (bagAdd (v2BagOfOptPtr mMaj5)
          (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
            (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
              (bagAdd (v2BagOfOptPtr levels) R0)))))))))
  let Rkeep6 := bagAdd (v2BagOfOptPtr lh5) (bagAdd (v2BagOfOptPtr ngPfx) R_rest6)
  have hR0ToK6 : ∀ q, rcSupp R0 q → rcSupp Rkeep6 q := fun q hq => by
    simp only [rcSupp, Rkeep6, R_rest6, bagAdd] at hq ⊢; omega
  have hRbaseToK6 : ∀ q, rcSupp Rbase q → rcSupp Rkeep6 q := fun q hq => by
    simp only [rcSupp, Rkeep6, R_rest6, Rbase, Rpre, bagAdd] at hq ⊢; omega
  have hBagToK6 : ∀ q, rcSupp (bagAdd stBag6 R0) q → rcSupp Rkeep6 q := fun q hq => by
    simp only [rcSupp, Rkeep6, R_rest6, stBag6, v2IndStBag, bagAdd] at hq ⊢; omega
  have hle06 := hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨mCFid, hmCL6, hmCR6⟩ := hmC6
  apply hCheckRec
  refine ⟨envRaw, stRaw, lh5, ln5, nparams, indName, indConst, ngPfx, ng5, nIdx1,
    levels, recNm, mC5, nMin5, tmpFv5, lparams, origTy, ctors, elimLvl, nIdxInit5,
    mMaj5, nAdd5, te5, isK1, hasLE1, params1, ta5, minors5, ti5, ui5, bu5, uv5,
    vv5, xs5, indices5, added5, rulesArr5, lctxN5, H6, ext6, ed6, td6, R_rest6,
    indNm, recNmV, pfxNm, mCFid, indConstE, lvlUs, ctorList,
    cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
    cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 112#64) resLvl ⋆ cell (t := i32) (st + 136#64) isNz1 ⋆
    cell (t := i32) (st + 140#64) isImp1 ⋆ cell (t := i32) (st + 148#64) hasPrj1 ⋆
    cell (t := i32) (st + 152#64) hasEta1 ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
    cell64 (st + 208#64) nPInit1 ⋆ array64 (st + 1584#64) seen3 ⋆
    region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual,
    by bv_omega, by bv_omega, hnpLe, hniLe, hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hncLe, hSt6.2.1, hSt6.2.2.2.2.2.2.1, hSt6.2.2.2.1, hSt6.2.2.2.2.2.2.2.1,
    hSt6.2.2.2.2.2.2.2.2.1, hSt6.2.2.2.2.2.2.2.2.2.1, hSt6.2.2.2.2.2.2.2.2.2.2.1,
    hSt6.2.2.2.2.2.2.2.2.2.2.2.1, hSt6.2.2.2.2.2.2.2.2.2.2.2.2.1, hSt6.2.2.1,
    hSt6.2.2.2.2.1, hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by omega, hArAll,
    lkListRealizes_monoOn hle06.to_lkHeapMonoOn v2Step
      (fun _ _ hR h => by
        rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
        have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
        have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
        exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle06.to_lkHeapMonoOn hR hc,
          liveNameIn_mono_on hle06 v2Step (TwoZoneReach.step hR h1) hnm,
          liveExprIn_mono_on hle06 v2Step (TwoZoneReach.step hR h2) hty⟩)
      hCtorsR0 hCtors0,
    heapReach_mono_roots hR0ToK6 (v2RMono hle06 hCtorsR0),
    liveNameIn_mono_on hle06 v2Step hIndNmR0 hIndNm0,
    heapReach_mono_roots hR0ToK6 (v2RMono hle06 hIndNmR0),
    liveExprIn_mono_on hle46 v2Step hIndCR4 hIndC4,
    heapReach_mono_roots hRbaseToK6 (v2RMono hle46 hIndCR4),
    liveNameIn_mono_on hle46 v2Step hRecNmR4 hRecNm4,
    heapReach_mono_roots hRbaseToK6 (v2RMono hle46 hRecNmR4),
    liveLevelsIn_mono_on hle46 v2Step hLvlsR4 hLvls4,
    hLvlDb, heapReach_mono_roots hRbaseToK6 (v2RMono hle46 hLvlsR4),
    hmCL6, heapReach_mono_roots hBagToK6 hmCR6,
    liveNameIn_mono_on hle46 v2Step
      (TwoZoneReach.root (by
        have hne : ngPfx ≠ 0#64 := by
          cases pfxNm with
          | anonymous => rw [hPfx4]; decide
          | str _ _ => rcases hPfx4 with ⟨_, _, hc, _⟩; exact hc.1
          | num _ _ => rcases hPfx4 with ⟨_, _, hc, _⟩; exact hc.1
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega))
      hPfx4,
    (fun k hk hkl => by
      obtain ⟨fid, hL, hR⟩ := hPar4 k hk hkl
      exact ⟨fid, liveExprIn_mono_on hle46 v2Step hR hL,
        heapReach_mono_roots hRbaseToK6 (v2RMono hle46 hR)⟩),
    (fun k hk hkl => by
      obtain ⟨fid, hL, hR⟩ := hMin6 k hk hkl
      exact ⟨fid, hL, heapReach_mono_roots hBagToK6 hR⟩),
    hPre6,
    fun rc6 te6 ng6 ta6 ti6 bu6 H7 ext7 td7 m7 hta6 hti6 hbu6 _ hle67 hKeep67 hTc7 => ?_⟩
  have hStInOuter : ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh5 ln5 te5
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng5 nIdx1 params1 ta5
        (v2RecBuildExtraMem st levels recNm mC5 nMin5 tmpFv5 minors5 ti5 ui5 bu5 uv5 vv5 xs5
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK1 hasLE1 nIdxInit5 mMaj5 nAdd5
            indices5 added5 rulesArr5
            (cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
             cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 112#64) resLvl ⋆ cell (t := i32) (st + 136#64) isNz1 ⋆
             cell (t := i32) (st + 140#64) isImp1 ⋆ cell (t := i32) (st + 148#64) hasPrj1 ⋆
             cell (t := i32) (st + 152#64) hasEta1 ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
             cell64 (st + 208#64) nPInit1 ⋆ array64 (st + 1584#64) seen3 ⋆
             region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual)))) mX → st ∈ mX :=
    fun mX hmX => by
      obtain ⟨_, h1⟩ : ∃ R, (cell64 st rt ⋆ R) mX := by
        unfold v2IndTcOuterMem at hmX; exact ⟨_, by fperm hmX⟩
      exact sep_mem_of_left h1 fun _ => cell64_mem_base
  have hextSt7 : ext7 st = some stCap :=
    hKeep67 st stCap (Or.inr (Or.inr hStInOuter)) ⟨hstNe, by omega, hstFit⟩ hSt6.1
  have hKeep07 : ∀ q c, (q = stRaw ∨ q = envRaw ∨ q ∈ mF_actual) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 →
      ext0 q = some c → ext7 q = some c := fun q c hq hbd heq0 => by
    rcases hq with rfl | rfl | hq
    · exact hKeep67 q c (Or.inl rfl) hbd
        (hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q c (Or.inl rfl) hbd heq0)
    · exact hKeep67 q c (Or.inr (Or.inl rfl)) hbd
        (hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q c (Or.inr (Or.inl rfl)) hbd heq0)
    · exact hKeep67 q c (Or.inr (Or.inr fun mX hmX => by
        obtain ⟨_, h1⟩ : ∃ R, (Eq mF_actual ⋆ R) mX := by
          unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem at hmX
          exact ⟨_, by fperm hmX⟩
        exact sep_mem_of_left h1 fun _ h => h ▸ hq))
        hbd (hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q c (Or.inr (Or.inr hq)) hbd heq0)
  have hle67_b : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd stBag6 R0))) H6 H7 :=
    hle67.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, R_rest6, stBag6, v2IndStBag, bagAdd] at hq ⊢; omega) hp
  have hle07 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H7 :=
    lkHeapLeOn_reach_trans hle06
      (hle67_b.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
  have hAdded7 : ∀ k (_hk : k < nAdd5.toNat) (hkl : k < added5.length),
      ∃ nm, LiveNameIn H7 (added5[k]'hkl) nm ∧
        HeapReach H7 (rcSupp (bagAdd stBag6 R0)) (added5[k]'hkl) := by
    intro k hk hkl
    obtain ⟨nm, hL, hR⟩ := hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk hkl
    exact ⟨nm, liveNameIn_mono_on hle67_b v2Step hR hL, v2RMono hle67_b hR⟩
  have hSt7 := v2_ai_tcPre_recFull_to_state hextSt7
    hSt6.2.1 hSt6.2.2.1 hSt6.2.2.2.1 hSt6.2.2.2.2.1 hSt6.2.2.2.2.2.1 hta6 hti6
    hSt6.2.2.2.2.2.2.2.2.1 hbu6 hSt6.2.2.2.2.2.2.2.2.2.2.1 hSt6.2.2.2.2.2.2.2.2.2.2.2.1
    hSt6.2.2.2.2.2.2.2.2.2.2.2.2.1 hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hAdded7 hle07 hKeep07 hTc7
  exact hPost rc6 te6 ng6 ta6 ti6 bu6 H7 ext7 td7 m7 hSt7

theorem v2_ai_phases46_wp {Γ : Env} {Q : Post [i32]}
    {tcCtx rt pool envRaw decl outErr st stRaw hooks mrdP fuelP lparams nparams indType indName
      origTy ctors nctors levels indConst resLvl elimLvl recNm lh1 ln1 ngPfx ng3 nPInit1 nIdx1
      tmpFv1 : BitVec 64}
    {errP padP oe0 rc3 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3 : BitVec 32}
    {params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0
      lctxN1 : List (BitVec 64)}
    {stCap : Nat} {H0 H4 : LkHeapMap} {ext0 ext4 : AllocMap}
    {ed4 : LkDecodeEnvData} {td4 : LkDecodeTcStateData} {R0 : Bag}
    {lps : List LkName} {indNm recNmV pfxNm : LkName} {origTyE indConstE : LkExpr}
    {lvlUs : List LkLevel} {elimLvlV : LkLevel} {ctorList : List LkConstructor}
    {F : Mem 64 → Prop} {mF_actual m4 : Mem 64}
    (hDeclInd : Γ.Has "lk_v2_ind_declare_ind_ctors" lkV2IndDeclareIndCtorsSpecSrc)
    (hDeclRec : Γ.Has "lk_v2_ind_declare_rec" (lkV2IndDeclareRecSpec rt pool))
    (hCheckRec : Γ.Has "lk_v2_ind_check_rec" (lkV2IndCheckRecSpec rt pool))
    (hClean : Γ.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hDestroy : Γ.Has "lk_v2_ind_destroy" lkV2IndDestroySpec)
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nIdx1.toNat ≤ 16)
    (hncEq : nctors.toNat = ctorList.length) (hncLe : ctorList.length ≤ 64)
    (hng3Le : ng3.toNat ≤ 2000032)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lparams)
    (hIndNm0 : LiveNameIn H0 indName indNm) (hIndNmR0 : HeapReach H0 (rcSupp R0) indName)
    (hOrig0 : LiveExprIn H0 origTy origTyE) (hOrigR0 : HeapReach H0 (rcSupp R0) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp R0) ctors)
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hRc3Ok : rc3 = 0#32 →
      nPInit1 = nparams ∧
      (∀ k (_hk : k < nctors.toNat) (hkl : k < seen3.length),
        ∃ nm, LiveNameIn H4 (seen3[k]'hkl) nm ∧
          HeapReach H4 (rcSupp (bagAdd (v2IndStBag minors0 indices0 params1 0#64 0#64 nPInit1
            0#64 0#64 recNm elimLvl resLvl indConst levels lh1 ngPfx) R0)) (seen3[k]'hkl)) ∧
      (∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
        v2ForallArity c.type ≤ nparams.toNat + 64) ∧
      LiveExprIn H4 indConst indConstE ∧
      HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat
        params1)
        (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
          (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
            (bagAdd (v2BagOfOptPtr levels) R0)))))))) indConst ∧
      LiveNameIn H4 recNm recNmV ∧
      HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat
        params1)
        (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
          (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
            (bagAdd (v2BagOfOptPtr levels) R0)))))))) recNm ∧
      LiveLevelsIn H4 levels lvlUs ∧ (∀ u ∈ lvlUs, u.DepthBounded) ∧
      HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat
        params1)
        (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
          (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
            (bagAdd (v2BagOfOptPtr levels) R0)))))))) levels ∧
      LiveLevelIn H4 elimLvl elimLvlV ∧ elimLvlV.DepthBounded ∧
      HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat
        params1)
        (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
          (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
            (bagAdd (v2BagOfOptPtr levels) R0)))))))) elimLvl ∧
      LiveNameIn H4 ngPfx pfxNm ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < params1.length),
        ∃ fid, LiveExprIn H4 (params1[k]'hkl) (.fvar fid) ∧
          HeapReach H4 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix nPInit1.toNat
            params1)
            (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
              (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
                (bagAdd (v2BagOfOptPtr levels) R0)))))))) (params1[k]'hkl)))
    (hSt4 : v2AiStateInv rt pool envRaw st stRaw hooks
      lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
      levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3
      lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 0#64 tmpFv1
      params1 indices0 minors0 added0 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
      H4 ext4 ed4 td4 m4)
    (hQ : ∀ (rc' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF', F_call rc' mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext' (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
          Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (rc', ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2AiPhases46Expr tcCtx rt pool envRaw decl outErr st rc3)
      m4 := by
  let Rpre := bagAdd (v2BagOfArrPrefix nPInit1.toNat params1)
    (bagAdd (v2BagOfOptPtr recNm) (bagAdd (v2BagOfOptPtr elimLvl)
      (bagAdd (v2BagOfOptPtr resLvl) (bagAdd (v2BagOfOptPtr indConst)
        (bagAdd (v2BagOfOptPtr levels) R0)))))
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) Rpre
  let finishP : Tup Val [i32] → Mem 64 → Prop := fun (rcF, ()) mF =>
    ∃ (teF : BitVec 32) (lhF lnF ngF nIdxInitF mMajF mCF nMinF nAddF tmpFvF : BitVec 64)
      (indicesF minorsF addedF taF tiF uiF buF uvF vvF xsF rulesArrF lctxNF : List (BitVec 64))
      (HF : LkHeapMap) (extF : AllocMap) (edF : LkDecodeEnvData) (tdF : LkDecodeTcStateData),
      v2AiStateInv rt pool envRaw st stRaw hooks
        lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
        levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 teF
        lhF lnF ngPfx ngF nPInit1 nIdx1 nIdxInitF mMajF mCF nMinF nAddF tmpFvF
        params1 indicesF minorsF addedF seen3 taF tiF uiF buF uvF vvF xsF rulesArrF lctxNF
        HF extF edF tdF mF
  have hCallFinish : ∀ (rcF : BitVec 32) (mF : Mem 64), finishP (rcF, ()) mF →
      wp Γ Q (fun _ _ _ _ => False) (v2AiFinishExpr tcCtx rt pool envRaw decl outErr st rcF)
        mF := by
    rintro rcF mF ⟨teF, lhF, lnF, ngF, nIdxInitF, mMajF, mCF, nMinF, nAddF, tmpFvF,
      indicesF, minorsF, addedF, taF, tiF, uiF, buF, uvF, vvF, xsF, rulesArrF, lctxNF,
      HF, extF, edF, tdF, hStF⟩
    rcases hStF with ⟨hextSt, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL, hxL, hrL,
      hnMin, hnIdx, hnP, hnAdd, hAddedLive, hle0, hKeep0, hEnv, hTc, hAr, hNg, _, hInv, hSp, hm⟩
    exact v2_ai_finish_wp hClean hDestroy hstNe hcap4952 hstFit hextSt
      hpL hiL hmL haL hsL htaL htiL huiL hbL huL hvL hxL hrL hnMin hnIdx hnP hnAdd
      hAddedLive hle0 hKeep0 hmFCall hEnv hTc hAr hNg hInv
      (by intro q c hq; rcases hSp q c hq with h | h | h | h | h | hF
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · right; right; right; right; right; intro mx hmx; exact hF mx (by fperm hmx))
      (by fperm hm) hQ
  conv => arg 4; whnf
  -- Phase 4 join (`if (rc == 0) rc = lk_v2_ind_declare_ind_ctors(st)`)
  refine wp_join_group (ts := [i32])
    (fun (rc4, ()) m5 =>
      ∃ (nAdd4 : BitVec 64) (added4 : List (BitVec 64)) (H5 : LkHeapMap) (ext5 : AllocMap)
        (ed5 : LkDecodeEnvData),
        nAdd4.toNat ≤ 1 + ctorList.length ∧
        (rc4 = 0#32 →
          rc3 = 0#32 ∧ LkHeapLeOn (HeapReach H4 (rcSupp Rbase)) H4 H5 ∧
          (∀ k (_hk : k < nAdd4.toNat) (hkl : k < added4.length),
            ∃ nm, LiveNameIn H5 (added4[k]'hkl) nm ∧ HeapReach H5 (rcSupp Rbase) (added4[k]'hkl))) ∧
        v2AiStateInv rt pool envRaw st stRaw hooks
          lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
          levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1 te3
          lh1 ln1 ngPfx ng3 nPInit1 nIdx1 0#64 0#64 0#64 0#64 nAdd4 tmpFv1
          params1 indices0 minors0 added4 seen3 ta3 ti0 ui0 bu0 uv0 vv0 xs0 rulesArr0 lctxN1
          H5 ext5 ed5 td4 m5)
    (fun _J4 ⟨rc4, ()⟩ m5 ⟨nAdd4, added4, H5, ext5, ed5, hnAdd4Le, hRc4Ok, hSt5⟩ => by
      -- Phase 5 join (`if (rc == 0) rc = lk_v2_ind_declare_rec(st)`)
      refine wp_join_group (ts := [i32])
        (fun (rc5, ()) m6 =>
          ∃ (te5 : BitVec 32) (lh5 ln5 ng5 nIdxInit5 mMaj5 mC5 nMin5 nAdd5 tmpFv5 : BitVec 64)
            (indices5 minors5 added5 ta5 ti5 ui5 bu5 uv5 vv5 xs5 rulesArr5 lctxN5 : List (BitVec
              64))
            (H6 : LkHeapMap) (ext6 : AllocMap) (ed6 : LkDecodeEnvData) (td6 : LkDecodeTcStateData),
            ng5.toNat ≤ ng3.toNat + 2600000 ∧
            (rc5 = 0#32 →
              rc4 = 0#32 ∧ LkHeapLeOn (HeapReach H5 (rcSupp Rbase)) H5 H6 ∧
              (∃ mCFid, LiveExprIn H6 mC5 (.fvar mCFid) ∧
                HeapReach H6 (rcSupp (bagAdd (v2IndStBag minors5 indices5 params1 nMin5 nIdxInit5
                  nPInit1 mC5 mMaj5 recNm elimLvl resLvl indConst levels lh5 ngPfx) R0)) mC5) ∧
              (∀ k (_hk : k < nMin5.toNat) (hkl : k < minors5.length),
                ∃ fid, LiveExprIn H6 (minors5[k]'hkl) (.fvar fid) ∧
                  HeapReach H6 (rcSupp (bagAdd (v2IndStBag minors5 indices5 params1 nMin5 nIdxInit5
                    nPInit1 mC5 mMaj5 recNm elimLvl resLvl indConst levels lh5 ngPfx) R0))
                      (minors5[k]'hkl))) ∧
            v2AiStateInv rt pool envRaw st stRaw hooks
              lparams nparams indType indName origTy ctors nctors stCap H0 ext0 R0 mF_actual
              levels indConst resLvl elimLvl recNm isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
                te5
              lh5 ln5 ngPfx ng5 nPInit1 nIdx1 nIdxInit5 mMaj5 mC5 nMin5 nAdd5 tmpFv5
              params1 indices5 minors5 added5 seen3 ta5 ti5 ui5 bu5 uv5 vv5 xs5 rulesArr5 lctxN5
              H6 ext6 ed6 td6 m6)
        (fun _J5 ⟨rc5, ()⟩ m6 ⟨te5, lh5, ln5, ng5, nIdxInit5, mMaj5, mC5, nMin5, nAdd5, tmpFv5,
            indices5, minors5, added5, ta5, ti5, ui5, bu5, uv5, vv5, xs5, rulesArr5, lctxN5,
            H6, ext6, ed6, td6, hng5Le, hRc5Ok, hSt6⟩ => by
          -- Phase 6 join (`if (rc == 0) rc = lk_v2_ind_check_rec(st)`)
          refine wp_join_group (ts := [i32]) finishP
            (fun _J6 ⟨rc6, ()⟩ m7 hFin7 => by
              have hF := hCallFinish rc6 m7 hFin7
              dsimp only [v2AiFinishExpr, v2AiPhases46Expr, v2AiPhases13Expr] at hF
              exact hF)
            (fun J6 hJ6 => by
              by_cases h50 : rc5 = 0#32
              · subst h50
                obtain ⟨h40, hle56, hmC6, hMin6⟩ := hRc5Ok rfl
                obtain ⟨h30, hle45, _⟩ := hRc4Ok h40
                obtain ⟨_, _, hArAll, hIndC4, hIndCR4, hRecNm4, hRecNmR4, hLvls4, hLvlDb,
                  hLvlsR4, _, _, _, hPfx4, hPar4⟩ := hRc3Ok h30
                have hle46 := lkHeapLeOn_reach_trans hle45 hle56
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_ai_phase6_step hCheckRec hrtNe hstNe hcap4952 hstFit hnpLe hniLe hncLe
                    hng3Le hng5Le hIndNm0 hIndNmR0 hCtors0 hCtorsR0 hArAll hIndC4 hIndCR4 hRecNm4
                    hRecNmR4 hLvls4 hLvlDb hLvlsR4 hPfx4 hPar4 hle46 hmC6 hMin6 hSt6
                    fun rc6 te6 ng6 ta6 ti6 bu6 H7 ext7 td7 m7 hSt7 => ?_
                  dsimp only [wp]
                  exact hJ6 (rc6, ()) m7 ⟨te6, lh5, ln5, ng6, nIdxInit5, mMaj5, mC5, nMin5, nAdd5,
                    tmpFv5, indices5, minors5, added5, ta6, ti6, ui5, bu6, uv5, vv5, xs5, rulesArr5,
                    lctxN5, H7, ext7, ed6, td7, hSt7⟩
              · sym => fsteps; ftactic =>
                  exact ⟨te5, lh5, ln5, ng5, nIdxInit5, mMaj5, mC5, nMin5, nAdd5, tmpFv5,
                    indices5, minors5, added5, ta5, ti5, ui5, bu5, uv5, vv5, xs5, rulesArr5, lctxN5,
                    H6, ext6, ed6, td6, hSt6⟩))
        (fun J5 hJ5 => by
          by_cases h40 : rc4 = 0#32
          · subst h40
            obtain ⟨h30, hle45, hAdd5Src⟩ := hRc4Ok rfl
            obtain ⟨_, _, hArAll, hIndC4, hIndCR4, hRecNm4, hRecNmR4, hLvls4, hLvlDb,
              hLvlsR4, hElim4, hElimDb, hElimR4, hPfx4, hPar4⟩ := hRc3Ok h30
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_ai_phase5_step hDeclRec hrtNe hstNe hcap4952 hstFit hnpLe hniLe hncLe
                hng3Le hnAdd4Le hLps0 hLpsR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0 hCtors0 hCtorsR0
                hArAll hIndC4 hIndCR4 hRecNm4 hRecNmR4 hLvls4 hLvlDb hLvlsR4 hElim4 hElimDb hElimR4
                hPfx4 hPar4 hle45 hAdd5Src hSt5
                fun rc5 te5 lh5 ln5 ng5 nIdxInit5 mMaj5 mC5 nMin5 nAdd5 tmpFv5 indices5 minors5
                  added5 ta5 ti5 ui5 bu5 uv5 vv5 xs5 rulesArr5 lctxN5 H6 ext6 ed6 td6 m6 hng5Le
                  hOk6 hSt6 => ?_
              dsimp only [wp]
              exact hJ5 (rc5, ()) m6 ⟨te5, lh5, ln5, ng5, nIdxInit5, mMaj5, mC5, nMin5, nAdd5,
                tmpFv5, indices5, minors5, added5, ta5, ti5, ui5, bu5, uv5, vv5, xs5, rulesArr5,
                lctxN5, H6, ext6, ed6, td6, hng5Le,
                (fun h50 => by
                  obtain ⟨hle56, hmC, hMin⟩ := hOk6 h50; exact ⟨rfl, hle56, hmC, hMin⟩),
                hSt6⟩
          · sym => fsteps; ftactic =>
              exact ⟨te3, lh1, ln1, ng3, 0#64, 0#64, 0#64, 0#64, nAdd4, tmpFv1,
                indices0, minors0, added4, ta3, ti0, ui0, bu0, uv0, vv0, xs0, rulesArr0, lctxN1,
                H5, ext5, ed5, td4, by omega, fun h => absurd h h40, hSt5⟩))
    (fun J4 hJ4 => by
      by_cases h30 : rc3 = 0#32
      · subst h30
        obtain ⟨_, hSeen4, hArAll, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hRc3Ok rfl
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_ai_phase4_step hDeclInd hrtNe hnpLe hniLe hncEq hncLe
            hLps0 hLpsR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0 hCtors0 hCtorsR0 hSeen4 hArAll hSt4
            fun rc4 nAdd4 added4 H5 ext5 ed5 m5 hnAdd4Le hle45_base hAdd5Src hSt5 => ?_
          dsimp only [wp]
          exact hJ4 (rc4, ()) m5 ⟨nAdd4, added4, H5, ext5, ed5, hnAdd4Le,
            fun _ => ⟨rfl, hle45_base, hAdd5Src⟩, hSt5⟩
      · sym => fsteps; ftactic =>
          exact ⟨0#64, added0, H4, ext4, ed4, by simp, fun h => absurd h h30, hSt4⟩)

#assert_std3 v2AiStateInv
#assert_std3 v2_ai_phases46_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndPhases
