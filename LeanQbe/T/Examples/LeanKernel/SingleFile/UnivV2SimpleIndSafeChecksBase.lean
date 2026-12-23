/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecArg
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeL1
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName Core.ProofsCoreAlgName2
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeL1
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcCicEnvWpBase (liveCtor_sep liveNameIn_to_lkNameMemAt lkNameMemAt_det_of_wf)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxEntryMemSafe_mono_on)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeChecksBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Whole-`LkSimpleIndSt` Complement Slice & Root Bag -/

/-- Exact complement of `v2IndTcOuterMem ⋆ v2IndPosExtraMem` inside `LkSimpleIndSt` (`4952` B
plus trailing `stCap - 4952` allocator slack), chained with caller frame `F`. -/
@[expose] def v2IndStRestMem (st stRaw hooks lparams indType origTy ctors nctors levels resLvl
    elimLvl recNm : BitVec 64)
    (isNz isImp isK hasPrj hasEta hasLE isRec : BitVec 32)
    (nPInit nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64)
    (indices minors added seenCtors tmpIdxs uIdxs bU uVec vVec xs rulesArr : List (BitVec 64))
    (stCap : Nat) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆ cell64 (st + 40#64) lparams ⋆
  cell64 (st + 56#64) indType ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
  cell64 (st + 88#64) nctors ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 112#64) resLvl ⋆
  cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 128#64) recNm ⋆
  cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isImp ⋆
  cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
  cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
  cell (t := i32) (st + 160#64) isRec ⋆
  cell64 (st + 208#64) nPInit ⋆ cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
  cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 256#64) nAdd ⋆
  cell64 (st + 264#64) tmpFv ⋆
  array64 (st + 400#64) indices ⋆ array64 (st + 528#64) minors ⋆
  array64 (st + 1040#64) added ⋆ array64 (st + 1584#64) seenCtors ⋆
  array64 (st + 2352#64) tmpIdxs ⋆ array64 (st + 2480#64) uIdxs ⋆
  array64 (st + 2608#64) bU ⋆ array64 (st + 3120#64) uVec ⋆
  array64 (st + 3632#64) vVec ⋆ array64 (st + 4144#64) xs ⋆
  array64 (st + 4400#64) rulesArr ⋆
  region (st + 4952#64) (stCap - 4952) ⋆ F

/-- All owned root handles inside `LkSimpleIndSt` except `st->lctx.head` (which is tracked
separately in `v2IndTcPre`). -/
@[expose] def v2IndStNoLhBag (minors indices params : List (BitVec 64))
    (nMin nIdxInit nPInit mC mMaj recNm elimLvl resLvl indConst levels ngPfx : BitVec 64) :
    Bag :=
  bagAdd (v2BagOfArrPrefix nMin.toNat minors)
    (bagAdd (v2BagOfArrPrefix nIdxInit.toNat indices)
      (bagAdd (v2BagOfArrPrefix nPInit.toNat params)
        (bagAdd (v2BagOfOptPtr mC)
          (bagAdd (v2BagOfOptPtr mMaj)
            (bagAdd (v2BagOfOptPtr recNm)
              (bagAdd (v2BagOfOptPtr elimLvl)
                (bagAdd (v2BagOfOptPtr resLvl)
                  (bagAdd (v2BagOfOptPtr indConst)
                    (bagAdd (v2BagOfOptPtr levels) (v2BagOfOptPtr ngPfx))))))))))

/-- Fixed array-length invariant for all `13` arrays in `LkSimpleIndSt`. -/
@[expose] def v2IndStLensOk (params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU
    uVec vVec xs rulesArr : List (BitVec 64)) : Prop :=
  params.length = 16 ∧ indices.length = 16 ∧ minors.length = 64 ∧ added.length = 68 ∧
  seenCtors.length = 64 ∧ tmpArgs.length = 32 ∧ tmpIdxs.length = 16 ∧ uIdxs.length = 16 ∧
  bU.length = 64 ∧ uVec.length = 64 ∧ vVec.length = 64 ∧ xs.length = 32 ∧ rulesArr.length = 64

private def v2MemDomEq (A B : Mem 64 → Prop) : Prop :=
  ∀ (q : BitVec 64) (P : Mem 64 → Prop), (∀ mx, (A ⋆ P) mx → q ∈ mx) → ∀ mx, (B ⋆ P) mx → q ∈ mx

private theorem v2MemDomEq_refl (A : Mem 64 → Prop) : v2MemDomEq A A := fun _ _ h => h

private theorem v2MemDomEq_cell64 (a v1 v2 : BitVec 64) : v2MemDomEq (cell64 a v1) (cell64 a
  v2) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell64 a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_cell64_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2MemDomEq_cell32 (a : BitVec 64) (v1 v2 : BitVec 32) :
    v2MemDomEq (cell (t := i32) a v1) (cell (t := i32) a v2) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell (t := i32) a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_cell32_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2MemDomEq_array64 {a : BitVec 64} {xs ys : List (BitVec 64)} (hl : xs.length =
  ys.length) :
    v2MemDomEq (array64 a xs) (array64 a ys) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (array64 a xs ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_array64_len hl hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2MemDomEq_sep {A1 A2 B1 B2 : Mem 64 → Prop}
    (hA : v2MemDomEq A1 A2) (hB : v2MemDomEq B1 B2) : v2MemDomEq (A1 ⋆ B1) (A2 ⋆ B2) := by
  intro q P h
  have h1 := hA q (B1 ⋆ P) (fun mx hmx => h mx (by fperm hmx))
  have h2 := hB q (A2 ⋆ P) (fun mx hmx => h1 mx (by fperm hmx))
  exact fun mx hmx => h2 mx (by fperm hmx)

/-- Domain-preserving update of any cell/array in `v2IndStRestMem` preserves `q ∈ m`! -/
theorem v2IndStRest_mem_equiv {st stRaw hooks lparams indType origTy ctors nctors : BitVec 64}
    {levels1 levels2 resLvl1 resLvl2 elimLvl1 elimLvl2 recNm1 recNm2 : BitVec 64}
    {isNz1 isNz2 isImp1 isImp2 isK1 isK2 hasPrj1 hasPrj2 hasEta1 hasEta2 hasLE1 hasLE2
      isRec1 isRec2 : BitVec 32}
    {nPInit1 nPInit2 nIdxInit1 nIdxInit2 mMaj1 mMaj2 mC1 mC2 nMin1 nMin2 nAdd1 nAdd2
      tmpFv1 tmpFv2 : BitVec 64}
    {indices1 indices2 minors1 minors2 added1 added2 seen1 seen2 ti1 ti2 ui1 ui2
      bU1 bU2 uV1 uV2 vV1 vV2 xs1 xs2 rules1 rules2 : List (BitVec 64)}
    {stCap : Nat} {F : Mem 64 → Prop} {q : BitVec 64}
    (h1 : indices2.length = indices1.length) (h2 : minors2.length = minors1.length)
    (h3 : added2.length = added1.length) (h4 : seen2.length = seen1.length)
    (h5 : ti2.length = ti1.length) (h6 : ui2.length = ui1.length)
    (h7 : bU2.length = bU1.length) (h8 : uV2.length = uV1.length)
    (h9 : vV2.length = vV1.length) (h10 : xs2.length = xs1.length)
    (h11 : rules2.length = rules1.length) :
    ∀ {P : Mem 64 → Prop},
      (∀ m, (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels1
        resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
        nPInit1 nIdxInit1 mMaj1 mC1 nMin1 nAdd1 tmpFv1
        indices1 minors1 added1 seen1 ti1 ui1 bU1 uV1 vV1 xs1 rules1 stCap F ⋆ P) m → q ∈ m) →
      ∀ m, (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels2
        resLvl2 elimLvl2 recNm2 isNz2 isImp2 isK2 hasPrj2 hasEta2 hasLE2 isRec2
        nPInit2 nIdxInit2 mMaj2 mC2 nMin2 nAdd2 tmpFv2
        indices2 minors2 added2 seen2 ti2 ui2 bU2 uV2 vV2 xs2 rules2 stCap F ⋆ P) m → q ∈ m := by
  intro P
  have hDom : v2MemDomEq
      (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels1
        resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
        nPInit1 nIdxInit1 mMaj1 mC1 nMin1 nAdd1 tmpFv1
        indices1 minors1 added1 seen1 ti1 ui1 bU1 uV1 vV1 xs1 rules1 stCap F)
      (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels2
        resLvl2 elimLvl2 recNm2 isNz2 isImp2 isK2 hasPrj2 hasEta2 hasLE2 isRec2
        nPInit2 nIdxInit2 mMaj2 mC2 nMin2 nAdd2 tmpFv2
        indices2 minors2 added2 seen2 ti2 ui2 bU2 uV2 vV2 xs2 rules2 stCap F) := by
    unfold v2IndStRestMem
    refine v2MemDomEq_sep ?_ (v2MemDomEq_refl _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_refl _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h11.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h10.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h9.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h8.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h7.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h6.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h5.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h4.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h3.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h2.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_array64 h1.symm)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell32 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell32 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell32 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell32 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell32 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell32 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell32 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    refine v2MemDomEq_sep ?_ (v2MemDomEq_cell64 _ _ _)
    exact v2MemDomEq_refl _
  exact hDom q P

/-- Updating any combination of fields/same-length arrays in `v2IndTcOuterMem`,
`v2IndPosExtraMem`, and `v2IndStRestMem` preserves `v2ExtFramedSplit`! -/
theorem v2_stFull_split_upd {ext : AllocMap}
    {st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors nctors
      ngPfx : BitVec 64}
    {lh1 lh2 ln1 ln2 indC1 indC2 ng1 ng2 ni1 ni2 : BitVec 64} {e1 e2 : BitVec 32}
    {par1 par2 ta1 ta2 : List (BitVec 64)}
    {levels1 levels2 resLvl1 resLvl2 elimLvl1 elimLvl2 recNm1 recNm2 : BitVec 64}
    {isNz1 isNz2 isImp1 isImp2 isK1 isK2 hasPrj1 hasPrj2 hasEta1 hasEta2 hasLE1 hasLE2
      isRec1 isRec2 : BitVec 32}
    {nPInit1 nPInit2 nIdxInit1 nIdxInit2 mMaj1 mMaj2 mC1 mC2 nMin1 nMin2 nAdd1 nAdd2
      tmpFv1 tmpFv2 : BitVec 64}
    {indices1 indices2 minors1 minors2 added1 added2 seen1 seen2 ti1 ti2 ui1 ui2
      bU1 bU2 uV1 uV2 vV1 vV2 xs1 xs2 rules1 rules2 : List (BitVec 64)}
    {stCap : Nat} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hp : par2.length = par1.length) (hta : ta2.length = ta1.length)
    (h1 : indices2.length = indices1.length) (h2 : minors2.length = minors1.length)
    (h3 : added2.length = added1.length) (h4 : seen2.length = seen1.length)
    (h5 : ti2.length = ti1.length) (h6 : ui2.length = ui1.length)
    (h7 : bU2.length = bU1.length) (h8 : uV2.length = uV1.length)
    (h9 : vV2.length = vV1.length) (h10 : xs2.length = xs1.length)
    (h11 : rules2.length = rules1.length)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indC1 ngPfx ng1 ni1 par1 ta1
          (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels1
            resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
            nPInit1 nIdxInit1 mMaj1 mC1 nMin1 nAdd1 tmpFv1
            indices1 minors1 added1 seen1 ti1 ui1 bU1 uV1 vV1 xs1 rules1 stCap F)))) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName indC2 ngPfx ng2 ni2 par2 ta2
          (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels2
            resLvl2 elimLvl2 recNm2 isNz2 isImp2 isK2 hasPrj2 hasEta2 hasLE2 isRec2
            nPInit2 nIdxInit2 mMaj2 mC2 nMin2 nAdd2 tmpFv2
            indices2 minors2 added2 seen2 ti2 ui2 bU2 uV2 vV2 xs2 rules2 stCap F))) := by
  have hA := v2_pos_split_upd (lh2 := lh2) (ln2 := ln2) (e2 := e2) (ng2 := ng2) (ta2 := ta2) hta hSp
  intro q c hq
  rcases hA q c hq with h | h | h | h | h | hF
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right; right; right; right; right
    have hFr : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
        (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName indC1 ngPfx ng2 ni1 par1 ta2
            (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels1
              resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
              nPInit1 nIdxInit1 mMaj1 mC1 nMin1 nAdd1 tmpFv1
              indices1 minors1 added1 seen1 ti1 ui1 bU1 uV1 vV1 xs1 rules1 stCap F))) := by
      intro q' c' hq' mx hmx
      simp only [AllocMap.insert, AllocMap.empty] at hq'
      split at hq'
      · subst_vars; exact hF mx hmx
      · cases hq'
    let F_mid := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) e2 ⋆
      sfLocalCtxMem (st + 168#64) lh2 ln2 pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      sfNameGenMem (st + 192#64) ngPfx ng2 ⋆ array64 (st + 2096#64) ta2 ⋆
      v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels1
        resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
        nPInit1 nIdxInit1 mMaj1 mC1 nMin1 nAdd1 tmpFv1
        indices1 minors1 added1 seen1 ti1 ui1 bU1 uV1 vV1 xs1 rules1 stCap F
    have hFr1 : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
        (cell64 (st + 104#64) indC2 ⋆ (cell64 (st + 216#64) ni1 ⋆ array64 (st + 272#64) par1 ⋆
          F_mid)) :=
      v2_extFramed_cell64_upd (v2 := indC2)
        (fun q' c' hq' mx hmx => hFr q' c' hq' mx (by
          dsimp only [F_mid] at hmx; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hmx))
    have hFr2 : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
        (cell64 (st + 216#64) ni2 ⋆ (cell64 (st + 104#64) indC2 ⋆ array64 (st + 272#64) par1 ⋆
          F_mid)) :=
      v2_extFramed_cell64_upd (v2 := ni2) (fun q' c' hq' mx hmx => hFr1 q' c' hq' mx (by fperm hmx))
    have hFr3 : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
        (array64 (st + 272#64) par2 ⋆ (cell64 (st + 104#64) indC2 ⋆ cell64 (st + 216#64) ni2 ⋆
          F_mid)) :=
      v2_extFramed_array64_len (ys := par2) hp.symm (fun q' c' hq' mx hmx => hFr2 q' c' hq' mx (by
        fperm hmx))
    intro m hm
    let P_outer := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) e2 ⋆
      sfLocalCtxMem (st + 168#64) lh2 ln2 pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indC2 ⋆ sfNameGenMem (st + 192#64) ngPfx ng2 ⋆
      cell64 (st + 216#64) ni2 ⋆ array64 (st + 272#64) par2 ⋆ array64 (st + 2096#64) ta2
    have hPreRest : ∀ mX, (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels1
        resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
        nPInit1 nIdxInit1 mMaj1 mC1 nMin1 nAdd1 tmpFv1
        indices1 minors1 added1 seen1 ti1 ui1 bU1 uV1 vV1 xs1 rules1 stCap F ⋆ P_outer) mX →
          q ∈ mX :=
      fun mX hmX => hFr3 q 1 (by simp [AllocMap.insert]) mX (by
        dsimp only [P_outer, F_mid] at hmX ⊢; fperm hmX)
    exact v2IndStRest_mem_equiv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hPreRest m
      (by dsimp only [P_outer]; unfold v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm)

/-- Helper to update `v2IndTcPre` after modifying fields/arrays in `v2IndPosExtraMem` /
`v2IndStRestMem` without changing `H`, `ext`, `envData`, `td`, `lctxNodes`, or the bag. -/
theorem v2_stFull_tcPre_upd {st rt pool envRaw stRaw hooks lparams nparams indType indName origTy
    ctors nctors ngPfx : BitVec 64}
    {lh ln indC1 indC2 ng1 ng2 ni1 ni2 : BitVec 64} {e1 e2 : BitVec 32}
    {par1 par2 ta1 ta2 : List (BitVec 64)}
    {levels1 levels2 resLvl1 resLvl2 elimLvl1 elimLvl2 recNm1 recNm2 : BitVec 64}
    {isNz1 isNz2 isImp1 isImp2 isK1 isK2 hasPrj1 hasPrj2 hasEta1 hasEta2 hasLE1 hasLE2
      isRec1 isRec2 : BitVec 32}
    {nPInit1 nPInit2 nIdxInit1 nIdxInit2 mMaj1 mMaj2 mC1 mC2 nMin1 nMin2 nAdd1 nAdd2
      tmpFv1 tmpFv2 : BitVec 64}
    {indices1 indices2 minors1 minors2 added1 added2 seen1 seen2 ti1 ti2 ui1 ui2
      bU1 bU2 uV1 uV2 vV1 vV2 xs1 xs2 rules1 rules2 : List (BitVec 64)}
    {stCap : Nat} {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag}
    {F : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hp : par2.length = par1.length) (hta : ta2.length = ta1.length)
    (h1 : indices2.length = indices1.length) (h2 : minors2.length = minors1.length)
    (h3 : added2.length = added1.length) (h4 : seen2.length = seen1.length)
    (h5 : ti2.length = ti1.length) (h6 : ui2.length = ui1.length)
    (h7 : bU2.length = bU1.length) (h8 : uV2.length = uV1.length)
    (h9 : vV2.length = vV1.length) (h10 : xs2.length = xs1.length)
    (h11 : rules2.length = rules1.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln e1 H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName indC1 ngPfx ng1 ni1 par1 ta1
        (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels1
          resLvl1 elimLvl1 recNm1 isNz1 isImp1 isK1 hasPrj1 hasEta1 hasLE1 isRec1
          nPInit1 nIdxInit1 mMaj1 mC1 nMin1 nAdd1 tmpFv1
          indices1 minors1 added1 seen1 ti1 ui1 bU1 uV1 vV1 xs1 rules1 stCap F)) m1)
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln e2 H ext envData td
        (v2IndPosExtraMem st pool nparams indName indC2 ngPfx ng2 ni2 par2 ta2
          (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels2
            resLvl2 elimLvl2 recNm2 isNz2 isImp2 isK2 hasPrj2 hasEta2 hasLE2 isRec2
            nPInit2 nIdxInit2 mMaj2 mC2 nMin2 nAdd2 tmpFv2
            indices2 minors2 added2 seen2 ti2 ui2 bU2 uV2 vV2 xs2 rules2 stCap F))) m2) :
    v2IndTcPre st rt pool envRaw stRaw lh ln e2 H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName indC2 ngPfx ng2 ni2 par2 ta2
        (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels2
          resLvl2 elimLvl2 recNm2 isNz2 isImp2 isK2 hasPrj2 hasEta2 hasLE2 isRec2
          nPInit2 nIdxInit2 mMaj2 mC2 nMin2 nAdd2 tmpFv2
          indices2 minors2 added2 seen2 ti2 ui2 bU2 uV2 vV2 xs2 rules2 stCap F)) m2 := by
  have ⟨a, b, c, d, e, f, g, h, i, hSp, _, _⟩ := hPre
  have hSp2 := v2_stFull_split_upd (lh2 := lh) (ln2 := ln) (e2 := e2) (indC2 := indC2)
    (ng2 := ng2) (ni2 := ni2) (levels2 := levels2) (resLvl2 := resLvl2) (elimLvl2 := elimLvl2)
    (recNm2 := recNm2) (isNz2 := isNz2) (isImp2 := isImp2) (isK2 := isK2) (hasPrj2 := hasPrj2)
    (hasEta2 := hasEta2) (hasLE2 := hasLE2) (isRec2 := isRec2) (nPInit2 := nPInit2)
    (nIdxInit2 := nIdxInit2) (mMaj2 := mMaj2) (mC2 := mC2) (nMin2 := nMin2) (nAdd2 := nAdd2)
    (tmpFv2 := tmpFv2) hp hta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hSp
  have hFr2 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln e2 H ext envData td
      (v2IndPosExtraMem st pool nparams indName indC2 ngPfx ng2 ni2 par2 ta2
        (v2IndStRestMem st stRaw hooks lparams indType origTy ctors nctors levels2
          resLvl2 elimLvl2 recNm2 isNz2 isImp2 isK2 hasPrj2 hasEta2 hasLE2 isRec2
          nPInit2 nIdxInit2 mMaj2 mC2 nMin2 nAdd2 tmpFv2
          indices2 minors2 added2 seen2 ti2 ui2 bU2 uV2 vV2 xs2 rules2 stCap F))) :=
    fun q cc hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
      hSp2 q cc hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  exact ⟨a, b, c, d, e, f, g, h, i, hSp2, hFr2, hm2⟩

/-- Bag-update identity when appending element `x` at index `n < arr.length` of an array prefix. -/
theorem v2_bagOfArrPrefix_set_append {n : Nat} {arr : List (BitVec 64)} {x : BitVec 64}
    (hn : n < arr.length) :
    ∀ q, v2BagOfArrPrefix (n + 1) (arr.set n x) q =
      bagAdd (v2BagOfOptPtr x) (v2BagOfArrPrefix n arr) q := by
  induction n generalizing arr with
  | zero =>
    cases arr with
    | nil => simp at hn
    | cons a as =>
      intro q; simp only [List.set, v2BagOfArrPrefix, bagAdd, bagEmpty]
  | succ k ih =>
    cases arr with
    | nil => simp at hn
    | cons a as =>
      intro q
      simp only [List.set, v2BagOfArrPrefix, bagAdd]
      have h1 := ih (arr := as) (by simp at hn; omega) q
      simp only [bagAdd] at h1; omega

/-! ## 2. Pure `v2ForallArity`, `v2FvarInLctx`, `lps.length` Bound, & Pigeonhole Lemmas -/

/-- Number of leading `forallE` binders in a pure `LkExpr`. -/
@[expose] def v2ForallArity : LkExpr → Nat
  | .forallE _ _ b _ => 1 + v2ForallArity b
  | _ => 0

/-- Instantiating a `bvar` with an `.fvar` preserves `v2ForallArity` identically! -/
theorem v2ForallArity_instPure (e : LkExpr) (off : Nat) (fid : LkName) :
    v2ForallArity (e.instantiatePure off [.fvar fid] false) = v2ForallArity e := by
  induction e generalizing off with
  | bvar i =>
    unfold LkExpr.instantiatePure; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · simp only [List.length_cons, List.length_nil, Nat.zero_add] at *
        have hrel : i - off = 0 := by omega
        simp only [hrel, List.getD_cons_zero]
        split <;> simp [LkExpr.liftLooseBVarsPure, v2ForallArity]
      · rfl
  | forallE n t b bi _ ihb =>
    unfold LkExpr.instantiatePure; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    simp only [v2ForallArity, ihb (off + 1)]
  | _ => rfl

/-- Membership of `fvarId = fid` in a tracked `LiveLctxChainMemSafe H lctxNodes lh`. -/
@[expose] def v2FvarInLctx (H : LkHeapMap) (lctxNodes : List (BitVec 64)) (fid : LkName) : Prop :=
  ∃ p dp np : BitVec 64, p ∈ lctxNodes ∧
    LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
    LiveLctxEntryMemSafe H dp fid

/-- `v2FvarInLctx` is monotone under `LkHeapLeOn` on reachable nodes from `lh`. -/
theorem v2FvarInLctx_mono {H H' : LkHeapMap} {R : BitVec 64 → Prop}
    {lctxNodes : List (BitVec 64)} {lh : BitVec 64} {fid : LkName}
    (hle : LkHeapLeOn (HeapReach H R) H H')
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hLhR : lh ≠ 1#64 → HeapReach H R lh)
    (hMem : v2FvarInLctx H lctxNodes fid) :
    v2FvarInLctx H' lctxNodes fid := by
  have hNodeReach : ∀ {ns : List (BitVec 64)} {cur : BitVec 64},
      LiveLctxChainMemSafe H ns cur → (cur ≠ 1#64 → HeapReach H R cur) →
      ∀ q ∈ ns, HeapReach H R q := by
    intro ns cur hc
    induction hc with
    | nil => intro _ q hq; cases hq
    | @cons p dp np rest fid0 _ hc0 _ hrest ih =>
      intro hr q hq
      have hpNe1 : p ≠ 1#64 := fun h => by
        have hs := hc0.2.1; rw [h] at hs; simp [isTaggedScalar] at hs
      have hpR : HeapReach H R p := hr hpNe1
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact hpR
      · exact ih (fun _ => TwoZoneReach.step hpR (Or.inl ⟨0, [dp, np], _, hc0, by simp⟩)) q hqr
  rcases hMem with ⟨p, dp, np, hpIn, hc, hent⟩
  have hpR : HeapReach H R p := hNodeReach hLctx hLhR p hpIn
  have hc' : LkTwoZoneCtor H' LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) :=
    lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hpR hc
  have hdpR : HeapReach H R dp := TwoZoneReach.step hpR (Or.inl ⟨0, [dp, np], _, hc, by simp⟩)
  have hent' : LiveLctxEntryMemSafe H' dp fid :=
    liveLctxEntryMemSafe_mono_on hle v2Step hdpR hent
  exact ⟨p, dp, np, hpIn, hc', hent'⟩

/-- Extract an `i64` object field cell + `TwoZoneEdge` + `lkCtorGetSpec` + `lkFieldGetSpec`
from any tracked live `LkTwoZoneCtor`. -/
theorem v2_ctor_obj_cell64 {rt p : BitVec 64} {H : LkHeapMap} {tg : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {k : Nat}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tg objs sc) (hk : k < objs.length)
    (hkFit : objs.length * 8 < 2 ^ 64) :
    TwoZoneEdge H LkPersistMap.empty p (objs[k]'hk) ∧
    (∀ m, LkLiveHeapInv rt H m →
      ∃ R, (cell64 (p + BitVec.ofNat 64 (8 + k * 8)) (objs[k]'hk) ⋆ R) m) ∧
    (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (objs[k]'hk, ()) m →
      lkFieldGetSpec k (p, ()) m Q X) ∧
    (k < 2 ^ 32 → ∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (objs[k]'hk, ()) m →
      lkCtorGetSpec (p, BitVec.ofNat 32 k, ()) m Q X) := by
  have hed : TwoZoneEdge H LkPersistMap.empty p (objs[k]'hk) :=
    Or.inl ⟨tg, objs, sc, hc, List.getElem_mem hk⟩
  have hCell : ∀ m, LkLiveHeapInv rt H m →
      ∃ R, (cell64 (p + BitVec.ofNat 64 (8 + k * 8)) (objs[k]'hk) ⋆ R) m := by
    intro m hinv
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; simp only [LkObjPayload.atPtr] at hm
      have hsp := array64_split_idx (a := p + 8#64) (xs := objs) (i := k) hk hkFit (by fperm hm)
      obtain ⟨mC, mR, hu, hd, hmC, _⟩ := sep_iff.mp hsp
      have hOff : p + 8#64 + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (8 + k * 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      exact ⟨Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, by rw [← hOff]; exact hmC, rfl⟩⟩
    · cases hp
  refine ⟨hed, hCell, fun m hinv Q X hq => ?_, fun hk32 m hinv Q X hq => ?_⟩
  · obtain ⟨R, hR⟩ := hCell m hinv; exact ⟨objs[k]'hk, R, hR, hq⟩
  · obtain ⟨R, hR⟩ := hCell m hinv
    have hOff : p + 8#64 + (BitVec.setWidth 64 (BitVec.ofNat 32 k) <<< 3) =
        p + BitVec.ofNat 64 (8 + k * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk32,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      omega
    exact ⟨objs[k]'hk, R, by rw [hOff]; exact hR, hq⟩

/-- Extract a single scalar byte from `LkTwoZoneCtor` (`lk_ctor_get_uint8` / `lkScalarU8GetSpec`).
-/
theorem v2_ctor_scalar_u8 {rt p : BitVec 64} {H : LkHeapMap} {tg : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {k : Nat}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tg objs sc) (hk : k < sc.length)
    (hFit : objs.length * 8 + sc.length < 2 ^ 64) :
    ∀ m, LkLiveHeapInv rt H m → ∀ Q X,
      Q ((BitVec.ofNat 8 (sc[k]'hk).toNat).setWidth 32, ()) m →
      lkScalarU8GetSpec (objs.length * 8 + k) (p, ()) m Q X := by
  intro m hinv Q X hq
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; simp only [LkObjPayload.atPtr] at hm
    have hSplit1 : sc = sc.take k ++ ([sc[k]'hk] ++ sc.drop (k + 1)) := by
      have h1 := List.take_append_drop k sc
      have h2 : sc.drop k = sc[k]'hk :: sc.drop (k + 1) := List.drop_eq_getElem_cons hk
      rw [h2] at h1; exact h1.symm
    have hLenT : (sc.take k).length = k := List.length_take_of_le (by omega)
    have hcell8 : ∀ (a : BitVec 64) (b : UInt8),
        bytes a [b] = cell (t := i8) a (BitVec.ofNat 8 b.toNat) := by
      intro a b; funext m1; have hlt : b.toNat < 256 := b.toBitVec.isLt
      have hx : Int.toBytes 1 (BitVec.ofNat 8 b.toNat).toInt = [b] := by
        change [UInt8.ofNat ((BitVec.ofNat 8 b.toNat).toInt % 256).toNat] = [b]
        have hMod : ((BitVec.ofNat 8 b.toNat).toInt % 256).toNat = b.toNat := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          split <;> omega
        rw [hMod, UInt8.ofNat_toNat]
      change bytes a [b] m1 = Eq ((Int.toBytes 1 (BitVec.ofNat 8 b.toNat).toInt).At a) m1
      rw [hx]; rfl
    have happ1 := bytes_append_split (p + BitVec.ofNat 64 (8 + objs.length * 8))
      (sc.take k) ([sc[k]'hk] ++ sc.drop (k + 1)) k hLenT (by simp; omega)
    have happ2 := bytes_append_split
      (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k)
      [sc[k]'hk] (sc.drop (k + 1)) 1 rfl (by simp; omega)
    rw [hSplit1] at hm
    rw [happ1] at hm
    rw [happ2] at hm
    rw [hcell8] at hm
    have hOff : p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 k =
        p + BitVec.ofNat 64 (8 + (objs.length * 8 + k)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 8 + objs.length * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; congr 1; omega
    exact ⟨BitVec.ofNat 8 (sc[k]'hk).toNat, _, by rw [← hOff]; fperm hm, hq⟩
  · cases hp

private theorem v2_cb_liveHeapInv_wf {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) : LkHeapWf H := by
  rcases hinv with ⟨F0, hsep⟩
  obtain ⟨m1, m2, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
  exact fun p o hp => ⟨(hwf p o hp).1, (hwf p o hp).2.1⟩

private theorem v2_cb_liveHeapInv_align {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ p o, H p = some o → p.toNat % 16 = 0 := by
  rcases hinv with ⟨F0, hsep⟩
  obtain ⟨m1, m2, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
  exact fun p o hp => (hwf p o hp).2.2.1

/-- Convert `LiveLctxChainMemSafe H lctxNodes lh` into `lkLctxChainAt (LiveNatIn H) m`,
returning a matching `List LkLctxNode` whose entries preserve `hashVal = fvarName.hash`,
`declPtr ≠ 0#64`, `LiveLctxEntryMemSafe H nd.declPtr nd.fvarName`, and `HeapReach` from `lh`! -/
theorem v2_lctxChain_to_at {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {lctxNodes : List (BitVec 64)} {lh : BitVec 64},
      LiveLctxChainMemSafe H lctxNodes lh →
      ∃ lNodes : List LkLctxNode,
        (lh = 1#64 → lNodes = []) ∧
        lkLctxChainAt (LiveNatIn H) m lNodes lh ∧
        (∀ nd ∈ lNodes, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64 ∧
          LiveLctxEntryMemSafe H nd.declPtr nd.fvarName ∧
          HeapReach H (rcSupp (v2BagOfOptPtr lh)) nd.declPtr) ∧
        (∀ fid, v2FvarInLctx H lctxNodes fid → ∃ nd ∈ lNodes, nd.fvarName = fid) := by
  intro lctxNodes lh hc
  induction hc with
  | nil =>
    refine ⟨[], fun _ => rfl, Or.inr (by decide), (fun _ h => by cases h),
      (fun fid h => by rcases h with ⟨_, _, _, hmem, _⟩; cases hmem)⟩
  | @cons p dp np rest fid0 hnot hc0 hent0 hrest ih =>
    obtain ⟨lRest, hNilRest, hAtRest, hAllRest, hMemRest⟩ := ih
    have ⟨hpNe, hpNs, hC0⟩ := hc0
    have ⟨hed0, hCell0, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hc0 (k := 0) (by simp) (by simp)
    have ⟨hed1, hCell1, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hc0 (k := 1) (by simp) (by simp)
    have hHashCell : ∃ R1, (cell64 (p + 24#64) fid0.hash ⋆ R1) m := by
      obtain ⟨hdr, R0, _, hoth, _, hm⟩ := liveCtor_sep hinv hc0
      have hOff : p + BitVec.ofNat 64 (8 + [dp, np].length * 8) = p + 24#64 := by
        simp only [List.length_cons, List.length_nil]
      have hB : bytes (p + BitVec.ofNat 64 (8 + [dp, np].length *
        8)) (scalarToBytes i64 fid0.hash) =
          cell64 (p + 24#64) fid0.hash := by rw [hOff]; rfl
      rw [hB] at hm; exact ⟨_, by fperm hm⟩
    have hEntryInfo : ∃ fidp, dp ≠ 0#64 ∧
        (∃ R3, (cell64 (dp + 16#64) fidp ⋆ R3) m) ∧ LiveNameIn H fidp fid0 ∧
        (∀ f, LiveLctxEntryMemSafe H dp f → LiveNameIn H fidp f) := by
      have hSame : ∀ {fp1 fp2 : BitVec 64} {sc1 sc2 : List UInt8} {a1 b1 c1 a2 b2 c2 : BitVec 64}
          {t1 t2 : List (BitVec 64)},
          LkTwoZoneCtor H LkPersistMap.empty dp 0 ([a1, fp1, b1, c1] ++ t1) sc1 ∨
          LkTwoZoneCtor H LkPersistMap.empty dp 1 ([a1, fp1, b1, c1] ++ t1) sc1 →
          LkTwoZoneCtor H LkPersistMap.empty dp 0 ([a2, fp2, b2, c2] ++ t2) sc2 ∨
          LkTwoZoneCtor H LkPersistMap.empty dp 1 ([a2, fp2, b2, c2] ++ t2) sc2 → fp1 = fp2 := by
        intro fp1 fp2 sc1 sc2 a1 b1 c1 a2 b2 c2 t1 t2 h1 h2
        have hE1 : ∃ o, H dp = some o ∧ o.pay = .ctor ([a1, fp1, b1, c1] ++ t1) sc1 := by
          rcases h1 with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩ | ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_,
            hpe, _⟩⟩
          · exact ⟨o, ho, hp⟩
          · cases hpe
          · exact ⟨o, ho, hp⟩
          · cases hpe
        have hE2 : ∃ o, H dp = some o ∧ o.pay = .ctor ([a2, fp2, b2, c2] ++ t2) sc2 := by
          rcases h2 with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hpe, _⟩⟩ | ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_,
            hpe, _⟩⟩
          · exact ⟨o, ho, hp⟩
          · cases hpe
          · exact ⟨o, ho, hp⟩
          · cases hpe
        obtain ⟨o1, ho1, hp1⟩ := hE1; obtain ⟨o2, ho2, hp2⟩ := hE2
        rw [ho1] at ho2; cases ho2; rw [hp1] at hp2
        injection hp2 with hL _; simp only [List.cons_append] at hL
        exact (List.cons.inj (List.cons.inj hL).2).1
      rcases hent0 with ⟨ip, fp, up, tp, _, _, _, _, hcd, _, hf, _, _⟩ |
                        ⟨ip, fp, up, tp, vp, _, _, _, _, hcd, _, hf, _, _, _⟩
      · have ⟨_, hC1, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 1) (by simp) (by simp)
        refine ⟨fp, hcd.1, hC1 m hinv, hf, fun f hfEnt => ?_⟩
        rcases hfEnt with ⟨_, fp2, _, _, _, _, _, _, hcd2, _, hf2, _, _⟩ |
                          ⟨_, fp2, _, _, _, _, _, _, _, hcd2, _, hf2, _, _, _⟩
        · have hEq := hSame (t1 := []) (t2 := []) (Or.inl (by simpa using hcd2)) (Or.inl (by
            simpa using hcd))
          rwa [← hEq]
        · have hEq := hSame (t1 := [_]) (t2 := []) (Or.inr (by simpa using hcd2)) (Or.inl (by
            simpa using hcd))
          rwa [← hEq]
      · have ⟨_, hC1, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 1) (by simp) (by simp)
        refine ⟨fp, hcd.1, hC1 m hinv, hf, fun f hfEnt => ?_⟩
        rcases hfEnt with ⟨_, fp2, _, _, _, _, _, _, hcd2, _, hf2, _, _⟩ |
                          ⟨_, fp2, _, _, _, _, _, _, _, hcd2, _, hf2, _, _, _⟩
        · have hEq := hSame (t1 := []) (t2 := [vp]) (Or.inl (by simpa using hcd2)) (Or.inr (by
            simpa using hcd))
          rwa [← hEq]
        · have hEq := hSame (t1 := [_]) (t2 := [vp]) (Or.inr (by simpa using hcd2)) (Or.inr (by
            simpa using hcd))
          rwa [← hEq]
    obtain ⟨fidp, hdpNe, hFidCell, hFidLive, hFidSame⟩ := hEntryInfo
    let nd0 : LkLctxNode :=
      { hashVal := fid0.hash, declPtr := dp, fvarIdPtr := fidp, fvarName := fid0 }
    have hpRoot : HeapReach H (rcSupp (v2BagOfOptPtr p)) p :=
      TwoZoneReach.root (by
        simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hpNe]; simp only [bagSingle,
          ↓reduceIte]; omega)
    have hnpReach : HeapReach H (rcSupp (v2BagOfOptPtr p)) np := TwoZoneReach.step hpRoot hed1
    refine ⟨nd0 :: lRest, (fun hp1 => by rw [hp1] at hpNs; simp [isTaggedScalar] at hpNs),
      ⟨hpNe, hpNs, hHashCell, hCell0 m hinv, hFidCell,
      liveNameIn_to_lkNameMemAt hinv hFidLive, np, (hCell1 m hinv).choose,
      (hCell1 m hinv).choose_spec, hAtRest⟩, ?_, ?_⟩
    · intro nd hnd
      rcases List.mem_cons.mp hnd with rfl | hndr
      · exact ⟨rfl, hdpNe, hent0, TwoZoneReach.step hpRoot hed0⟩
      · obtain ⟨hh, hne, he, hr⟩ := hAllRest nd hndr
        refine ⟨hh, hne, he, ?_⟩
        cases hrest with
        | nil => simp [hNilRest rfl] at hndr
        | cons _ hc2 _ _ =>
          have hLift : ∀ {q}, HeapReach H (rcSupp (v2BagOfOptPtr np)) q →
              HeapReach H (rcSupp (v2BagOfOptPtr p)) q := by
            intro q hq; induction hq with
            | root hr0 =>
              simp only [rcSupp, v2BagOfOptPtr] at hr0
              rw [ite_eq_right hc2.1] at hr0; simp only [bagSingle] at hr0
              split at hr0
              · subst_vars; exact hnpReach
              · omega
            | step _ hed ih => exact TwoZoneReach.step ih hed
          exact hLift hr
    · intro fid ⟨q, dq, nq, hqIn, hcq, hentq⟩
      rcases List.mem_cons.mp hqIn with rfl | hqr
      · have hEqFid : fid = fid0 := by
          have hdet := lkNameMemAt_det_of_wf (m := m) (v2_cb_liveHeapInv_wf hinv)
          have hDqEq : dq = dp := by
            rcases hc0 with ⟨_, _, ⟨o0, ho0, _, _, hp0⟩ | ⟨_, hpe, _⟩⟩
            · rcases hcq with ⟨_, _, ⟨oq, hoq, _, _, hpq⟩ | ⟨_, hpe, _⟩⟩
              · rw [ho0] at hoq; cases hoq; rw [hp0] at hpq
                injection hpq with hObjs _; injection hObjs with hDqEq _; exact hDqEq.symm
              · cases hpe
            · cases hpe
          subst hDqEq
          exact hdet _ _ _ (liveNameIn_to_lkNameMemAt hinv (hFidSame fid hentq))
            (liveNameIn_to_lkNameMemAt hinv hFidLive)
        exact ⟨nd0, List.mem_cons_self, hEqFid.symm⟩
      · obtain ⟨nd, hnd, hfn⟩ := hMemRest fid ⟨q, dq, nq, hqr, hcq, hentq⟩
        exact ⟨nd, List.mem_cons_of_mem _ hnd, hfn⟩

/-- Calling `lk_lctx_find_decl` on a `fid` with `v2FvarInLctx H lctxNodes fid` returns a NON-NULL
`dp` satisfying `LiveLctxEntryMemSafe H dp fid` and reachable from `lh`! -/
theorem v2_lctx_find_decl_of_mem {rt lctx lh ln pool fidP : BitVec 64} {H : LkHeapMap}
    {lctxNodes : List (BitVec 64)} {fid : LkName} {Rctx : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hLctxNe : lctx ≠ 0#64) (hinv : LkLiveHeapInv rt H m)
    (hPair : LkNatPairCompat (LiveNatIn H) m)
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hFid : LiveNameIn H fidP fid) (hMem : v2FvarInLctx H lctxNodes fid)
    (hm : (sfLocalCtxMem lctx lh ln pool ⋆ Rctx) m)
    (hQ : ∀ dp : BitVec 64, dp ≠ 0#64 → LiveLctxEntryMemSafe H dp fid →
      HeapReach H (rcSupp (v2BagOfOptPtr lh)) dp → Q (dp, ()) m) :
    lkLctxFindDeclSpec (lctx, fidP, ()) m Q (fun _ _ _ _ => False) := by
  have hFidNe : fidP ≠ 0#64 := v2_pos_liveName_ne_zero hFid
  dsimp only [lkLctxFindDeclSpec]
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hLctxNe h; exact hFidNe h)]
  obtain ⟨lNodes, _, hAt, hAll, hHas⟩ := v2_lctxChain_to_at hinv hLctx
  refine ⟨LiveNatIn H, fid, lh, ln, pool, lNodes, Rctx, hPair,
    lkNameMemAt_det_of_wf (v2_cb_liveHeapInv_wf hinv), liveNameIn_to_lkNameMemAt hinv hFid,
    by unfold sfLocalCtxMem at hm; unfold lkLocalCtxMem; fperm hm, hAt, ?_⟩
  have hLk : ∀ (ns : List LkLctxNode),
      (∀ nd ∈ ns, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64 ∧
        LiveLctxEntryMemSafe H nd.declPtr nd.fvarName ∧
        HeapReach H (rcSupp (v2BagOfOptPtr lh)) nd.declPtr) →
      (∃ nd ∈ ns, nd.fvarName = fid) →
      let dp := lkLctxChainLookup fid.hash fid ns
      dp ≠ 0#64 ∧ LiveLctxEntryMemSafe H dp fid ∧ HeapReach H (rcSupp (v2BagOfOptPtr lh)) dp := by
    intro ns; induction ns with
    | nil => intro _ ⟨_, h, _⟩; cases h
    | cons nd rest ih =>
      intro hall ⟨nd', hnd', hfn'⟩
      have hnd := hall nd List.mem_cons_self
      unfold lkLctxChainLookup
      by_cases hh : nd.hashVal = fid.hash
      · rw [ite_eq_left hh]
        by_cases heq : (nd.fvarName == fid) = true
        · rw [ite_eq_left heq]
          have hfe : nd.fvarName = fid := beq_iff_eq.mp heq
          subst hfe; exact ⟨hnd.2.1, hnd.2.2.1, hnd.2.2.2⟩
        · rw [ite_eq_right heq]
          have hne : nd.fvarName ≠ fid := fun h => heq (beq_iff_eq.mpr h)
          rcases List.mem_cons.mp hnd' with rfl | hr
          · exact absurd hfn' hne
          · exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ⟨nd', hr, hfn'⟩
      · rw [ite_eq_right hh]
        rcases List.mem_cons.mp hnd' with rfl | hr
        · rw [hnd.1, hfn'] at hh; exact absurd rfl hh
        · exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ⟨nd', hr, hfn'⟩
  obtain ⟨hne, hent, hr⟩ := hLk lNodes hAll (hHas fid hMem)
  exact hQ _ hne hent hr

/-- Calling `lk_lctx_get_type` on a `fid` with `v2FvarInLctx H lctxNodes fid` returns a live
`LkExpr` `tyP` reachable from `lh`! -/
theorem v2_lctx_get_type_of_mem {rt lctx lh ln pool fidP : BitVec 64} {H : LkHeapMap}
    {lctxNodes : List (BitVec 64)} {fid : LkName} {Rctx : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hLctxNe : lctx ≠ 0#64) (hinv : LkLiveHeapInv rt H m)
    (hPair : LkNatPairCompat (LiveNatIn H) m)
    (hLctx : LiveLctxChainMemSafe H lctxNodes lh)
    (hFid : LiveNameIn H fidP fid) (hMem : v2FvarInLctx H lctxNodes fid)
    (hm : (sfLocalCtxMem lctx lh ln pool ⋆ Rctx) m)
    (hQ : ∀ tyP tyE, LiveExprIn H tyP tyE →
      HeapReach H (rcSupp (v2BagOfOptPtr lh)) tyP → Q (tyP, ()) m) :
    lkLctxGetTypeSpec (lctx, fidP, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkLctxGetTypeSpec]
  refine v2_lctx_find_decl_of_mem hLctxNe hinv hPair hLctx hFid hMem hm fun dp hdpNe hent hdpR => ?_
  dsimp only; rw [ite_eq_right hdpNe]
  rcases hent with ⟨ip, fp, up, tp, _, _, tyE, _, hcd, _, _, _, hty⟩ |
                   ⟨ip, fp, up, tp, vp, _, _, tyE, _, hcd, _, _, _, hty, _⟩
  · have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 3) (by simp) (by simp)
    exact hGet (by decide) m hinv Q _ (hQ tp tyE hty (TwoZoneReach.step hdpR hed))
  · have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 3) (by simp) (by simp)
    exact hGet (by decide) m hinv Q _ (hQ tp tyE hty (TwoZoneReach.step hdpR hed))

/-- Calling `lk_ldecl_user_name` (`lkLdeclFieldSpec 2#32`) on `dp` with `LiveLctxEntryMemSafe H dp
fid`
returns a live `LkName` `unP` reachable via one edge from `dp`! -/
theorem v2_ldecl_user_name_of_entry {rt dp : BitVec 64} {H : LkHeapMap} {fid : LkName}
    {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hent : LiveLctxEntryMemSafe H dp fid)
    (hQ : ∀ unP un, LiveNameIn H unP un → TwoZoneEdge H LkPersistMap.empty dp unP → Q (unP, ()) m) :
    lkLdeclFieldSpec 2#32 (dp, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkLdeclFieldSpec]
  rcases hent with ⟨ip, fp, up, tp, _, un, _, _, hcd, _, _, hun, _⟩ |
                   ⟨ip, fp, up, tp, vp, _, un, _, _, hcd, _, _, hun, _, _⟩
  · have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 2) (by simp) (by simp)
    exact hGet (by decide) m hinv Q (fun _ _ _ _ => False) (hQ up un hun hed)
  · have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hcd (k := 2) (by simp) (by simp)
    exact hGet (by decide) m hinv Q (fun _ _ _ _ => False) (hQ up un hun hed)

private theorem v2_filter_ne_len_of_nodup {α : Type} [DecidableEq α] (a : α) :
    ∀ {xs : List α}, xs.Nodup → xs.length ≤ (xs.filter (fun x => decide (x ≠ a))).length + 1
  | [], _ => by simp
  | x :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := v2_filter_ne_len_of_nodup a hnd.2
    simp only [List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hfilt : rest.filter (fun y => decide (y ≠ x)) = rest :=
        List.filter_eq_self.mpr fun y hy => decide_eq_true (fun heq => hnd.1 (heq ▸ hy))
      rw [hfilt]; simp
    · simp only [decide_eq_true hxa, ↓reduceIte, List.length_cons]; omega

private theorem v2_nodup_nat_lt_len_le :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, xs, hnd, hlt => by
    let ys := xs.filter (fun x => decide (x ≠ N))
    have hndY : ys.Nodup := hnd.filter _
    have hltY : ∀ y ∈ ys, y < N := fun y hy => by
      have ⟨hmem, hne⟩ := List.mem_filter.mp hy
      have hltN := hlt y hmem; have hneN : y ≠ N := of_decide_eq_true hne; omega
    have hle := v2_nodup_nat_lt_len_le N ys hndY hltY
    have hlen := v2_filter_ne_len_of_nodup N hnd
    dsimp only [ys] at hle; omega

/-- Any `Nodup` list of live `LkName`s in a well-formed 16-byte-aligned heap has length
`≤ 2^60 + 1` (at most `1` `.anonymous` scalar + `2^60` aligned heap pointers)! -/
theorem v2_liveLps_nodup_len_le {rt lp : BitVec 64} {H : LkHeapMap} {lps : List LkName}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hlps : LiveLpsIn H lp lps) (hnd : lps.Nodup) :
    lps.length ≤ 2 ^ 60 + 1 := by
  have hDet := lkNameMemAt_det_of_wf (m := m) (v2_cb_liveHeapInv_wf hinv)
  have hAl := v2_cb_liveHeapInv_align hinv
  have hBuild : ∀ {xs : List LkName} {p : BitVec 64}, LiveLpsIn H p xs → xs.Nodup →
      ∃ ps : List (BitVec 64), ps.length = xs.length ∧ ps.Nodup ∧
        (∀ q ∈ ps, ∃ nm ∈ xs, LiveNameIn H q nm) := by
    intro xs; induction xs with
    | nil => intro _ _ _; exact ⟨[], rfl, List.nodup_nil, fun _ h => by cases h⟩
    | cons a as ih =>
      intro p hp hndX
      rw [List.nodup_cons] at hndX
      rcases hp with ⟨hpA, hpT, _, ha, htl⟩
      obtain ⟨ps, hlen, hpsNd, hpsMem⟩ := ih htl hndX.2
      have haNotIn : hpA ∉ ps := fun hin => by
        obtain ⟨nm, hnmIn, hnmL⟩ := hpsMem hpA hin
        have hEq := hDet a nm hpA (liveNameIn_to_lkNameMemAt hinv ha) (liveNameIn_to_lkNameMemAt
          hinv hnmL)
        exact hndX.1 (hEq ▸ hnmIn)
      refine ⟨hpA :: ps, by simp [hlen], List.nodup_cons.mpr ⟨haNotIn, hpsNd⟩, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨nm, hnmIn, hnmL⟩ := hpsMem q hqr
        exact ⟨nm, List.mem_cons_of_mem _ hnmIn, hnmL⟩
  obtain ⟨ps, hpsLen, hpsNd, hpsMem⟩ := hBuild hlps hnd
  have hAlign : ∀ q ∈ ps, q = 1#64 ∨ q.toNat % 16 = 0 := by
    intro q hq
    obtain ⟨nm, _, hnm⟩ := hpsMem q hq
    cases nm with
    | anonymous => exact Or.inl hnm
    | str _ _ =>
      rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _, _⟩
      · exact Or.inr (hAl _ _ ho)
      · cases hpe
    | num _ _ =>
      rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hpe, _⟩⟩, _, _⟩
      · exact Or.inr (hAl _ _ ho)
      · cases hpe
  let ps' := ps.filter (fun q => decide (q ≠ 1#64))
  have hnd' : ps'.Nodup := hpsNd.filter _
  have hAl' : ∀ q ∈ ps', q.toNat % 16 = 0 := fun q hq => by
    have ⟨h1, h2⟩ := List.mem_filter.mp hq
    exact (hAlign q h1).resolve_left (of_decide_eq_true h2)
  have hDivNd : ∀ {qs : List (BitVec 64)}, qs.Nodup → (∀ q ∈ qs, q.toNat % 16 = 0) →
      (qs.map (fun q => q.toNat / 16)).Nodup := by
    intro qs; induction qs with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hndQ halQ
      rw [List.nodup_cons] at hndQ
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hin => ?_, ih hndQ.2 (fun x hx => halQ x (List.mem_cons_of_mem _ hx))⟩
      obtain ⟨b, hbIn, hEq⟩ := List.mem_map.mp hin
      have ha16 := halQ a List.mem_cons_self
      have hb16 := halQ b (List.mem_cons_of_mem _ hbIn)
      have hab : b = a := BitVec.eq_of_toNat_eq (by omega)
      exact hndQ.1 (hab ▸ hbIn)
  have hdivNd := hDivNd hnd' hAl'
  have hlt : ∀ x ∈ ps'.map (fun q => q.toNat / 16), x < 2 ^ 60 := fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; have := q.isLt; omega
  have hle := v2_nodup_nat_lt_len_le (2 ^ 60) (ps'.map (fun q => q.toNat / 16)) hdivNd hlt
  simp only [List.length_map] at hle
  have hlen1 := v2_filter_ne_len_of_nodup 1#64 hpsNd
  dsimp only [ps'] at hle; omega

/-- Exact inverse of `lkNatDecBytes` (used solely to prove `lkNatDecBytes` injectivity). -/
@[expose] def v2NatOfDecBytes (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0

theorem v2NatOfDecBytes_append (xs ys : List UInt8) :
    v2NatOfDecBytes (xs ++ ys) =
      ys.foldl (fun acc b => acc * 10 + (b.toNat - 48)) (v2NatOfDecBytes xs) := by
  unfold v2NatOfDecBytes; exact List.foldl_append

theorem v2NatOfDecBytes_lkNatDecBytes (n : Nat) : v2NatOfDecBytes (lkNatDecBytes n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold lkNatDecBytes
    by_cases h10 : n < 10
    · rw [ite_eq_left h10]; unfold v2NatOfDecBytes
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      have hU : (UInt8.ofNat (48 + n)).toNat = 48 + n := by
        simp [UInt8.toNat_ofNat]; omega
      rw [hU]; omega
    · rw [ite_eq_right h10, v2NatOfDecBytes_append, ih (n / 10) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have hU : (UInt8.ofNat (48 + n % 10)).toNat = 48 + n % 10 := by
        simp [UInt8.toNat_ofNat]; omega
      rw [hU]; omega

/-- `lkNatDecBytes` is strictly injective on `Nat`. -/
theorem v2_lkNatDecBytes_inj {m n : Nat} (h : lkNatDecBytes m = lkNatDecBytes n) : m = n := by
  have := congrArg v2NatOfDecBytes h
  rwa [v2NatOfDecBytes_lkNatDecBytes, v2NatOfDecBytes_lkNatDecBytes] at this

/-- Candidate fresh universe-parameter names generated by `lk_v2_ind_check_flags_and_elim`:
`0 ↦ "u"`, `k + 1 ↦ "u_" ++ decimal(k + 1)`. -/
@[expose] def v2ElimCandName : Nat → LkName
  | 0 => LkName.str .anonymous [0x75]
  | k + 1 => (LkName.str .anonymous [0x75]).appendAfter ((95 : UInt8) :: lkNatDecBytes (k + 1))

theorem v2ElimCandName_succ (k : Nat) :
    v2ElimCandName (k + 1) = .str .anonymous ([0x75, 95] ++ lkNatDecBytes (k + 1)) := by
  unfold v2ElimCandName LkName.appendAfter LkName.modifyBase LkName.appendAfterCore
  simp only [List.cons_append, List.nil_append]
  rfl

/-- All candidate universe-parameter names `v2ElimCandName i` are pairwise distinct! -/
theorem v2ElimCandName_inj {i j : Nat} (h : v2ElimCandName i = v2ElimCandName j) : i = j := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j' =>
      rw [v2ElimCandName_succ] at h; unfold v2ElimCandName at h
      have hlen := congrArg (fun x => match x with | .str _ bs => bs.length | _ => 0) h
      simp at hlen
  | succ i' =>
    cases j with
    | zero =>
      rw [v2ElimCandName_succ] at h; unfold v2ElimCandName at h
      have hlen := congrArg (fun x => match x with | .str _ bs => bs.length | _ => 0) h
      simp at hlen
    | succ j' =>
      rw [v2ElimCandName_succ, v2ElimCandName_succ] at h
      injection h with _ hbs
      have hdec := List.append_cancel_left hbs
      have := v2_lkNatDecBytes_inj hdec; omega

/-- Pigeonhole theorem: for ANY finite `lps : List LkName`, there exists `target ≤ lps.length`
such that `v2ElimCandName target ∉ lps`! -/
theorem v2_elimCand_exists_fresh (lps : List LkName) :
    ∃ target : Nat, target ≤ lps.length ∧ v2ElimCandName target ∉ lps := by
  refine Classical.byContradiction fun hAll => ?_
  have hIn : ∀ k ≤ lps.length, v2ElimCandName k ∈ lps := fun k hk =>
    Classical.byContradiction fun hnot => hAll ⟨k, hk, hnot⟩
  have hSubLen : ∀ (xs ys : List LkName), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
    xs.length ≤ ys.length := by
    intro xs; induction xs with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
      intro ys hnd hsub
      rw [List.nodup_cons] at hnd
      have haIn : a ∈ ys := hsub a List.mem_cons_self
      let ys' := ys.filter (fun y => decide (y ≠ a))
      have hsub' : ∀ x ∈ rest, x ∈ ys' := fun x hx =>
        List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem _ hx),
          decide_eq_true (fun heq => hnd.1 (heq ▸ hx))⟩
      have hlt : ys'.length < ys.length := by
        have : ∀ (zs : List LkName), a ∈ zs → (zs.filter (fun y =>
          decide (y ≠ a))).length < zs.length := by
          intro zs; induction zs with
          | nil => intro h; cases h
          | cons z zrest ihz =>
            intro hmem; simp only [List.filter_cons]
            by_cases hza : z = a
            · subst hza; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                ↓reduceIte]
              have hleZ : (zrest.filter (fun y => decide (y ≠ z))).length ≤ zrest.length :=
                List.length_filter_le _ _
              simp only [List.length_cons]; exact Nat.lt_succ_of_le hleZ
            · simp only [decide_eq_true hza, ↓reduceIte, List.length_cons]
              rcases List.mem_cons.mp hmem with rfl | hr
              · exact absurd rfl hza
              · have := ihz hr; omega
        exact this ys haIn
      have := ih ys' hnd.2 hsub'
      simp only [List.length_cons]; omega
  let cands := (List.range (lps.length + 1)).map v2ElimCandName
  have hcNd : cands.Nodup :=
    List.Pairwise.map v2ElimCandName (fun _ _ hne heq => hne (v2ElimCandName_inj heq))
      List.nodup_range
  have hcIn : ∀ x ∈ cands, x ∈ lps := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hIn k (by have := List.mem_range.mp hk; omega)
  have hle := hSubLen cands lps hcNd hcIn
  simp only [cands, List.length_map, List.length_range] at hle; omega

/-! ## 3. Pure Heap-Object Extractors (`expr`, `sort`, `fvar`, `level`, `cinfo`, `liveObj`) -/

/-- `lk_expr_has_loose_bvars` safety on any live `LkExpr`. -/
theorem v2_expr_has_loose_bvars_spec {rt e : BitVec 64} {H : LkHeapMap} {eE : LkExpr}
    {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE)
    (hQ : ∀ r : BitVec 32, Q (r, ()) m) :
    lkExprHasLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hdr, R, hm⟩ := v2_liveExpr_objDataAt hinv he
  exact ⟨hdr, eE.data, R, hm, hQ _⟩

/-- Extract `uP` (`LiveLevelIn H uP u`, `u.DepthBounded`, `TwoZoneEdge`, `lkCtorGetSpec 0`)
from `LiveExprIn H se (.sort u)`. -/
theorem v2_sort_level_get {rt se : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    (he : LiveExprIn H se (.sort u)) :
    ∃ uP : BitVec 64, LiveLevelIn H uP u ∧ u.DepthBounded ∧
      TwoZoneEdge H LkPersistMap.empty se uP ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (uP, ()) m → lkCtorGetSpec (se, 0#32, ()) m Q X) := by
  rcases he with ⟨uP, hc, hu, hdb⟩
  have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hc (k := 0) (by simp) (by simp)
  exact ⟨uP, hu, hdb, hed, fun m hinv Q X hq => hGet (by decide) m hinv Q X hq⟩

/-- Extract `fidP` (`LiveNameIn H fidP fid`, `TwoZoneEdge`, `lkCtorGetSpec 0`) from
`LiveExprIn H fv (.fvar fid)`. -/
theorem v2_fvar_id_get {rt fv : BitVec 64} {H : LkHeapMap} {fid : LkName}
    (he : LiveExprIn H fv (.fvar fid)) :
    ∃ fidP : BitVec 64, LiveNameIn H fidP fid ∧ TwoZoneEdge H LkPersistMap.empty fv fidP ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (fidP, ()) m → lkCtorGetSpec (fv, 0#32, ()) m Q X) := by
  rcases he with ⟨fidP, hc, hfid⟩
  have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hc (k := 0) (by simp) (by simp)
  exact ⟨fidP, hfid, hed, fun m hinv Q X hq => hGet (by decide) m hinv Q X hq⟩

/-- Extract `isTaggedScalar`, `lkObjTagSpec`, and (when `.param nm`) `nmP` from `LiveLevelIn H uP
u`. -/
theorem v2_level_param_info {rt uP : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    (hu : LiveLevelIn H uP u) :
    uP ≠ 0#64 ∧
    (u = .zero → uP = 1#64 ∧ isTaggedScalar uP = true) ∧
    (∀ nm, u = .param nm → isTaggedScalar uP = false ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (4#32, ()) m → lkObjTagSpec (uP, ()) m Q X) ∧
      ∃ nmP : BitVec 64, LiveNameIn H nmP nm ∧ TwoZoneEdge H LkPersistMap.empty uP nmP ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (nmP, ()) m → lkCtorGetSpec (uP, 0#32,
          ()) m Q X)) := by
  cases u with
  | zero =>
    have h1 : uP = 1#64 := hu
    exact ⟨by rw [h1]; decide, fun _ => ⟨h1, by rw [h1]; decide⟩, fun _ h => by cases h⟩
  | param nm =>
    rcases hu with ⟨nmP, hc, hnm⟩
    have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hc (k := 0) (by simp) (by simp)
    refine ⟨hc.1, (fun h => by cases h), fun nm' heq => ?_⟩
    cases heq
    refine ⟨hc.2.1, fun m hinv Q X hq => ?_, nmP, hnm, hed, fun m hinv Q X hq => hGet (by
      decide) m hinv Q X hq⟩
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hm
      exact ⟨o.hdr, _, by fperm hm, by
        have hEq : o.hdr.tag.setWidth 32 = 4#32 := BitVec.eq_of_toNat_eq (by
          simp [BitVec.toNat_setWidth, ht])
        rwa [hEq]⟩
    · cases hp
  | succ _ => rcases hu with ⟨_, hc, _⟩; exact ⟨hc.1, (fun h => by cases h), (fun _ h => by
      cases h)⟩
  | max _ _ | imax _ _ => rcases hu with ⟨_, _, hc, _⟩; exact ⟨hc.1, (fun h => by
      cases h), (fun _ h => by cases h)⟩
  | mvar _ => rcases hu with ⟨_, hc, _⟩; exact ⟨hc.1, (fun h => by cases h), (fun _ h => by
      cases h)⟩

/-- Extract `lpP` (`lk_cinfo_lparams`) and `tyP` (`lk_cinfo_type`) from any live `LkConstInfo`. -/
theorem v2_cinfo_lparams_type_get {rt ci : BitVec 64} {H : LkHeapMap} {ciV : LkConstInfo}
    (hci : LiveCInfoIn H ci ciV) :
    ∃ (lpP tyP : BitVec 64),
      LiveLpsIn H lpP ciV.toConstantVal.levelParams ∧
      LiveExprIn H tyP ciV.toConstantVal.type ∧
      (∀ R, HeapReach H R ci → HeapReach H R lpP ∧ HeapReach H R tyP) ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (lpP, ()) m → lkCinfoCValFieldSpec 1 (ci, ()) m Q X) ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (tyP, ()) m → lkCinfoCValFieldSpec 2 (ci,
        ()) m Q X) := by
  have hOf : ∀ {tg : Nat} {vp cv : BitVec 64} {objs : List (BitVec 64)} {sc : List UInt8}
      {vobjs : List (BitVec 64)} {vsc : List UInt8} {vtg : Nat} {cval : LkConstantVal},
      LkTwoZoneCtor H LkPersistMap.empty ci tg (vp :: objs) sc →
      LkTwoZoneCtor H LkPersistMap.empty vp vtg (cv :: vobjs) vsc →
      LkConstantVal.Realizes H LkPersistMap.empty cval cv →
      (vp :: objs).length * 8 < 2 ^ 64 → (cv :: vobjs).length * 8 < 2 ^ 64 →
      ∃ (lpP tyP : BitVec 64),
        LiveLpsIn H lpP cval.levelParams ∧ LiveExprIn H tyP cval.type ∧
        (∀ R, HeapReach H R ci → HeapReach H R lpP ∧ HeapReach H R tyP) ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (lpP, ()) m → lkCinfoCValFieldSpec 1 (ci, ()) m Q X) ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (tyP, ()) m → lkCinfoCValFieldSpec 2 (ci,
          ()) m Q X) := by
    intro tg vp cv objs sc vobjs vsc vtg cval hciC hvC hcv hfit1 hfit2
    rcases hcv with ⟨np, lpP, tyP, hcvC, _, hlp, hty⟩
    have ⟨hed1, hC1, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hciC (k := 0) (by simp) hfit1
    have ⟨hed2, hC2, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hvC (k := 0) (by simp) hfit2
    have ⟨hedL, hCL, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcvC (k := 1) (by simp) (by simp)
    have ⟨hedT, hCT, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcvC (k := 2) (by simp) (by simp)
    refine ⟨lpP, tyP, hlp, hty, fun R hr => ?_, fun m hinv Q X hq => ?_, fun m hinv Q X hq => ?_⟩
    · have hcvR := TwoZoneReach.step (TwoZoneReach.step hr hed1) hed2
      exact ⟨TwoZoneReach.step hcvR hedL, TwoZoneReach.step hcvR hedT⟩
    · obtain ⟨R1, h1⟩ := hC1 m hinv; obtain ⟨R2, h2⟩ := hC2 m hinv; obtain ⟨R3, h3⟩ := hCL m hinv
      exact ⟨vp, cv, lpP, R1, R2, R3, h1, h2, h3, hq⟩
    · obtain ⟨R1, h1⟩ := hC1 m hinv; obtain ⟨R2, h2⟩ := hC2 m hinv; obtain ⟨R3, h3⟩ := hCT m hinv
      exact ⟨vp, cv, tyP, R1, R2, R3, h1, h2, h3, hq⟩
  cases ciV with
  | axInfo v =>
    rcases hci with ⟨vp, hciC, cv, hvC, hcv⟩; exact hOf hciC hvC hcv (by simp) (by simp)
  | defnInfo v =>
    rcases hci with ⟨vp, hciC, cv, _, _, _, hvC, hcv, _⟩; exact hOf hciC hvC hcv (by simp) (by simp)
  | thmInfo v =>
    rcases hci with ⟨vp, hciC, cv, _, _, hvC, hcv, _⟩; exact hOf hciC hvC hcv (by simp) (by simp)
  | opaqueInfo v =>
    rcases hci with ⟨vp, hciC, cv, _, _, hvC, hcv, _⟩; exact hOf hciC hvC hcv (by simp) (by simp)
  | quotInfo v =>
    rcases hci with ⟨vp, hciC, cv, hvC, hcv⟩; exact hOf hciC hvC hcv (by simp) (by simp)
  | inductInfo v =>
    rcases hci with ⟨vp, hciC, _, cv, _, _, _, _, _, hvC, hcv, _⟩; exact hOf hciC hvC hcv (by
      simp) (by simp)
  | ctorInfo v =>
    rcases hci with ⟨vp, hciC, cv, _, _, _, _, hvC, hcv, _⟩; exact hOf hciC hvC hcv (by simp) (by
      simp)
  | recInfo v =>
    rcases hci with ⟨vp, hciC, cv, _, _, _, _, _, _, hvC, hcv, _⟩; exact hOf hciC hvC hcv (by
      simp) (by simp)

theorem v2_liveName_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    exact Or.inr (Or.inr ⟨o, ho⟩); cases hp

theorem v2_liveLps_liveObj {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : p ≠ 0#64 ∧ LkLiveObjAtH H p := by
  cases lps with
  | nil => rw [h]; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  | cons _ _ =>
    rcases h with ⟨_, _, ⟨h0, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    exact ⟨h0, Or.inr (Or.inr ⟨o, ho⟩)⟩; cases hp

theorem v2_liveLevel_liveObj {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : p ≠ 0#64 ∧ LkLiveObjAtH H p := by
  have hC : ∀ {tg objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tg objs sc →
      p ≠ 0#64 ∧ LkLiveObjAtH H p := by
    intro tg objs sc ⟨h0, _, ho⟩
    rcases ho with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact ⟨h0, Or.inr (Or.inr ⟨o, ho⟩)⟩; cases hp
  cases u with
  | zero => rw [h]; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  | succ _ | param _ | mvar _ => rcases h with ⟨_, hc, _⟩; exact hC hc
  | max _ _ | imax _ _ => rcases h with ⟨_, _, hc, _⟩; exact hC hc

theorem v2_liveLevels_liveObj {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLevelsIn H p us) : p ≠ 0#64 ∧ LkLiveObjAtH H p := by
  cases us with
  | nil => rw [h]; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  | cons _ _ =>
    rcases h with ⟨_, _, ⟨h0, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    exact ⟨h0, Or.inr (Or.inr ⟨o, ho⟩)⟩; cases hp

theorem v2_liveCInfo_liveObj {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 ∧ LkLiveObjAtH H p := by
  have hC : ∀ {tg objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tg objs sc →
      p ≠ 0#64 ∧ LkLiveObjAtH H p := by
    intro tg objs sc ⟨h0, _, ho⟩
    rcases ho with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact ⟨h0, Or.inr (Or.inr ⟨o, ho⟩)⟩; cases hp
  cases ci <;> (rcases h with ⟨_, hc, _⟩; exact hC hc)

theorem v2_opt_reach_or_scalar {H : LkHeapMap} {p : BitVec 64} {R : Bag}
    (hMem : ∀ q, v2BagOfOptPtr p q ≤ R q) :
    p = 0#64 ∨ isTaggedScalar p = true ∨ HeapReach H (rcSupp R) p := by
  by_cases h0 : p = 0#64
  · exact Or.inl h0
  · right; right; refine TwoZoneReach.root ?_
    have h1 := hMem p; simp only [v2BagOfOptPtr] at h1; rw [ite_eq_right h0] at h1
    simp only [bagSingle, ↓reduceIte] at h1; unfold rcSupp; omega

/-! ## 4. Uniform `v2IndTcPre` Step Combinators for TC, Lctx, & Env -/

theorem v2_st_tc_check_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {tmpErr : BitVec 32} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hCheck : Γ.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (heE : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hlp : LiveLpsIn H lp lps)
    (hlpR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) lp)
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach (H, ext) (H', ext')
        (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
        (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F mF → q ∈ mF) →
      (r = 0#64 → tmpErr' ≠ 0#32) → (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr' H' ext' envData td' lctxNodes
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_v2_ind_tc_check" [i64, i64, i64] [i64] (st, e, lp, ()) m Q (fun _ _ _ _ => False) := by
  apply hCheck
  refine ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxNodes, rest, eE, lps, F,
    hPre, heE, heR, hlp, hlpR, fun r tmpErr' H' ext' td' m' hPost h0 h1 => ?_⟩
  have ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, _, _, _, _, _⟩ := hPre
  have ⟨hPres, hEnv', hTc', hAr', hNg', hLctx', hInv', hSplit', hFr', hm'⟩ := hPost
  have hInvS : v2HeapInv H' (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    have hEq : bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      lh) rest))) =
        bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r)
          rest))) := by
      funext q; simp only [bagAdd]; omega
    exact hEq ▸ hInv'
  exact hQ r tmpErr' H' ext' td' m' hPres h0 h1
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg', hLctx', hInvS, hSplit', hFr', hm'⟩

theorem v2_st_tc_infer_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {tmpErr : BitVec 32} {e : BitVec 64} {eE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hInfer : Γ.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (heE : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach (H, ext) (H', ext')
        (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
        (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F mF → q ∈ mF) →
      (r = 0#64 → tmpErr' ≠ 0#32) → (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ rE, LiveExprIn H' r rE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr' H' ext' envData td' lctxNodes
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_v2_ind_tc_infer" [i64, i64] [i64] (st, e, ()) m Q (fun _ _ _ _ => False) := by
  apply hInfer
  refine ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxNodes, rest, eE, F,
    hPre, heE, heR, fun r tmpErr' H' ext' td' m' hPost h0 h1 => ?_⟩
  have ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, _, _, _, _, _⟩ := hPre
  have ⟨hPres, hEnv', hTc', hAr', hNg', hLctx', hInv', hSplit', hFr', hm'⟩ := hPost
  have hInvS : v2HeapInv H' (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    have hEq : bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      lh) rest))) =
        bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r)
          rest))) := by
      funext q; simp only [bagAdd]; omega
    exact hEq ▸ hInv'
  exact hQ r tmpErr' H' ext' td' m' hPres h0 h1
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg', hLctx', hInvS, hSplit', hFr', hm'⟩

theorem v2_st_tc_ensure_sort_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {tmpErr : BitVec 32} {e : BitVec 64} {eE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hSort : Γ.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (heE : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach (H, ext) (H', ext')
        (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
        (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F mF → q ∈ mF) →
      (r = 0#64 → tmpErr' ≠ 0#32) → (r ≠ 0#64 → tmpErr' = 0#32 ∧ ∃ uE, LiveExprIn H' r (.sort uE)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr' H' ext' envData td' lctxNodes
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_v2_ind_tc_ensure_sort" [i64, i64] [i64] (st, e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSort
  refine ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxNodes, rest, eE, F,
    hPre, heE, heR, fun r tmpErr' H' ext' td' m' hPost h0 h1 => ?_⟩
  have ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, _, _, _, _, _⟩ := hPre
  have ⟨hPres, hEnv', hTc', hAr', hNg', hLctx', hInv', hSplit', hFr', hm'⟩ := hPost
  have hInvS : v2HeapInv H' (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    have hEq : bagAdd (v2BagOfOptPtr r) (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
      lh) rest))) =
        bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r)
          rest))) := by
      funext q; simp only [bagAdd]; omega
    exact hEq ▸ hInv'
  exact hQ r tmpErr' H' ext' td' m' hPres h0 h1
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg', hLctx', hInvS, hSplit', hFr', hm'⟩

theorem v2_st_tc_is_def_eq_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {tmpErr : BitVec 32} {t s : BitVec 64} {tE sE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hDeq : Γ.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (htE : LiveExprIn H t tE)
    (htR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) t)
    (hsE : LiveExprIn H s sE)
    (hsR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) s)
    (hQ : ∀ (res : BitVec 32) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkDecodePreservesReach (H, ext) (H', ext')
        (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
        (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr' F mF → q ∈ mF) →
      (res = 0#32 ∨ res = 1#32) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr' H' ext' envData td' lctxNodes rest F m' →
      Q (res, ()) m') :
    Γ "lk_v2_ind_tc_is_def_eq" [i64, i64, i64] [i32] (st, t, s, ()) m Q (fun _ _ _ _ => False) := by
  apply hDeq
  refine ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, envData, td, lctxNodes, rest, tE, sE, F,
    hPre, htE, htR, hsE, hsR, fun res tmpErr' H' ext' td' m' hPost hres => ?_⟩
  have ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, _, _, _, _, _⟩ := hPre
  have ⟨hPres, hEnv', hTc', hAr', hNg', hLctx', hInv', hSplit', hFr', hm'⟩ := hPost
  have hInvS : v2HeapInv H' (bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    rest))) := by
    have hEq : bagAdd (v2BagOfOptPtr 0#64) (bagAdd td'.bag (bagAdd envData.bag (bagAdd
      (v2BagOfOptPtr lh) rest))) =
        bagAdd td'.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)) := by
      funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
    exact hEq ▸ hInv'
  exact hQ res tmpErr' H' ext' td' m' hPres hres
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg', hLctx', hInvS, hSplit', hFr', hm'⟩

/-- Full `lk_v2_ind_mk_local_for` step over `v2IndTcPre` + `v2IndPosExtraMem` exposing the EXACT
`lctxNodes'` extension (`lh' = lh` on OOM, `lctxNodes' = lh' :: lctxNodes` with `fid` on success)!
-/
theorem v2_st_mk_local_step {Γ : Env} {st rt pool envRaw stRaw lh ln : BitVec 64}
    {tmpErr : BitVec 32} {nparams indName indConst ngPfx ngIdx nindices piExpr : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)}
    {rest : Bag} {pfxNm un : LkName} {dom body : LkExpr} {bi : LkBinderInfo}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMk : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgLe : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hPi : LiveExprIn H piExpr (.forallE un dom body bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag rest))) piExpr)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta F) m)
    (hQ : ∀ (fv : BitVec 64) (H' : LkHeapMap) (lh' ln' ngIdx' : BitVec 64)
        (lctxNodes' : List (BitVec 64)) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd td.bag (bagAdd envData.bag rest)))))) H H' →
      (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) →
      (fv = 0#64 → lh' = lh ∧ lctxNodes' = lctxNodes) →
      (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧
        lctxNodes' = lh' :: lctxNodes ∧ v2FvarInLctx H' lctxNodes' fid) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr H' ext envData td lctxNodes'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta F) m' →
      Q (fv, ()) m') :
    Γ "lk_v2_ind_mk_local_for" [i64, i64] [i64] (st, piExpr, ()) m Q (fun _ _ _ _ => False) := by
  apply hMk
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSplit, hFr, hm⟩ := hPre
  let Rbase := bagAdd td.bag (bagAdd envData.bag rest)
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr
      ngPfx) rest))) =
        bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase) := by
      funext q; unfold Rbase bagAdd; omega
    exact hEq ▸ hInv
  let F_mk := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw
  refine ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, Rbase, lctxNodes, pfxNm, un, dom, body, bi, F_mk,
    hLctxNe, hNgNe, hNgLe, hLctx, hPfx, hPi, hPiR, hInvS,
    fun q c hq mx hmx => hFr q c hq mx (by
      dsimp only [F_mk] at hmx; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      fperm hmx),
    by dsimp only [F_mk]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
    fun fv H' lh' ln' ngIdx' lctxNodes' m' hle hng hLctx' hInv' hfv hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx)
      Rbase)) =
        bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; unfold Rbase bagAdd; omega
    exact hEq ▸ hInv'
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv''.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv''.1.1
      (hle.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Rbase, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hSplit' := v2_pos_split_upd (lh2 := lh') (ln2 := ln') (e2 := tmpErr) (ng2 := ngIdx')
    (ta2 := ta) rfl hSplit
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr H' ext envData
    td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta F)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
      hSplit' q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr H' ext envData td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta F))
          m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by dsimp only [F_mk] at hm'; fperm hm' :
        (td.mem (H, ext) stRaw rt pool envRaw ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
           cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
           array64 (st + 2096#64) ta ⋆ F ⋆ envData.mem (H, ext) envRaw)) m')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
  exact hQ fv H' lh' ln' ngIdx' lctxNodes' m' hle hng hfv.1
    (fun hne => have ⟨fid, dp, hfvE, hEqN, hc, hent⟩ := hfv.2 hne
      ⟨fid, hfvE, hEqN, lh', dp, lh, by rw [hEqN]; exact List.mem_cons_self, hc, hent⟩)
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSplit', hFr', hm''⟩

/-- `lk_env_contains` read-only step over `v2IndTcPre`. -/
theorem v2_st_env_contains_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm : BitVec 64}
    {tmpErr : BitVec 32} {nmV : LkName} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hCont : Γ.Has "lk_env_contains" v2EnvContainsSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (hNm : LiveNameIn H nm nmV)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest))) nm)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    Γ "lk_env_contains" [i64, i64, i64] [i32] (pool, envRaw, nm, ()) m Q (fun _ _ _ _ =>
      False) := by
  apply hCont
  have ⟨_, _, _, hEnv, _, _, _, _, hInv, _, _, hm⟩ := hPre
  have hInvS : v2HeapInv H (bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
    rest))) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
        bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest)) := by
      funext q; simp only [bagAdd]; omega
    exact hEq ▸ hInv
  exact ⟨rt, H, ext, bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest), nmV, envData,
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr F ⋆ td.mem (H, ext) stRaw rt pool envRaw,
    hEnv, hNm, hNmR, hInvS, by unfold v2IndTcSliceMem at hm; fperm hm, hQ⟩

/-- `lk_env_find_rt` read-only step over `v2IndTcPre`. -/
theorem v2_st_env_find_rt_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm : BitVec 64}
    {tmpErr : BitVec 32} {nmV : LkName} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hFind : Γ.Has "lk_env_find_rt" v2EnvFindRtSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext envData td lctxNodes rest F m)
    (hNm : LiveNameIn H nm nmV)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest))) nm)
    (hQ : ∀ ci : BitVec 64,
      (ci = 0#64 ∨ ∃ ciV, LiveCInfoIn H ci ciV ∧ HeapReach H (rcSupp envData.bag) ci) →
      Q (ci, ()) m) :
    Γ "lk_env_find_rt" [i64, i64, i64, i64] [i64] (rt, pool, envRaw, nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hFind
  have ⟨_, _, _, hEnv, _, _, _, _, hInv, _, _, hm⟩ := hPre
  have hInvS : v2HeapInv H (bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
    rest))) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
        bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest)) := by
      funext q; simp only [bagAdd]; omega
    exact hEq ▸ hInv
  exact ⟨H, ext, bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest), nmV, envData,
    v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr F ⋆ td.mem (H, ext) stRaw rt pool envRaw,
    hEnv, hNm, hNmR, hInvS, by unfold v2IndTcSliceMem at hm; fperm hm, hQ⟩

/-- Helper showing `v2ExtFramedSplit` survives `lk_env_add_const` (updating `ext → ext'` and
`envData → envData'`). -/
theorem v2_split_of_env_add {ext ext' : AllocMap} {stRaw envRaw : BitVec 64}
    {envData envData' : LkDecodeEnvData} {td : LkDecodeTcStateData} {F_outer : Mem 64 → Prop}
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td F_outer)
    (hNew : ∀ q c, ext' q = some c →
      (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
      ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) :
    v2ExtFramedSplit ext' 0#64 stRaw envRaw envData' td F_outer := by
  intro q c hq'
  rcases hNew q c hq' with ⟨hne, rfl⟩ | ⟨hNotOld, hq⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, rfl⟩)))
  · rcases hSp q c hq with h | h | h | ⟨hne, rfl⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd rfl (hNotOld hne)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- `LkDecodeTcStateData.mem` survives any `(HA, extA) → (HB, extB)` that preserves all
`extA` entries whose addresses live inside `td.mem` (e.g., `lk_env_add_const`). -/
theorem v2_tc_mem_mono_ext {td : LkDecodeTcStateData} {stRaw rt pool envRaw : BitVec 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap} {m : Mem 64}
    (hKeep : ∀ q c, (∀ mT, td.mem (HA, extA) stRaw rt pool envRaw mT → q ∈ mT) →
      extA q = some c → extB q = some c)
    (h : td.mem (HA, extA) stRaw rt pool envRaw m) :
    td.mem (HB, extB) stRaw rt pool envRaw m := by
  have hCellBase : ∀ {a v : BitVec 64} {mx : Mem 64}, cell64 a v mx → a ∈ mx := by
    intro a v mx hm
    have h1 : mx = (Int.toBytes 8 v.toInt).At a := hm.symm
    rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
    simp [BitVec.sub_self, Int.toBytes_length]
  have hMap : ∀ {d : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
      (∀ q c, (∀ mD, d.mem (HA, extA) p mD → q ∈ mD) → extA q = some c → extB q = some c) →
      d.mem (HA, extA) p mx → d.mem (HB, extB) p mx := by
    intro d p mx hK hmD; unfold LkDecodeExprMapData.mem at hmD ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hmD ⊢; exact hmD
    · rw [ite_eq_right hes] at hmD ⊢
      cases htok : d.tokEs with
      | none => simp only [htok] at hmD ⊢
      | some c =>
        simp only [htok] at hmD ⊢
        rcases hmD with ⟨h1, h2, hrl, hmem⟩
        have hesIn : ∀ mD, d.mem (HA, extA) p mD → d.es ∈ mD := fun mD hm => by
          unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hes] at hm
          simp only [htok] at hm; rcases hm with ⟨hslen, _, hlive, hsep⟩
          have hsep' : ((lkExprMapSlotsMem d.es d.slots ⋆
              lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) c) ⋆
              lkExprMapMem p d.es d.cap d.len) mD := by fperm hsep
          exact sep_mem_of_left hsep' fun mS hS => by
            cases hs : d.slots with
            | nil =>
              have hcap0 : d.cap.toNat = 0 := by rw [← hslen, hs]; rfl
              rw [hs, hcap0] at hS; simp only [lkExprMapSlotsMem, Nat.zero_mul] at hS
              have h16 := hlive.2.2.2.1
              dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
              simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
              exact region_mem_base (by omega) hS
            | cons s tl =>
              rw [hs] at hS
              exact sep_mem_of_left (P := cell64 d.es s.key)
                (by unfold lkExprMapSlotsMem LkExprMapSlot.atPtr at hS; fperm hS)
                fun _ => hCellBase
        exact ⟨h1, h2, ⟨hK d.es c hesIn hrl.1, hrl.2⟩, hmem⟩
  have hPset : ∀ {d : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
      (∀ q c, (∀ mD, d.mem (HA, extA) p mD → q ∈ mD) → extA q = some c → extB q = some c) →
      d.mem (HA, extA) p mx → d.mem (HB, extB) p mx := by
    intro d p mx hK hmD; unfold LkDecodeExprPsetData.mem at hmD ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hmD ⊢; exact hmD
    · rw [ite_eq_right hes] at hmD ⊢
      cases htok : d.tokEs with
      | none => simp only [htok] at hmD ⊢
      | some c =>
        simp only [htok] at hmD ⊢
        rcases hmD with ⟨h1, h2, hrl, hmem⟩
        have hesIn : ∀ mD, d.mem (HA, extA) p mD → d.es ∈ mD := fun mD hm => by
          unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hes] at hm
          simp only [htok] at hm; rcases hm with ⟨hslen, _, hlive, hsep⟩
          have hsep' : ((lkExprPsetSlotsMem d.es d.slots ⋆
              lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) c) ⋆
              lkExprPsetMem p d.es d.cap d.len) mD := by fperm hsep
          exact sep_mem_of_left hsep' fun mS hS => by
            cases hs : d.slots with
            | nil =>
              have hcap0 : d.cap.toNat = 0 := by rw [← hslen, hs]; rfl
              rw [hs, hcap0] at hS; simp only [lkExprPsetSlotsMem, Nat.zero_mul] at hS
              have h16 := hlive.2.2.2.1
              dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
              simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
              exact region_mem_base (by omega) hS
            | cons s tl =>
              rw [hs] at hS
              exact sep_mem_of_left (P := cell64 d.es s.a)
                (by unfold lkExprPsetSlotsMem LkExprPsetSlot.atPtr at hS; fperm hS)
                fun _ => hCellBase
        exact ⟨h1, h2, ⟨hK d.es c hesIn hrl.1, hrl.2⟩, hmem⟩
  have hSepBoth : ∀ {P P' Q Q' : Mem 64 → Prop} {mx : Mem 64},
      (∀ m1, P m1 → P' m1) → (∀ m2, Q m2 → Q' m2) → (P ⋆ Q) mx → (P' ⋆ Q') mx := by
    intro P P' Q Q' mx hP hQ hm
    have h1 : (Q ⋆ P) mx := by rw [sep_comm]; exact hm
    have h2 : (Q' ⋆ P) mx := sep_mono hQ h1
    have h3 : (P ⋆ Q') mx := by rw [sep_comm]; exact h2
    exact sep_mono hP h3
  have hSubL : ∀ {P Q : Mem 64 → Prop} {mx : Mem 64},
      (P ⋆ Q) mx → (P ⋆ (fun _ => True)) mx :=
    fun hm => hSepBoth (fun _ h => h) (fun _ _ => trivial) hm
  have hPeelL : ∀ {P Q R : Mem 64 → Prop} {mx : Mem 64},
      ((P ⋆ Q) ⋆ R) mx → (P ⋆ (fun _ => True)) mx := by
    intro P Q R mx hm
    have h1 : (P ⋆ (Q ⋆ R)) mx := by rw [← sep_assoc]; exact hm
    exact hSubL h1
  have hPeelR : ∀ {P Q R : Mem 64 → Prop} {mx : Mem 64},
      ((P ⋆ Q) ⋆ R) mx → (Q ⋆ (fun _ => True)) mx := by
    intro P Q R mx hm
    have h1 : ((Q ⋆ P) ⋆ R) mx := sep_mono (fun _ hq => by rw [sep_comm]; exact hq) hm
    exact hPeelL h1
  have hKeepC : ∀ {P : Mem 64 → Prop},
      (∀ mT, td.mem (HA, extA) stRaw rt pool envRaw mT → (P ⋆ (fun _ => True)) mT) →
      ∀ q c, (∀ mD, P mD → q ∈ mD) → extA q = some c → extB q = some c :=
    fun hP q c hq hA => hKeep q c (fun mT hmT => sep_mem_of_left (hP mT hmT) (fun _ => hq _)) hA
  have hc0 : ∀ mx, td.c0.mem (HA, extA) (stRaw + 40#64) mx →
      td.c0.mem (HB, extB) (stRaw + 40#64) mx := fun _ hm => hMap (hKeepC fun _ hmT => by
    unfold LkDecodeTcStateData.mem at hmT
    exact hPeelR (hPeelL (hPeelL (hPeelL (hPeelL (hPeelL (hPeelL (hSubL hmT)))))))) hm
  have hc1 : ∀ mx, td.c1.mem (HA, extA) (stRaw + 64#64) mx →
      td.c1.mem (HB, extB) (stRaw + 64#64) mx := fun _ hm => hMap (hKeepC fun _ hmT => by
    unfold LkDecodeTcStateData.mem at hmT
    exact hPeelR (hPeelL (hPeelL (hPeelL (hPeelL (hPeelL (hSubL hmT))))))) hm
  have hc2 : ∀ mx, td.c2.mem (HA, extA) (stRaw + 88#64) mx →
      td.c2.mem (HB, extB) (stRaw + 88#64) mx := fun _ hm => hMap (hKeepC fun _ hmT => by
    unfold LkDecodeTcStateData.mem at hmT
    exact hPeelR (hPeelL (hPeelL (hPeelL (hPeelL (hSubL hmT)))))) hm
  have hc3 : ∀ mx, td.c3.mem (HA, extA) (stRaw + 112#64) mx →
      td.c3.mem (HB, extB) (stRaw + 112#64) mx := fun _ hm => hMap (hKeepC fun _ hmT => by
    unfold LkDecodeTcStateData.mem at hmT
    exact hPeelR (hPeelL (hPeelL (hPeelL (hSubL hmT))))) hm
  have hc4 : ∀ mx, td.c4.mem (HA, extA) (stRaw + 136#64) mx →
      td.c4.mem (HB, extB) (stRaw + 136#64) mx := fun _ hm => hMap (hKeepC fun _ hmT => by
    unfold LkDecodeTcStateData.mem at hmT
    exact hPeelR (hPeelL (hPeelL (hSubL hmT)))) hm
  have hs0 : ∀ mx, td.s0.mem (HA, extA) (stRaw + 160#64) mx →
      td.s0.mem (HB, extB) (stRaw + 160#64) mx := fun _ hm => hPset (hKeepC fun _ hmT => by
    unfold LkDecodeTcStateData.mem at hmT
    exact hPeelR (hPeelL (hSubL hmT))) hm
  have hs1 : ∀ mx, td.s1.mem (HA, extA) (stRaw + 184#64) mx →
      td.s1.mem (HB, extB) (stRaw + 184#64) mx := fun _ hm => hPset (hKeepC fun _ hmT => by
    unfold LkDecodeTcStateData.mem at hmT
    exact hPeelR (hSubL hmT)) hm
  unfold LkDecodeTcStateData.mem at h ⊢
  exact hSepBoth
    (fun _ => hSepBoth (fun _ => hSepBoth (fun _ => hSepBoth (fun _ => hSepBoth
      (fun _ => hSepBoth (fun _ => hSepBoth (fun _ => hSepBoth
        (fun _ x => x) hc0) hc1) hc2) hc3) hc4) hs0) hs1)
    (fun _ x => x) h

/-- `stRaw` is in the memory domain of `td.mem st stRaw rt pool envRaw`. -/
theorem v2_tc_stRaw_mem {td : LkDecodeTcStateData} {st : DecodeSt}
    {stRaw rt pool envRaw : BitVec 64} {m : Mem 64}
    (hm : td.mem st stRaw rt pool envRaw m) : stRaw ∈ m := by
  unfold LkDecodeTcStateData.mem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 stRaw rt ⋆ _) m) fun mx h => by
    have h1 : mx = (Int.toBytes 8 rt.toInt).At stRaw := h.symm
    rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
    simp [BitVec.sub_self, Int.toBytes_length]

/-! ### Polymorphic AST Projectors for Splitting Large WP Proofs -/

@[expose] def v2KLet {rs ts : List Ty} (v : Tup Val ts) :
    Expr Val Cont rs → Expr Val Cont rs
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ v) else .hlt
  | _ => .hlt

@[expose] def v2KLoad {rs : List Ty} {t : Ty} (v : Val t) :
    Expr Val Cont rs → Expr Val Cont rs
  | .load (t := t') _ k => if h : t' = t then k (h ▸ v) else .hlt
  | _ => .hlt

@[expose] def v2KStore {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .store _ _ k => k
  | _ => .hlt

@[expose] def v2KCall {rs bs : List Ty} (v : Tup Val bs) :
    Expr Val Cont rs → Expr Val Cont rs
  | .call (bs := bs') _ _ k => if h : bs' = bs then k (h ▸ v) else .hlt
  | _ => .hlt

@[expose] def v2KJnzT {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ t _ => t
  | _ => .hlt

@[expose] def v2KJnzE {rs : List Ty} : Expr Val Cont rs → Expr Val Cont rs
  | .jnz _ _ e => e
  | _ => .hlt

@[expose] def v2KGrpE {rs ts : List Ty} (J : Cont ts) :
    Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := s) _ k => if h : s = [ts] then k (h ▸ (J, ())) else .hlt
  | _ => .hlt

@[expose] def v2KGrpB0 {rs ts : List Ty} (L : Cont ts) (v : Tup Val ts) :
    Expr Val Cont rs → Expr Val Cont rs
  | .group (sig := s) bs _ =>
    if h : s = [ts] then (h ▸ (bs (h ▸ (L, ())))).get .here v else .hlt
  | _ => .hlt

end

#assert_std3 v2IndStRestMem
#assert_std3 v2IndStNoLhBag
#assert_std3 v2IndStLensOk
#assert_std3 v2IndStRest_mem_equiv
#assert_std3 v2_stFull_split_upd
#assert_std3 v2_stFull_tcPre_upd
#assert_std3 v2_bagOfArrPrefix_set_append
#assert_std3 v2ForallArity
#assert_std3 v2ForallArity_instPure
#assert_std3 v2FvarInLctx
#assert_std3 v2FvarInLctx_mono
#assert_std3 v2_ctor_obj_cell64
#assert_std3 v2_ctor_scalar_u8
#assert_std3 v2_lctxChain_to_at
#assert_std3 v2_lctx_find_decl_of_mem
#assert_std3 v2_lctx_get_type_of_mem
#assert_std3 v2_ldecl_user_name_of_entry
#assert_std3 v2_liveLps_nodup_len_le
#assert_std3 v2NatOfDecBytes
#assert_std3 v2NatOfDecBytes_append
#assert_std3 v2NatOfDecBytes_lkNatDecBytes
#assert_std3 v2_lkNatDecBytes_inj
#assert_std3 v2ElimCandName
#assert_std3 v2ElimCandName_succ
#assert_std3 v2ElimCandName_inj
#assert_std3 v2_elimCand_exists_fresh
#assert_std3 v2_expr_has_loose_bvars_spec
#assert_std3 v2_sort_level_get
#assert_std3 v2_fvar_id_get
#assert_std3 v2_level_param_info
#assert_std3 v2_cinfo_lparams_type_get
#assert_std3 v2_liveName_liveObj
#assert_std3 v2_liveLps_liveObj
#assert_std3 v2_liveLevel_liveObj
#assert_std3 v2_liveLevels_liveObj
#assert_std3 v2_liveCInfo_liveObj
#assert_std3 v2_opt_reach_or_scalar
#assert_std3 v2_st_tc_check_step
#assert_std3 v2_st_tc_infer_step
#assert_std3 v2_st_tc_ensure_sort_step
#assert_std3 v2_st_tc_is_def_eq_step
#assert_std3 v2_st_mk_local_step
#assert_std3 v2_st_env_contains_step
#assert_std3 v2_st_env_find_rt_step
#assert_std3 v2_split_of_env_add
#assert_std3 v2_tc_mem_mono_ext
#assert_std3 v2_tc_stRaw_mem
#assert_std3 v2KLet
#assert_std3 v2KLoad
#assert_std3 v2KStore
#assert_std3 v2KCall
#assert_std3 v2KJnzT
#assert_std3 v2KJnzE
#assert_std3 v2KGrpE
#assert_std3 v2KGrpB0

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
