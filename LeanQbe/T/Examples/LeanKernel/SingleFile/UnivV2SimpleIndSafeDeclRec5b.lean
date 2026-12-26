/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5cHead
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5b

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
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeDeclRec5c UnivV2SimpleIndSafeDeclRec5cHead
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
    throwError "SingleFile.UnivV2SimpleIndSafeDeclRec5b leaked arch imports: {arch.toList}"

public section

/-! ## 1. Continuation Extractor & Small Helpers -/

private theorem v2_dr_5ab_ctor_list_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {cs : List LkConstructor} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
    (hL : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) cs p) :
    LkListRealizes H' LkPersistMap.empty (LkConstructor.Realizes H' LkPersistMap.empty) cs p :=
  lkListRealizes_monoOn hle.to_lkHeapMonoOn v2Step
    (fun _ _ hR h => by
      rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
      have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
      have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
      exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hR hc,
        liveNameIn_mono_on hle v2Step (TwoZoneReach.step hR h1) hnm,
        liveExprIn_mono_on hle v2Step (TwoZoneReach.step hR h2) hty⟩)
    hp hL

private theorem v2_dr_5ab_cell64_as_arr (a v : BitVec 64) : array64 a [v] = cell64 a v := by
  funext m; simp [array64, sep_emp]

private theorem v2_dr_5ab_liveLevel_ne_zero {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : p ≠ 0#64 := by
  cases u with
  | zero => rw [h]; decide
  | succ _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | max _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | imax _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | param _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | mvar _ => rcases h with ⟨_, hc, _⟩; exact hc.1

private theorem v2_dr_5ab_liveLevel_liveObj {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : LkLiveObjAtH H p := by
  cases u with
  | zero => rw [h]; exact Or.inr (Or.inl (by decide))
  | succ _ =>
    rcases h with ⟨_, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp
  | max _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp
  | imax _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp
  | param _ =>
    rcases h with ⟨_, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp
  | mvar _ =>
    rcases h with ⟨_, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp

/-! ## 2. Pass 5b (`ih_str` + `lk_v2_ind_build_minor` loop) -/

private theorem v2_dr_5b_build_minor_step {Γ : Env} {Q : Post [i64]}
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices levels recNm mC1
      lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 ihStr cs cnstr lhI lnI ngI
      nMinI tmpFv1 : BitVec 64}
    {teI isK hasLE : BitVec 32}
    {params taI minI tiI uiI buI uvI vvI xsI indices1 added0 rulesArr0 lctxNI : List (BitVec 64)}
    {H0 H1 HI : LkHeapMap} {extI : AllocMap}
    {ed0 : LkDecodeEnvData} {tdI : LkDecodeTcStateData} {rest : Bag}
    {indNm pfxNm mCFid : LkName} {indConstE : LkExpr} {lvlUs : List LkLevel}
    {c0 : LkConstructor} {F : Mem 64 → Prop} {mI : Mem 64}
    (hBuildMinor : Γ.Has "lk_v2_ind_build_minor" (lkV2IndBuildMinorSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hTiNe : st + 2352#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (htaI : taI.length = 32) (hminI : minI.length = 64)
    (htiI : tiI.length = 16) (huiI : uiI.length = 16) (hbuI : buI.length = 64)
    (huvI : uvI.length = 64) (hvvI : vvI.length = 64) (hxsI : xsI.length = 32)
    (hngBound : ngI.toNat + 20000 ≤ 0xFFFFFFFF)
    (hArLo : nparams.toNat ≤ v2ForallArity c0.type)
    (hArHi : v2ForallArity c0.type ≤ nparams.toNat + 64)
    (hc0L : LkConstructor.Realizes HI LkPersistMap.empty c0 cnstr)
    (hcsRI : HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) cs)
    (hedCn : TwoZoneEdge HI LkPersistMap.empty cs cnstr)
    (hih0 : ihStr ≠ 0#64)
    (hihLI : LiveStrIn HI ihStr (v2ShortStrBytes 0x000000000068695F#64 3))
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indConst)
    (hLvls0 : LiveLevelsIn H0 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) levels)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (params[k]'hkl))
    (hmCL1 : LiveExprIn H1 mC1 (.fvar mCFid))
    (hmCR1 : HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC1)
    (hle0I : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 HI)
    (hle1I : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat
      indices1) (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H1 HI)
    (hTcI : v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI
      (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC1 nMinI tmpFv1 minI tiI uiI buI uvI vvI xsI
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) mI)
    (hPost : ∀ (mfv lh2 ln2 ng2 : BitVec 64) (te2 : BitVec 32)
      (ta2 ti2 ui2 bu2 uv2 vv2 xs2 lctxN2 : List (BitVec 64))
      (H3 : LkHeapMap) (ext3 : AllocMap) (td3 : LkDecodeTcStateData) (m3 : Mem 64),
      let Rpre := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))
      let RrestM := bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) rest)
      let RkeepM := bagAdd (v2BagOfOptPtr lhI) (bagAdd (v2BagOfOptPtr ngPfx) RrestM)
      ta2.length = 32 → ti2.length = 16 → ui2.length = 16 →
      bu2.length = 64 → uv2.length = 64 → vv2.length = 64 → xs2.length = 32 →
      ng2.toNat ≤ ngI.toNat + 20000 →
      LkHeapLeOn (HeapReach HI (rcSupp RkeepM)) HI H3 →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhI lnI teI
        (v2DrExtra st pool nparams indName indConst ngPfx ngI nindices levels recNm mC1 nMinI
          tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 isK hasLE
          params taI minI tiI uiI buI uvI vvI xsI indices1 added0 rulesArr0 F) mX → q ∈ mX) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → extI q = some c → ext3 q = some c) →
      (mfv = 0#64 → te2 ≠ 0#32) →
      (mfv ≠ 0#64 → ∃ mfvFid, LiveExprIn H3 mfv (.fvar mfvFid)) →
      v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H3 ext3 ed0 td3 lctxN2
        (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx) RrestM))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC1 nMinI tmpFv1 minI ti2 ui2 bu2 uv2 vv2 xs2
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArr0 F))) m3 →
      Q (mfv, ()) m3) :
    Γ "lk_v2_ind_build_minor" [i64, i64, i64] [i64] (st, cnstr, ihStr, ()) mI Q
      (fun _ _ _ _ => False) := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Rpre := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
    (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))
  let RbasePre := bagAdd Rpre Rbase
  let RrestM := bagAdd (v2BagOfOptPtr ihStr)
    (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) rest)
  let RkeepM := bagAdd (v2BagOfOptPtr lhI) (bagAdd (v2BagOfOptPtr ngPfx) RrestM)
  have hRbaseToKeep : ∀ q, rcSupp Rbase q → rcSupp RkeepM q := fun q hq => by
    simp only [rcSupp, RkeepM, RrestM, Rbase, bagAdd] at hq ⊢; omega
  have hRpreToKeep : ∀ q, rcSupp RbasePre q → rcSupp RkeepM q := fun q hq => by
    simp only [rcSupp, RkeepM, RrestM, RbasePre, Rpre, Rbase, bagAdd] at hq ⊢; omega
  have hTcI_bm : v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI
      (bagAdd (v2BagOfOptPtr ngPfx) RrestM)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC1 nMinI tmpFv1 minI tiI uiI buI uvI vvI xsI
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) mI :=
    v2_pos_tcPre_rebag (fun q => by simp only [RrestM, Rpre, bagAdd]; omega) hTcI
  have hPfxI := liveNameIn_mono_on hle0I v2Step
    (TwoZoneReach.root (by
      have hne : ngPfx ≠ 0#64 := by
        cases pfxNm with
        | anonymous => rw [hPfx0]; decide
        | str _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
        | num _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hPfx0
  apply hBuildMinor
  refine ⟨envRaw, stRaw, lhI, lnI, nparams, indName, indConst, ngPfx, ngI, nindices,
    levels, recNm, mC1, nMinI, tmpFv1, teI, params, taI, minI, tiI, uiI, buI, uvI, vvI,
    xsI, lctxNI, HI, extI, ed0, tdI, RrestM, indNm, pfxNm, mCFid, indConstE, lvlUs, c0,
    v2ShortStrBytes 0x000000000068695F#64 3,
    v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
      indices1 added0 rulesArr0 F,
    hNgNe, hTiNe, hUiNe, hnpLe, hniLe, hpL, htaI, hminI, htiI, huiI, hbuI, huvI, hvvI, hxsI,
    hngBound, hArLo, hArHi,
    hc0L, TwoZoneReach.step (heapReach_mono_roots hRbaseToKeep hcsRI) hedCn,
    hihLI, TwoZoneReach.root (by
      simp only [rcSupp, RrestM, bagAdd, v2BagOfOptPtr, hih0, ↓reduceIte, bagSingle]; omega),
    liveNameIn_mono_on hle0I v2Step hIndNmR0 hIndNm0,
    heapReach_mono_roots hRbaseToKeep (v2RMono hle0I hIndNmR0),
    liveExprIn_mono_on hle0I v2Step hIndCR0 hIndC0,
    heapReach_mono_roots hRbaseToKeep (v2RMono hle0I hIndCR0),
    liveLevelsIn_mono_on hle0I v2Step hLvlsR0 hLvls0,
    hLvlDb, heapReach_mono_roots hRbaseToKeep (v2RMono hle0I hLvlsR0),
    liveExprIn_mono_on hle1I v2Step hmCR1 hmCL1,
    heapReach_mono_roots hRpreToKeep (v2RMono hle1I hmCR1),
    hPfxI,
    (fun k hk hkl => by
      obtain ⟨fid, hfL0, hfR0⟩ := hPar0 k hk hkl
      exact ⟨fid, liveExprIn_mono_on hle0I v2Step hfR0 hfL0,
        heapReach_mono_roots hRbaseToKeep (v2RMono hle0I hfR0)⟩),
    hTcI_bm,
    fun mfv lh2 ln2 ng2 te2 ta2 ti2 ui2 bu2 uv2 vv2 xs2 lctxN2 H3 ext3 td3 m3
      hta2 hti2 hui2 hbu2 huv2 hvv2 hxs2 hng2Le hleI3 hKeepI3 hmfvErr hmfvOk hTc3 =>
      hPost mfv lh2 ln2 ng2 te2 ta2 ti2 ui2 bu2 uv2 vv2 xs2 lctxN2 H3 ext3 td3 m3
        hta2 hti2 hui2 hbu2 huv2 hvv2 hxs2 hng2Le hleI3 hKeepI3 (fun h0 => (hmfvErr h0).1)
        (fun hne => by obtain ⟨fid, hf, _, _⟩ := hmfvOk hne; exact ⟨fid, hf⟩) hTc3⟩

private theorem v2_dr_5b_store_minor_tcPre
    {st rt pool envRaw stRaw lh2 ln2 nparams indName indConst ngPfx ng2 nindices levels recNm
      mC1 nMinI tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 ihStr mfv : BitVec 64}
    {te2 isK hasLE : BitVec 32}
    {params ta2 minI ti2 ui2 bu2 uv2 vv2 xs2 indices1 added0 rulesArr0 lctxN2 : List (BitVec 64)}
    {H3 : LkHeapMap} {ext3 : AllocMap} {ed0 : LkDecodeEnvData} {td3 : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m3 m3s : Mem 64}
    (hminI : minI.length = 64) (hnMinLt : nMinI.toNat < minI.length)
    (hAddrMin : st + 528#64 + BitVec.ofNat 64 (8 * nMinI.toNat) = st + 528#64 + nMinI * 8#64)
    (hTc3 : v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H3 ext3 ed0 td3 lctxN2
      (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr ihStr)
          (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI)
            (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
              (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC1 nMinI tmpFv1 minI ti2 ui2 bu2 uv2 vv2 xs2
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m3)
    (hm3s : (cell64 (st + 528#64 + nMinI * 8#64) mfv ⋆
      array64 (st + 528#64) (minI.take nMinI.toNat) ⋆
      array64 (st + 528#64 + nMinI * 8#64 + 8#64) (minI.drop (nMinI.toNat + 1)) ⋆
      cell64 (st + 248#64) (nMinI + 1#64) ⋆
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext3 ⋆
       td3.mem (H3, ext3) stRaw rt pool envRaw ⋆ ed0.mem (H3, ext3) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 te2
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
           (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
            cell64 (st + 240#64) mC1 ⋆ cell64 (st + 264#64) tmpFv1 ⋆
            array64 (st + 2352#64) ti2 ⋆ array64 (st + 2480#64) ui2 ⋆
            array64 (st + 2608#64) bu2 ⋆ array64 (st + 3120#64) uv2 ⋆
            array64 (st + 3632#64) vv2 ⋆ array64 (st + 4144#64) xs2 ⋆
            v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArr0 F)))) m3s) :
    v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te2 H3 ext3 ed0 td3 lctxN2
      (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (bagAdd (v2BagOfArrPrefix (nMinI + 1#64).toNat (minI.set nMinI.toNat mfv))
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC1 (nMinI + 1#64) tmpFv1 (minI.set nMinI.toNat mfv)
          ti2 ui2 bu2 uv2 vv2 xs2
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m3s := by
  let min2 := minI.set nMinI.toNat mfv
  have hmin2L : min2.length = 64 := by simp [min2, hminI]
  have hSetMin : array64 (st + 528#64) min2 =
      (cell64 (st + 528#64 + nMinI * 8#64) mfv ⋆
       (array64 (st + 528#64) (minI.take nMinI.toNat) ⋆
        array64 (st + 528#64 + nMinI * 8#64 + 8#64) (minI.drop (nMinI.toNat + 1)))) := by
    have hlt2 : nMinI.toNat < min2.length := by simp [min2, hnMinLt]
    rw [array64_focus (st + 528#64) min2 hlt2, hAddrMin]
    simp [min2, List.take_set_of_le, List.drop_set_of_lt]
  have hBagApp : v2BagOfArrPrefix (nMinI + 1#64).toNat min2 =
      bagAdd (v2BagOfOptPtr mfv) (v2BagOfArrPrefix nMinI.toNat minI) := by
    have hEqN : (nMinI + 1#64).toNat = nMinI.toNat + 1 := by bv_omega
    rw [hEqN]; funext q
    exact v2_bagOfArrPrefix_set_append (arr := minI) (n := nMinI.toNat) (x := mfv) hnMinLt q
  exact v2_rec_full_tcPre_upd (lh2 := lh2) (ln2 := ln2) (ng2 := ng2) (mC2 := mC1)
    (nMin2 := nMinI + 1#64) (tf2 := tmpFv1) (nIdx2 := nIdxInit1) (mMaj2 := mMaj1)
    (nAdd2 := nAdd0) (e2 := te2) (ta2 := ta2) (min2 := min2) (ti2 := ti2)
    (ui2 := ui2) (bu2 := bu2) (uv2 := uv2) (vv2 := vv2) (xs2 := xs2)
    (idx2 := indices1) (add2 := added0) (rul2 := rulesArr0)
    rfl (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hTc3 hTc3.2.2.2.2.2.2.2.1
    (by
      have hEq : bagAdd td3.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
          (bagAdd (v2BagOfOptPtr mfv) (bagAdd (v2BagOfOptPtr ngPfx)
            (bagAdd (v2BagOfOptPtr ihStr)
              (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI)
                (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
                  (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))) rest)))))) =
          bagAdd td3.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
            (bagAdd (v2BagOfOptPtr ihStr)
              (bagAdd (bagAdd (v2BagOfArrPrefix (nMinI + 1#64).toNat min2)
                (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
                  (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
        funext q; rw [hBagApp]; simp only [bagAdd]; omega
      exact hEq ▸ hTc3.2.2.2.2.2.2.2.2.1)
    (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        rw [hSetMin]; unfold v2IndTcOuterMem v2IndPosExtraMem at hm3s; fperm hm3s)

private theorem v2_dr_5b_iter_minors_ok {HI H3 : LkHeapMap}
    {lhI ngPfx ihStr nMinI mfv : BitVec 64} {minI : List (BitVec 64)}
    {Rpre rest : Bag} {mfvFid : LkName}
    (hminI : minI.length = 64) (hnMinLt : nMinI.toNat < minI.length)
    (hmfv0 : mfv ≠ 0#64) (hmfvL : LiveExprIn H3 mfv (.fvar mfvFid))
    (hleI3 : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lhI)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihStr)
        (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) rest)))))) HI H3)
    (hMinOkI : ∀ k (_hk : k < nMinI.toNat) (hkl : k < minI.length),
      ∃ fid, LiveExprIn HI (minI[k]'hkl) (.fvar fid) ∧
        HeapReach HI (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (minI[k]'hkl)) :
    let min2 := minI.set nMinI.toNat mfv
    ∀ k (_hk : k < (nMinI + 1#64).toNat) (hkl : k < min2.length),
      ∃ fid, LiveExprIn H3 (min2[k]'hkl) (.fvar fid) ∧
        HeapReach H3 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix (nMinI + 1#64).toNat min2) Rpre)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (min2[k]'hkl) := by
  intro min2
  have hBagApp : v2BagOfArrPrefix (nMinI + 1#64).toNat min2 =
      bagAdd (v2BagOfOptPtr mfv) (v2BagOfArrPrefix nMinI.toNat minI) := by
    have hEqN : (nMinI + 1#64).toNat = nMinI.toNat + 1 := by bv_omega
    rw [hEqN]; funext q
    exact v2_bagOfArrPrefix_set_append (arr := minI) (n := nMinI.toNat) (x := mfv) hnMinLt q
  intro k hk hkl
  have hk1 : k < nMinI.toNat + 1 := by bv_omega
  by_cases hkeq : k = nMinI.toNat
  · subst hkeq; simp only [min2, List.getElem_set_self]
    refine ⟨mfvFid, hmfvL, TwoZoneReach.root ?_⟩
    simp only [rcSupp, bagAdd]; rw [hBagApp]
    simp only [bagAdd, v2BagOfOptPtr, hmfv0, ↓reduceIte, bagSingle]; omega
  · have hklt : k < nMinI.toNat := by omega
    have hklI : k < minI.length := by omega
    simp only [min2, List.getElem_set_ne (Ne.symm hkeq)]
    obtain ⟨fid, hfL, hfR⟩ := hMinOkI k hklt hklI
    refine ⟨fid, liveExprIn_mono_on hleI3 v2Step
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hfR)
      hfL, ?_⟩
    have hsub := UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
      (hleI3.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      (fun _ h => TwoZoneReach.root h) _ hfR
    exact heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; rw [hBagApp]; simp only [bagAdd]; omega) hsub

theorem v2_dr_pass5b_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 mC1 tmpFv1 nIdxInit1 mMaj1 : BitVec 64} {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      indices1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm : LkName} {indConstE : LkExpr}
    {elimLvlV : LkLevel} {lps : List LkName} {lvlUs : List LkLevel}
    {ctorList : List LkConstructor} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hMkStr : Γ.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hConsLvl : Γ.Has "lk_list_cons" (v2ListConsSpec LiveLevelIn))
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hInfImp : Γ.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hBuildMinor : Γ.Has "lk_v2_ind_build_minor" (lkV2IndBuildMinorSpec rt pool))
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hTiNe : st + 2352#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hidx1 : indices1.length = 16) (hnIdxEq : nIdxInit1 = nindices)
    (hng1Bud : ng1.toNat + ctorList.length * 40000 ≤ ngIdx0.toNat + 2600000)
    (hngMax : ngIdx0.toNat + 2600000 ≤ 0xFFFFFFFF)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hLpsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indConst)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) recNm)
    (hLvls0 : LiveLevelsIn H0 levels lvlUs) (hLvlDb : ∀ u ∈ lvlUs, u.DepthBounded)
    (hLvlsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) levels)
    (hElim0 : LiveLevelIn H0 elimLvl elimLvlV) (hElimDb : elimLvlV.DepthBounded)
    (hElimR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) elimLvl)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (params[k]'hkl))
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hIdx1Ok : ∀ k (_hk : k < nindices.toNat) (hkl : k < indices1.length),
      ∃ fid, LiveExprIn H1 (indices1[k]'hkl) (.fvar fid) ∧
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (indices1[k]'hkl))
    (hmMaj1Ok : ∃ majFid, LiveExprIn H1 mMaj1 (.fvar majFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) mMaj1)
    (hmC1Ok : ∃ mCFid, LiveExprIn H1 mC1 (.fvar mCFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC1)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
        (v2RecBuildExtraMem st levels recNm mC1 0#64 tmpFv1 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr0 F))) m1)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5bExpr st rt) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Rpre := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
    (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))
  let RbasePre := bagAdd Rpre Rbase
  have hSub0P : ∀ q, rcSupp Rbase q → rcSupp RbasePre q := fun q hq => by
    simp only [rcSupp, RbasePre, bagAdd] at hq ⊢; omega
  conv => arg 4; whnf
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_rec_mk_short_str_step hMkStr (by decide) hTc1 fun ihStr H2 m2 hle12 hihStrL hTc2 => ?_
  obtain ⟨hle02, hle12_r⟩ := v2_dr_le_step hSub0P
    (fun q hq => by simp only [rcSupp, RbasePre, Rpre, Rbase, bagAdd] at hq ⊢; omega)
    hle01 (LkHeapLeOn.refl _ H1) hle12
  by_cases hih0 : ihStr = 0#64
  · subst hih0
    have hTc2' := v2_pos_tcPre_rebag (R2 := bagAdd (bagAdd (v2BagOfArrPrefix (0#64 : BitVec
      64).toNat minors0) Rpre) Rbase)
      (fun q => by simp [Rpre, Rbase, bagAdd, v2BagOfOptPtr, v2BagOfArrPrefix, bagEmpty]) hTc2
    sym => fsteps; ftactic =>
      exact hQ 15#32 te1 lh1 ln1 ng1 mC1 0#64 tmpFv1 nIdxInit1 mMaj1 nAdd0
        ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 lctxN1
        H2 ext1 ed0 td1 m2 hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx1 hadd0 hrul0
        (by rw [hnIdxEq]; omega) (by simp) (by omega) (by omega) hle02 hKeep1
        (v2_dr_add_live_mono hAddLive0 hle02) (fun h => absurd h (by decide)) hTc2'
  · have hihL2 := hihStrL hih0
    obtain ⟨_, hm2_ct⟩ : ∃ R, (cell64 (st + 80#64) ctors ⋆ R) m2 := by
      have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm
      exact ⟨_, by fperm hm⟩
    sym => fsteps_nogrp; ftactic =>
      clear hm2_ct
      let invM : (BitVec 64 × List LkConstructor × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
          BitVec 32 × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
          List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
          List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData) → Mem 64 → Prop :=
        fun ⟨cs, remC, lhI, lnI, ngI, nMinI, teI, taI, minI, tiI, uiI, buI, uvI, vvI, xsI, lctxNI,
            HI, extI, tdI⟩ mI =>
          taI.length = 32 ∧ minI.length = 64 ∧ tiI.length = 16 ∧ uiI.length = 16 ∧
          buI.length = 64 ∧ uvI.length = 64 ∧ vvI.length = 64 ∧ xsI.length = 32 ∧
          nMinI.toNat + remC.length = ctorList.length ∧
          ngI.toNat + remC.length * 20000 + ctorList.length * 20000 ≤ ngIdx0.toNat + 2600000 ∧
          (∀ c ∈ remC, nparams.toNat ≤ v2ForallArity c.type ∧
            v2ForallArity c.type ≤ nparams.toNat + 64) ∧
          LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty) remC
            cs ∧
          HeapReach HI (rcSupp Rbase) cs ∧
          LiveStrIn HI ihStr (v2ShortStrBytes 0x000000000068695F#64 3) ∧
          LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HI ∧
          LkHeapLeOn (HeapReach H1 (rcSupp RbasePre)) H1 HI ∧
          v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
            levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
            params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 extI ∧
          (∀ k (_hk : k < nMinI.toNat) (hkl : k < minI.length),
            ∃ fid, LiveExprIn HI (minI[k]'hkl) (.fvar fid) ∧
              HeapReach HI (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) Rbase))
                (minI[k]'hkl)) ∧
          v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI
            (bagAdd (v2BagOfOptPtr ihStr)
              (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) Rbase))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
              (v2RecBuildExtraMem st levels recNm mC1 nMinI tmpFv1 minI tiI uiI buI uvI vvI xsI
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
                  indices1 added0 rulesArr0 F))) mI
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × List LkConstructor × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
          BitVec 32 × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
          List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
          List (BitVec 64) × LkHeapMap × AllocMap × LkDecodeTcStateData)
        (fun s => (s.1, ())) (fun s => s.2.1.length) (fun _ => True) invM emp
        (fun _L hL => hL (ctors, ctorList, lh1, ln1, ng1, 0#64, te1, ta0, minors0, ti0, ui0, bu0,
            uv0, vv0, xs0, lctxN1, H2, ext1, td1) m2 trivial (by
          rw [sep_emp]
          have hCtors2 := v2_dr_5ab_ctor_list_mono hle02 hCtorsR0 hCtors0
          have hCtorsR2 : HeapReach H2 (rcSupp Rbase) ctors := v2RMono hle02 hCtorsR0
          have hTc2_m := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ihStr)
            (bagAdd (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat minors0) Rpre) Rbase))
            (fun q => by simp [Rpre, Rbase, bagAdd, v2BagOfArrPrefix, bagEmpty]) hTc2
          exact ⟨hta0, hmin0, hti0, hui0, hbu0, huv0, hvv0, hxs0, by simp, by omega, hArAll,
            hCtors2, hCtorsR2, hihL2, hle02, hle12_r, hKeep1,
            fun k hk _ => by simp at hk, hTc2_m⟩))
        fun Lm ⟨cs, remC, lhI, lnI, ngI, nMinI, teI, taI, minI, tiI, uiI, buI, uvI, vvI, xsI,
          lctxNI, HI, extI, tdI⟩ mI _ hmI ihM => ?_
      rw [sep_emp] at hmI
      rcases hmI with ⟨htaI, hminI, htiI, huiI, hbuI, huvI, hvvI, hxsI, hnMinEq, hngIBud, hArRem,
        hRemL, hcsRI, hihLI, hle0I, hle1I, hKeepI, hMinOkI, hTcI⟩
      dsimp only [Blocks.get]
      apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      cases remC with
      | nil =>
        rcases hRemL with rfl
        have hsc1 : isTaggedScalar 1#64 = true := by decide
        simp only [hsc1, ↓reduceIte]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hih0 hTcI fun _ H3 m3 hleI3 hTc3 => ?_
          have hleI3_r : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix
              nMinI.toNat minI) Rpre) Rbase))) HI H3 :=
            hleI3.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, Rpre, Rbase, bagAdd] at hq ⊢; omega) hp
          obtain ⟨hle03, hle13⟩ := v2_dr_le_step hSub0P
            (fun q hq => by simp only [rcSupp, RbasePre, Rpre, Rbase, bagAdd] at hq ⊢; omega)
            hle0I hle1I hleI3_r
          have hIdx3 : ∀ k (_hk : k < nindices.toNat) (hkl : k < indices1.length),
              ∃ fid, LiveExprIn H3 (indices1[k]'hkl) (.fvar fid) ∧
                HeapReach H3 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre)
                  Rbase)) (indices1[k]'hkl) := by
            intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hIdx1Ok k hk hkl
            exact ⟨fid, liveExprIn_mono_on hle13 v2Step hR hL,
              heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, RbasePre, Rpre, Rbase, bagAdd] at hq ⊢; omega)
                (v2RMono hle13 hR)⟩
          have hmMaj3 : ∃ majFid, LiveExprIn H3 mMaj1 (.fvar majFid) ∧
              HeapReach H3 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) Rbase))
                mMaj1 := by
            obtain ⟨fid, hL, hR⟩ := hmMaj1Ok
            exact ⟨fid, liveExprIn_mono_on hle13 v2Step hR hL,
              heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, RbasePre, Rpre, Rbase, bagAdd] at hq ⊢; omega)
                (v2RMono hle13 hR)⟩
          have hmC3 : ∃ mCFid, LiveExprIn H3 mC1 (.fvar mCFid) ∧
              HeapReach H3 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) Rbase))
                mC1 := by
            obtain ⟨fid, hL, hR⟩ := hmC1Ok
            exact ⟨fid, liveExprIn_mono_on hle13 v2Step hR hL,
              heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, RbasePre, Rpre, Rbase, bagAdd] at hq ⊢; omega)
                (v2RMono hle13 hR)⟩
          have hMin3 : ∀ k (_hk : k < nMinI.toNat) (hkl : k < minI.length),
              ∃ fid, LiveExprIn H3 (minI[k]'hkl) (.fvar fid) ∧
                HeapReach H3 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre)
                  Rbase)) (minI[k]'hkl) := by
            intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hMinOkI k hk hkl
            exact ⟨fid, liveExprIn_mono_on hleI3_r v2Step hR hL, v2RMono hleI3_r hR⟩
          have h5c := v2_dr_pass5c_head_wp hIsSc hTag hGet hInc hDec hDecArr hNil hConsNm
            hConsLvl hConsRule hMkAppN hMkApp hMkPi hInfImp hBuildRule hCval hBox hRvMk hRvFin
            hCiRec hAddC hNgNe hUiNe hnpLe hniLe hctLen (by simp at hnMinEq; omega) hpL
            hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
            htaI hminI htiI huiI hbuI huvI hvvI hxsI hidx1 hrul0 hnIdxEq
            (by simp at hngIBud; omega) hngMax hArAll hLps0 hLpsR0 hCtors0 hCtorsR0
            hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hLvls0 hLvlDb hLvlsR0
            hElim0 hElimDb hElimR0 hPfx0 hPar0 hAddLive0 hIdx3 hmMaj3 hmC3 hMin3
            hle03 hKeepI hTc3 hQ
          dsimp only [v2DrPass5cHeadExpr, v2DrPass5bExpr, v2DrPass5aTailExpr] at h5c
          exact h5c
      | cons c0 restC =>
        rcases hRemL with ⟨cnstr, tlP, hcsCtor, hc0L, htlL⟩
        have hcsSc : isTaggedScalar cs = false := hcsCtor.2.1
        simp only [hcsSc, Bool.false_eq_true, ↓reduceIte]
        have hLhI : LkLiveHeapInv rt HI mI :=
          lkTwoZoneExt_to_liveHeapInv (by have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
            (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI)
            hTcI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have ⟨hedCn, _, _, hGetCn⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCtor (k := 0) (by simp) (by
          simp)
        have ⟨hedTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCtor (k := 1) (by simp) (by simp)
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine hGetCn (by decide) mI hLhI _ _ ?_
          let RrestM := bagAdd (v2BagOfOptPtr ihStr)
            (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) rest)
          let RkeepM := bagAdd (v2BagOfOptPtr lhI) (bagAdd (v2BagOfOptPtr ngPfx) RrestM)
          have hRbaseToKeep : ∀ q, rcSupp Rbase q → rcSupp RkeepM q := fun q hq => by
            simp only [rcSupp, RkeepM, RrestM, Rbase, bagAdd] at hq ⊢; omega
          obtain ⟨mCFid, hmCL1, hmCR1⟩ := hmC1Ok
          have hArC0 := hArRem c0 List.mem_cons_self
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_dr_5b_build_minor_step hBuildMinor hNgNe hTiNe hUiNe hnpLe hniLe hpL htaI
            hminI htiI huiI hbuI huvI hvvI hxsI (by simp at hngIBud; omega) hArC0.1 hArC0.2 hc0L
            hcsRI hedCn hih0 hihLI hIndNm0 hIndNmR0 hIndC0 hIndCR0 hLvls0 hLvlDb hLvlsR0 hPfx0
            hPar0 hmCL1 hmCR1 hle0I hle1I hTcI
            fun mfv lh2 ln2 ng2 te2 ta2 ti2 ui2 bu2 uv2 vv2 xs2 lctxN2 H3 ext3 td3 m3
              hta2 hti2 hui2 hbu2 huv2 hvv2 hxs2 hng2Le hleI3 hKeepI3 hmfvErr hmfvOk hTc3 => ?_
          obtain ⟨hle03, hle13⟩ := v2_dr_le_step hSub0P
            (fun q hq => by simp only [rcSupp, RbasePre, Rpre, Rbase, bagAdd] at hq ⊢; omega)
            hle0I hle1I hleI3
          have hKeep3 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx
              ngIdx0 nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK
              hasLE params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0
              ext3 :=
            fun q c hq hbd heq0 =>
              hKeepI3 q c
                (Or.imp_right (Or.imp_right (v2_dr_outer_dom_transfer (lh1 := lh0) (lh2 := lhI)
                  (ln1 := ln0) (ln2 := lnI)
                  (ng1 := ngIdx0) (ng2 := ngI) (mC1 := 0#64) (mC2 := mC1)
                  (nMin1 := 0#64) (nMin2 := nMinI) (tf1 := tmpFv0) (tf2 := tmpFv1)
                  (nIdx1 := 0#64) (nIdx2 := nIdxInit1) (mMaj1 := 0#64) (mMaj2 := mMaj1)
                  (nAdd1 := nAdd0) (nAdd2 := nAdd0) (e1 := tmpErr0) (e2 := teI)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) rfl (by omega))) hq)
                hbd (hKeepI q c hq hbd heq0)
          by_cases hmfv0 : mfv = 0#64
          · subst hmfv0
            have hte2Ne := hmfvErr rfl
            sym => fsteps; ftactic =>
              have hTc3_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ihStr)
                (bagAdd (bagAdd (v2BagOfArrPrefix nMinI.toNat minI) Rpre) Rbase))
                (fun q => by simp [Rpre, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]; omega)
                hTc3
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_dec_extra_step hDec hih0 hTc3_d fun _ H4 m4 hle34 hTc4 => ?_
              have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H4 :=
                lkHeapLeOn_reach_trans hle03
                  (hle34.anti fun p hp => heapReach_mono_roots
                    (fun q hq => by simp only [rcSupp, Rpre, Rbase, bagAdd] at hq ⊢; omega) hp)
              obtain ⟨_, hm4_te⟩ : ∃ R, (cell (t := i32) (st + 164#64) te2 ⋆ R) m4 := by
                have hm := hTc4.2.2.2.2.2.2.2.2.2.2.2
                unfold v2IndTcSliceMem v2IndTcOuterMem at hm; exact ⟨_, by fperm hm⟩
              sym => fsteps; ftactic =>
                clear hm4_te
                exact hQ te2 te2 lh2 ln2 ng2 mC1 nMinI tmpFv1 nIdxInit1 mMaj1 nAdd0
                  ta2 minI ti2 ui2 bu2 uv2 vv2 xs2 indices1 added0 rulesArr0 lctxN2
                  H4 ext3 ed0 td3 m4 hta2 hminI hti2 hui2 hbu2 huv2 hvv2 hxs2 hidx1 hadd0 hrul0
                  (by rw [hnIdxEq]; omega) (by simp only [List.length_cons] at hnMinEq; omega)
                  (by omega) (by simp only [List.length_cons] at hngIBud; omega) hle04 hKeep3
                  (v2_dr_add_live_mono hAddLive0 hle04) (fun hte0 => absurd hte0 hte2Ne) hTc4
          · obtain ⟨mfvFid, hmfvL⟩ := hmfvOk hmfv0
            have hnMinLt : nMinI.toNat < minI.length := by
              simp only [List.length_cons] at hnMinEq; omega
            have hAddrMin : st + 528#64 + BitVec.ofNat 64 (8 * nMinI.toNat) =
                st + 528#64 + nMinI * 8#64 := by
              congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
            have hm3_min : (array64 (st + 528#64) minI ⋆ cell64 (st + 248#64) nMinI ⋆
                (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext3 ⋆
                 td3.mem (H3, ext3) stRaw rt pool envRaw ⋆ ed0.mem (H3, ext3) envRaw ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 te2
                   (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
                     (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
                      cell64 (st + 240#64) mC1 ⋆ cell64 (st + 264#64) tmpFv1 ⋆
                      array64 (st + 2352#64) ti2 ⋆ array64 (st + 2480#64) ui2 ⋆
                      array64 (st + 2608#64) bu2 ⋆ array64 (st + 3120#64) uv2 ⋆
                      array64 (st + 3632#64) vv2 ⋆ array64 (st + 4144#64) xs2 ⋆
                      v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1
                        nAdd0 indices1 added0 rulesArr0 F)))) m3 := by
              have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
              unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm
            rw [array64_focus (st + 528#64) minI hnMinLt, hAddrMin] at hm3_min
            sym => fsteps; ftactic =>
              rename_i m3s hm3s
              clear hm3_min
              let min2 := minI.set nMinI.toNat mfv
              have hmin2L : min2.length = 64 := by simp [min2, hminI]
              have hTc3s := v2_dr_5b_store_minor_tcPre hminI hnMinLt hAddrMin hTc3 (by fperm hm3s)
              have hLh3s : LkLiveHeapInv rt H3 m3s :=
                lkTwoZoneExt_to_liveHeapInv (by have hm := hTc3s.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                  (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext3 ⋆ _) m3s)
                  hTc3s.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
              have hcsCtor3 := lkTwoZoneCtor_monoOn hleI3.to_lkHeapMonoOn
                (heapReach_mono_roots hRbaseToKeep hcsRI) hcsCtor
              have ⟨hedTl3, _, _, hGetTl3⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCtor3 (k := 1)
                (by simp) (by simp)
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine hGetTl3 (by decide) m3s hLh3s _ _ ?_
              have htlL3 := v2_dr_5ab_ctor_list_mono hleI3
                (TwoZoneReach.step (heapReach_mono_roots hRbaseToKeep hcsRI) hedTl) htlL
              have htlR3 : HeapReach H3 (rcSupp Rbase) tlP :=
                TwoZoneReach.step
                  (UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
                    (hleI3.anti fun p hp => heapReach_mono_roots hRbaseToKeep hp)
                    (fun _ h => TwoZoneReach.root h) _ hcsRI) hedTl3
              have hihL3 := liveStrIn_mono_on hleI3
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hih0,
                    ↓reduceIte, bagSingle]; omega)) hihLI
              have hMinOk3 := v2_dr_5b_iter_minors_ok hminI hnMinLt hmfv0 hmfvL hleI3 hMinOkI
              dsimp only [wp]
              exact ihM (tlP, restC, lh2, ln2, ng2, nMinI + 1#64, te2, ta2, min2, ti2, ui2, bu2,
                  uv2, vv2, xs2, lctxN2, H3, ext3, td3) m3s (by simp) trivial (by
                rw [sep_emp]
                have hnN : (nMinI + 1#64).toNat = nMinI.toNat + 1 := by bv_omega
                exact ⟨hta2, hmin2L, hti2, hui2, hbu2, huv2, hvv2, hxs2, by
                  simp only [List.length_cons] at hnMinEq; omega,
                  by simp only [List.length_cons] at hngIBud; omega,
                  fun c hc => hArRem c (List.mem_cons_of_mem _ hc),
                  htlL3, htlR3, hihL3, hle03, hle13, hKeep3, hMinOk3, hTc3s⟩)

#assert_std3 v2_dr_pass5b_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5b
