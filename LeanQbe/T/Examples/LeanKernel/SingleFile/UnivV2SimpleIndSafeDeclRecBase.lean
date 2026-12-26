/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinorBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildRuleBase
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRecBase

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
    throwError "SingleFile.UnivV2SimpleIndSafeDeclRecBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. `lkV2IndDeclareRecSpec` (`31/32`, `0` leaks, `M = 0`, `fuel = 128`) -/

/-- Exact WP spec of `lk_v2_ind_declare_rec(st)` (`31/32`, `0` leaks, `M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndDeclareRecSpec (rt pool : BitVec 64) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx0 nindices levels recNm
        tmpFv lparams origTy ctors elimLvl nAdd0 : BitVec 64)
      (tmpErr0 isK hasLE : BitVec 32)
      (params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
        lctxNodes : List (BitVec 64))
      (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
      (rest : Bag) (indNm recNmV pfxNm : LkName) (indConstE origTyE : LkExpr)
      (elimLvlV : LkLevel) (lps : List LkName) (lvlUs : List LkLevel)
      (ctorList : List LkConstructor) (F : Mem 64 → Prop),
      let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
      st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
      nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧ ctorList.length ≤ 64 ∧
      nAdd0.toNat + 1 ≤ 68 ∧
      params.length = 16 ∧ ta0.length = 32 ∧ minors0.length = 64 ∧
      ti0.length = 16 ∧ ui0.length = 16 ∧ bu0.length = 64 ∧ uv0.length = 64 ∧
      vv0.length = 64 ∧ xs0.length = 32 ∧ indices0.length = 16 ∧
      added0.length = 68 ∧ rulesArr0.length = 64 ∧
      ngIdx0.toNat + 2600000 ≤ 0xFFFFFFFF ∧
      (∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
        v2ForallArity c.type ≤ nparams.toNat + 64) ∧
      LiveLpsIn H0 lparams lps ∧ HeapReach H0 (rcSupp Rbase) lparams ∧
      LiveExprIn H0 origTy origTyE ∧ HeapReach H0 (rcSupp Rbase) origTy ∧
      LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
        ctorList ctors ∧ HeapReach H0 (rcSupp Rbase) ctors ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp Rbase) indName ∧
      LiveExprIn H0 indConst indConstE ∧ HeapReach H0 (rcSupp Rbase) indConst ∧
      LiveNameIn H0 recNm recNmV ∧ HeapReach H0 (rcSupp Rbase) recNm ∧
      LiveLevelsIn H0 levels lvlUs ∧ (∀ u ∈ lvlUs, u.DepthBounded) ∧
      HeapReach H0 (rcSupp Rbase) levels ∧
      LiveLevelIn H0 elimLvl elimLvlV ∧ elimLvlV.DepthBounded ∧
      HeapReach H0 (rcSupp Rbase) elimLvl ∧
      LiveNameIn H0 ngPfx pfxNm ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
        ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
          HeapReach H0 (rcSupp Rbase) (params[k]'hkl)) ∧
      (∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
        ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
          HeapReach H0 (rcSupp Rbase) (added0[k]'hkl)) ∧
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr0 H0 ext0 ed0 td0 lctxNodes Rbase
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
              indices0 added0 rulesArr0 F))) m ∧
      ∀ (rc te' : BitVec 32) (lh' ln' ng' mC' nMin' tmpFv' nIdxInit' mMaj' nAdd' : BitVec 64)
        (ta' minors' ti' ui' bu' uv' vv' xs' indices' added' rulesArr' lctxN' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
        (m' : Mem 64),
        let Radded := bagAdd (v2BagOfArrPrefix nMin'.toNat minors')
          (bagAdd (v2BagOfArrPrefix nIdxInit'.toNat indices')
            (bagAdd (v2BagOfOptPtr mC') (v2BagOfOptPtr mMaj')))
        let Rbase' := bagAdd Radded Rbase
        ta'.length = 32 → minors'.length = 64 → ti'.length = 16 → ui'.length = 16 →
        bu'.length = 64 → uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
        indices'.length = 16 → added'.length = 68 → rulesArr'.length = 64 →
        nIdxInit'.toNat ≤ nindices.toNat → nMin'.toNat ≤ ctorList.length →
        nAdd'.toNat ≤ nAdd0.toNat + 1 → ng'.toNat ≤ ngIdx0.toNat + 2600000 →
        LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H' →
        (∀ q c, (q = stRaw ∨ q = envRaw ∨
          ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr0
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
              (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv minors0 ti0 ui0 bu0 uv0 vv0 xs0
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
                  indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
          q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
        (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
          ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧
            HeapReach H' (rcSupp Rbase') (added'[k]'hkl)) →
        (rc = 0#32 →
          (∃ mCFid, LiveExprIn H' mC' (.fvar mCFid) ∧
            HeapReach H' (rcSupp Rbase') mC') ∧
          (∀ k (_hk : k < nMin'.toNat) (hkl : k < minors'.length),
            ∃ fid, LiveExprIn H' (minors'[k]'hkl) (.fvar fid) ∧
              HeapReach H' (rcSupp Rbase') (minors'[k]'hkl))) →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed' td' lctxN' Rbase'
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
            (v2RecBuildExtraMem st levels recNm mC' nMin' tmpFv' minors' ti' ui' bu' uv' vv' xs'
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit' mMaj' nAdd'
                indices' added' rulesArr' F))) m' →
        Q (rc, ()) m'

/-! ## 2. Step Helpers over `v2IndTcPre` & `v2RecFullExtraMem` -/

theorem v2_dr_cval_mk_step {Γ : Env} {st rt pool envRaw stRaw lh ln nmP lpP tyP : BitVec 64}
    {te : BitVec 32} {nm : LkName} {lps : List LkName} {ty : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hNmNe : nmP ≠ 0#64) (hLpNe : lpP ≠ 0#64) (hTyNe : tyP ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr nmP) (bagAdd (v2BagOfOptPtr lpP) (bagAdd (v2BagOfOptPtr tyP) rest)))
      F m)
    (hNm : LiveNameIn H nmP nm) (hLp : LiveLpsIn H lpP lps) (hTy : LiveExprIn H tyP ty)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LkConstantVal.Realizes H' LkPersistMap.empty ⟨nm, lps, ty⟩ r) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_cval_mk" [i64, i64, i64, i64] [i64] (rt, nmP, lpP, tyP, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hCval
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 Rbase nmP) lpP) tyP) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr nmP) (bagAdd (v2BagOfOptPtr lpP)
          (bagAdd (v2BagOfOptPtr tyP) rest))))) =
        rcAdd1 (rcAdd1 (rcAdd1 Rbase nmP) lpP) tyP := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hNmNe, ite_eq_right hLpNe, ite_eq_right hTyNe]
      simp only [bagSingle]; split <;> split <;> split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rbase, nm, lps, ty,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hNm, hLp, hTy, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrV hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hrV (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_dr_rec_val_mk_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln cvP allP npP niP nmP : BitVec 64} {te : BitVec 32}
    {cv : LkConstantVal} {allN : List LkName} {np ni nm : Nat}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hCvNe : cvP ≠ 0#64) (hAllNe : allP ≠ 0#64)
    (hNpSc : isTaggedScalar npP = true) (hNiSc : isTaggedScalar niP = true)
    (hNmSc : isTaggedScalar nmP = true)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cvP) (bagAdd (v2BagOfOptPtr allP) rest)) F m)
    (hCv : LkConstantVal.Realizes H LkPersistMap.empty cv cvP) (hAll : LiveLpsIn H allP allN)
    (hNp : LiveNatIn H npP np) (hNi : LiveNatIn H niP ni) (hNm : LiveNatIn H nmP nm)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LkRecursorVal.Realizes H' LkPersistMap.empty
        ⟨cv, allN, np, ni, nm, 0, [], false, false⟩ r ∧
        ∃ eo, H' r = some eo ∧ eo.hdr.rc = 1#32) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_rec_val_mk" [i64, i64, i64, i64, i64, i64] [i64]
      (rt, cvP, allP, npP, niP, nmP, ()) m Q (fun _ _ _ _ => False) := by
  apply hRvMk
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInv0 : v2HeapInv H (rcAdd1 (rcAdd1 Rbase cvP) allP) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cvP) (bagAdd (v2BagOfOptPtr allP) rest)))) =
        rcAdd1 (rcAdd1 Rbase cvP) allP := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hCvNe, ite_eq_right hAllNe]; simp only [bagSingle]
      by_cases h1 : q = cvP <;> by_cases h2 : q = allP <;> simp [h1, h2] <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hInv1 := v2HeapInv_add_scalar hInv0 (Or.inr hNpSc)
  have hInv2 := v2HeapInv_add_scalar hInv1 (Or.inr hNiSc)
  have hInv3 := v2HeapInv_add_scalar hInv2 (Or.inr hNmSc)
  refine ⟨H, ext, Rbase, cv, allN, np, ni, nm,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hInv3, hPre.2.2.2.2.2.2.2.2.2.2.1, hCv, hAll, hNp, hNi, hNm,
    hPre.2.2.2.2.2.2.2.2.2.2.2, fun r H' m' hle hInv' hrV hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hrV (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_dr_rec_val_finish_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln o nminP rulesP : BitVec 64} {flags te : BitVec 32}
    {nmin : Nat} {rulesV : List LkRecursorRule}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hNminSc : isTaggedScalar nminP = true) (hRulesNe : rulesP ≠ 0#64)
    (hoOk : o = 0#64 ∨ ∃ rv : LkRecursorVal, LkRecursorVal.Realizes H LkPersistMap.empty rv o ∧
      rv.numParams + rv.numMotives + nmin + rv.numIndices < 2 ^ 64 ∧
      ∃ eo, H o = some eo ∧ eo.hdr.rc = 1#32)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr o) (bagAdd (v2BagOfOptPtr rulesP) rest)) F m)
    (hNmin : LiveNatIn H nminP nmin)
    (hRules : LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
      rulesV rulesP)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ rv' : LkRecursorVal, LkRecursorVal.Realizes H' LkPersistMap.empty rv' r ∧
        rv'.numParams + rv'.numMotives + rv'.numMinors + rv'.numIndices < 2 ^ 64) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_rec_val_finish" [i64, i64, i64, i64, i32] [i64]
      (rt, o, nminP, rulesP, flags, ()) m Q (fun _ _ _ _ => False) := by
  apply hRvFin
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInv0 : v2HeapInv H (bagAdd (v2BagOfOptPtr o) (rcAdd1 Rbase rulesP)) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr o) (bagAdd (v2BagOfOptPtr rulesP) rest)))) =
        bagAdd (v2BagOfOptPtr o) (rcAdd1 Rbase rulesP) := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hRulesNe]; simp only [bagSingle]; split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hInv1 : v2HeapInv H (bagAdd (v2BagOfOptPtr o) (rcAdd1 (rcAdd1 Rbase nminP) rulesP)) := by
    have hInvS := v2HeapInv_add_scalar hInv0 (Or.inr hNminSc)
    have hEq : rcAdd1 (bagAdd (v2BagOfOptPtr o) (rcAdd1 Rbase rulesP)) nminP =
        bagAdd (v2BagOfOptPtr o) (rcAdd1 (rcAdd1 Rbase nminP) rulesP) := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
      by_cases h1 : q = nminP <;> by_cases h2 : q = rulesP <;> simp [h1, h2] <;> omega
    exact hEq ▸ hInvS
  refine ⟨H, ext, Rbase, nmin, rulesV,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hoOk, hInv1, hPre.2.2.2.2.2.2.2.2.2.2.1, hNmin, hRules,
    hPre.2.2.2.2.2.2.2.2.2.2.2, fun r H' m' hle hInv' hrV hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hrV (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_dr_cinfo_mk_rec_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln rval : BitVec 64} {te : BitVec 32} {rv : LkRecursorVal}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hRvNe : rval ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr rval) rest) F m)
    (hRv : LkRecursorVal.Realizes H LkPersistMap.empty rv rval)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveCInfoIn H' r (.recInfo rv)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_cinfo_mk_rec" [i64, i64] [i64] (rt, rval, ()) m Q (fun _ _ _ _ => False) := by
  apply hCiRec
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 Rbase rval) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rval) rest))) = rcAdd1 Rbase rval := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hRvNe]; simp only [bagSingle]; split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rbase, rv, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hRv, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrCi hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hrCi (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_dr_mk_local_for_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices levels recNm
      mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd piExpr : BitVec 64}
    {te isK hasLE : BitVec 32}
    {params ta minors ti ui bu uv vv xs indices added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {pfxNm un : LkName} {dom body : LkExpr} {bi : LkBinderInfo}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgLe : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPi : LiveExprIn H piExpr (.forallE un dom body bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) piExpr)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) m)
    (hQ : ∀ fv lh' ln' ngIdx' lctxN' H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd td.bag (bagAdd ed.bag rest)))))) H H' →
      (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) →
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) →
      (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxN) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F))) m' → Q (fv, ()) m') :
    Γ "lk_v2_ind_mk_local_for" [i64, i64] [i64] (st, piExpr, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkLoc
  let Rrest := bagAdd td.bag (bagAdd ed.bag rest)
  let Frest := cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
    cell (t := i32) (st + 164#64) te ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
    v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
      (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
        indices added rulesArr F) ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest)) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
        bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest) := by
      funext q; simp only [Rrest, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hFrS : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ Frest) := by
    intro q c hq mx hmx
    exact hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Frest] at hmx; fperm hmx)
  have hmS : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
      Frest) m := by
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; dsimp only [Frest]; fperm hm
  refine ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, Rrest, lctxN, pfxNm, un, dom, body, bi, Frest,
    hPre.2.2.1, hNgNe, hNgLe, hPre.2.2.2.2.2.2.2.1, hPfx, hPi, hPiR, hInvS, hFrS, hmS,
    fun fv H' lh' ln' ngIdx' lctxN' m' hle hng hLc' hInv' hFvRes hm' => ?_⟩
  have hleBase : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, Rrest, bagAdd] at hq ⊢; omega) hp
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest)) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; simp only [Rrest, bagAdd]; omega
    exact hEq ▸ hInv'
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H ext ed td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F)))) m' := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; dsimp only [Frest] at hm'; fperm hm'
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F)))) :=
    v2_rec_full_split_upd (lh2 := lh') (ln2 := ln') (ng2 := ngIdx')
      (mC2 := mC) (nMin2 := nMin) (tf2 := tmpFv) (nIdx2 := nIdxInit) (mMaj2 := mMaj) (nAdd2 := nAdd)
      (e2 := te) (ta2 := ta) (min2 := minors) (ti2 := ti) (ui2 := ui) (bu2 := bu) (uv2 := uv)
      (vv2 := vv) (xs2 := xs) (idx2 := indices) (add2 := added) (rul2 := rulesArr)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hPre.2.2.2.2.2.2.2.2.2.1
  have hEnv' : sfSafeEnvInv (H', ext) envRaw ed :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn
        (hleBase.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv''.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hPre.2.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn
        (hleBase.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) ed :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hPre.2.2.2.1 hPre.2.2.2.2.2.1 hInv''.1.1
      (hleBase.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext ed td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F)))) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm''' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext ed td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F)))) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by unfold v2IndTcSliceMem at hm''; fperm hm'')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact hQ fv lh' ln' ngIdx' lctxN' H' m' hle hng hFvRes.1
    (fun hne => by obtain ⟨fid, _, hf, hl, _, _⟩ := hFvRes.2 hne; exact ⟨fid, hf, hl⟩)
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv', hTc', hAr', hPre.2.2.2.2.2.2.1, hLc', hInv'',
     hSp', hFr', hm'''⟩

theorem v2_dr_add_const_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices levels recNm
      mC nMin tmpFv lparams origTy ctors elimLvl nIdxInit mMaj nAdd ciPtr nm : BitVec 64}
    {te isK hasLE : BitVec 32} {ci : LkConstInfo}
    {params ta minors ti ui bu uv vv xs indices added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hAdd : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hAddL : added.length = 68)
    (hRecAr : ∀ rv, ci = .recInfo rv →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hCi : LiveCInfoIn H ciPtr ci)
    (hCiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest))) ciPtr)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) m)
    (hQ : ∀ rc nAdd' added' H' ext' ed' m',
      H ⊆_heap H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
                indices added rulesArr F))) mX → q ∈ mX) →
        ext q = some c → ext' q = some c) →
      (rc = 0#32 → nAdd.toNat < 68 ∧ nAdd' = nAdd + 1#64 ∧ added' = added.set nAdd.toNat nm) →
      (rc ≠ 0#32 → nAdd' = nAdd ∧ added' = added) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext' ed' td lctxN rest
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd'
              indices added' rulesArr F))) m' → Q (rc, ()) m') :
    Γ "lk_v2_ind_add_const" [i64, i64, i64] [i32] (st, ciPtr, nm, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hAdd
  let Rrest := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest)
  let Fother := sfLocalCtxMem (st + 168#64) lh ln pool ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
    v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
      (cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
       cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
       cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
       cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
       array64 (st + 400#64) indices ⋆ array64 (st + 4400#64) rulesArr ⋆ F)
  let Fadd := Fother ⋆ td.mem (H, ext) stRaw rt pool envRaw
  have hInvS : v2HeapInv H (bagAdd ed.bag Rrest) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
        bagAdd ed.bag Rrest := by funext q; simp only [Rrest, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hSpS : v2EnvExtSplit ext envRaw ed (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envRaw ⋆ cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆
      Fadd) :=
    v2EnvExtSplit_mono (v2EnvExtSplit_of_framedSplit hPre.2.2.2.2.2.2.2.2.2.1)
      fun _ hq mx hmx => hq mx (by
        unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
        dsimp only [Fadd, Fother] at hmx
        unfold v2RecBuildExtraMem at hmx; fperm hmx)
  have hmS : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell64 (st + 256#64) nAdd ⋆
      array64 (st + 1040#64) added ⋆ ed.mem (H, ext) envRaw ⋆ Fadd) m := by
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
      v2RecFullExtraMem at hm
    dsimp only [Fadd, Fother]; unfold v2RecBuildExtraMem; fperm hm
  refine ⟨rt, pool, envRaw, nAdd, H, ext, Rrest, ci, ed, added, Fadd,
    hPre.1, hAddL, hPre.2.2.2.1, hPre.2.2.2.2.2.1, hRecAr, hCi, hCiR, hInvS, hSpS, hmS,
    fun rc nAdd' added' H' ext' ed' m' hsub hKeep hExtNew hEnv' hAr' hInv' hOk hErr _ hm' => ?_⟩
  have hAddL' : added'.length = added.length := by
    by_cases hrc : rc = 0#32
    · rw [(hOk hrc).2.2, List.length_set]
    · rw [(hErr hrc).2]
  have hOuterPerm : ∀ mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
            indices added rulesArr F))) mx ↔
      (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
        cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ Fother) mx := by
    intro mx; unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
    dsimp only [Fother]; unfold v2RecBuildExtraMem
    constructor <;> (intro h; fperm h)
  have hKeepOuter : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F))) mX → q ∈ mX) → ext q = some c → ext' q = some c := by
    intro q c hq heq
    rcases hq with rfl | rfl | hq
    · refine hKeep q c (Or.inr fun mF hmF => ?_) heq
      have hmF' : (td.mem (H, ext) q rt pool envRaw ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
            cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ Fother)) mF := by
        dsimp only [Fadd] at hmF; fperm hmF
      exact sep_mem_of_left hmF' fun _ hT => by
        unfold LkDecodeTcStateData.mem at hT
        exact sep_mem_of_left (by fperm hT : (cell64 q rt ⋆ _) _) fun _ hc =>
          region_mem_base (by decide) (cell_to_region (b := 8) hc)
    · exact hKeep q c (Or.inl rfl) heq
    · refine hKeep q c (Or.inr fun mF hmF => ?_) heq
      have hmF' : ((cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
          cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ Fother) ⋆
          td.mem (H, ext) stRaw rt pool envRaw) mF := by dsimp only [Fadd] at hmF; fperm hmF
      exact sep_mem_of_left hmF' fun m1 hm1 => hq m1 ((hOuterPerm m1).2 hm1)
  have hKeepTd : ∀ q c, (∀ mT, td.mem (H, ext) stRaw rt pool envRaw mT → q ∈ mT) →
      ext q = some c → ext' q = some c := by
    intro q c hq heq
    refine hKeep q c (Or.inr fun mF hmF => ?_) heq
    have hmF' : (td.mem (H, ext) stRaw rt pool envRaw ⋆
        (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
          cell64 (st + 256#64) nAdd ⋆ array64 (st + 1040#64) added ⋆ Fother)) mF := by
      dsimp only [Fadd] at hmF; fperm hmF
    exact sep_mem_of_left hmF' hq
  have hTcInv' : sfSafeTcInv (H', ext') stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => False) hPre.2.2.2.2.1
      (lkDecodePreservesOn_of_heapLeOn (hsub.anti fun _ _ => trivial) fun _ _ h => False.elim h)
  have hLc' : LiveLctxChainMemSafe H' lctxN lh :=
    v2_ct_lctx_mono_bag (R := v2BagOfOptPtr lh) (hsub.anti fun _ _ => trivial)
      (fun _ => Nat.le_refl _) hPre.2.2.2.2.2.2.2.1
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed'.bag (bagAdd (v2BagOfOptPtr lh) rest))) := by
    have hEq : bagAdd ed'.bag Rrest =
        bagAdd td.bag (bagAdd ed'.bag (bagAdd (v2BagOfOptPtr lh) rest)) := by
      funext q; simp only [Rrest, bagAdd]; omega
    exact hEq ▸ hInv'
  have hSplit0' : v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
              indices added rulesArr F)))) :=
    v2_split_of_env_add hPre.2.2.2.2.2.2.2.2.2.1 hExtNew
  have hSplit' : v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd'
              indices added' rulesArr F)))) :=
    v2_rec_full_split_upd (lh2 := lh) (ln2 := ln) (ng2 := ngIdx)
      (mC2 := mC) (nMin2 := nMin) (tf2 := tmpFv) (nIdx2 := nIdxInit) (mMaj2 := mMaj)
      (nAdd2 := nAdd') (e2 := te) (ta2 := ta) (min2 := minors) (ti2 := ti) (ui2 := ui)
      (bu2 := bu) (uv2 := uv) (vv2 := vv) (xs2 := xs) (idx2 := indices) (add2 := added')
      (rul2 := rulesArr) rfl rfl rfl rfl rfl rfl rfl rfl rfl hAddL'.symm rfl hSplit0'
  have hFr'' : LkExtFramed ext' (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext' ed' td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd'
            indices added' rulesArr F)))) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSplit' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext' ed' td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd'
              indices added' rulesArr F)))) m' := by
    have h1 := sep_mono (fun _ => v2_tc_mem_mono_ext (HA := H) (HB := H') (extA := ext)
      (extB := ext') hKeepTd) (by dsimp only [Fadd, Fother] at hm'; fperm hm' :
        (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m')
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
    unfold v2RecBuildExtraMem at h1; fperm h1
  exact hQ rc nAdd' added' H' ext' ed' m' hsub hKeepOuter hOk hErr
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hEnv', hTcInv', hAr', hPre.2.2.2.2.2.2.1, hLc', hInv'',
     hSplit', hFr'', hm''⟩

#assert_std3 lkV2IndDeclareRecSpec
#assert_std3 v2_dr_cval_mk_step
#assert_std3 v2_dr_rec_val_mk_step
#assert_std3 v2_dr_rec_val_finish_step
#assert_std3 v2_dr_cinfo_mk_rec_step
#assert_std3 v2_dr_mk_local_for_step
#assert_std3 v2_dr_add_const_step

/-! ## 3. Continuation Extractors & Pass 5d (`all`, `rcval`, `rv0`, `rval`, `rci`, `add_const`) -/

/-- Tail-recursive `O(1)`-stack-depth IR stepper for default straight-line/else/join
continuations. -/
@[expose] def v2DrSkip : Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | 0, e => e
  | n + 1, .let_ (ts := ts) _ k => v2DrSkip n (k (v2CcDefaultTup ts))
  | n + 1, .load (t := t) _ k => v2DrSkip n (k (default : Val t))
  | n + 1, .store _ _ k => v2DrSkip n k
  | n + 1, .call (bs := bs) _ _ k => v2DrSkip n (k (v2CcDefaultTup bs))
  | n + 1, .jnz _ _ fls => v2DrSkip n fls
  | n + 1, .group (sig := [ts]) bs _ =>
    v2DrSkip n ((bs (fun _ _ => True, ())).get .here (v2CcDefaultTup ts))
  | _, e => e

@[expose] def v2DrPass5aTailExpr (st rt : BitVec 64) : Expr Val Cont [i32] :=
  v2DrSkip 13 (v2KLoad (t := i64) rt (lk_v2_ind_declare_rec_body Val Cont (st, ())))

@[expose] def v2DrPass5bExpr (st rt : BitVec 64) : Expr Val Cont [i32] :=
  v2DrSkip 52 (v2DrPass5aTailExpr st rt)

@[expose] def v2DrPass5cHeadExpr (st rt : BitVec 64) : Expr Val Cont [i32] :=
  v2DrSkip 4
    (v2KGrpB0 (ts := [i64]) (fun _ _ => True) (1#64, ())
      (v2DrSkip 5 (v2DrPass5bExpr st rt)))

@[expose] def v2DrPass5cAfterLpsExpr (st rt recTy recLps recLvls : BitVec 64) :
    Expr Val Cont [i32] :=
  v2KGrpB0 (ts := [i64, i64]) (fun _ _ => True) (recLps, recLvls, ())
    (v2DrSkip 3
      (v2KGrpB0 (ts := [i64]) (fun _ _ => True) (recTy, ())
        (v2DrSkip 35 (v2DrPass5cHeadExpr st rt))))

@[expose] def v2DrPass5cRulesExpr (st rt recTy recLps recLvls : BitVec 64) :
    Expr Val Cont [i32] :=
  v2DrSkip 4 (v2KGrpE (ts := []) (fun _ _ => True) (v2DrPass5cAfterLpsExpr st rt recTy recLps
    recLvls))

@[expose] def v2DrPass5dExpr (st rt recTy recLps rules : BitVec 64) : Expr Val Cont [i32] :=
  v2KGrpB0 (ts := [i64, i64]) (fun _ _ => True) (0#64, rules, ())
    (v2DrSkip 1 (v2DrPass5cRulesExpr st rt recTy recLps 0#64))

@[expose] def v2DrPass5dTailExpr (st rt rules allP rcval : BitVec 64) : Expr Val Cont [i32] :=
  v2DrSkip 2
    (v2KCall (bs := [i64]) (rcval, ())
      (v2DrSkip 7
        (v2KCall (bs := [i64]) (allP, ())
          (v2DrSkip 6 (v2DrPass5dExpr st rt 0#64 0#64 rules)))))

private theorem v2_dr_rules_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {rs : List LkRecursorRule} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
    (hL : LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rs p) :
    LkListRealizes H' LkPersistMap.empty (LkRecursorRule.Realizes H' LkPersistMap.empty) rs p :=
  lkListRealizes_monoOn hle.to_lkHeapMonoOn v2Step
    (fun _ _ hR h => by
      rcases h with ⟨cnmP, nfP, rhsP, hc, hcnm, hnf, hrhs⟩
      have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
      have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
      have ⟨h3, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 2) (by simp) (by simp)
      exact ⟨cnmP, nfP, rhsP,
        lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hR hc,
        liveNameIn_mono_on hle v2Step (TwoZoneReach.step hR h1) hcnm,
        liveNatIn_mono_on hle (TwoZoneReach.step hR h2) hnf,
        liveExprIn_mono_on hle v2Step (TwoZoneReach.step hR h3) hrhs⟩)
    hp hL

private theorem v2_dr_cell64_dom {a v1 v2 q : BitVec 64} {P : Mem 64 → Prop}
    (h : ∀ mx, (cell64 a v1 ⋆ P) mx → q ∈ mx) : ∀ mx, (cell64 a v2 ⋆ P) mx → q ∈ mx := by
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell64 a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact fun mx hmx => v2_extFramed_cell64_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

theorem v2_dr_outer_dom_transfer
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices levels recNm lparams origTy
      ctors elimLvl : BitVec 64} {isK hasLE : BitVec 32} {params : List (BitVec 64)}
    {lh1 lh2 ln1 ln2 ng1 ng2 mC1 mC2 nMin1 nMin2 tf1 tf2 nIdx1 nIdx2 mMaj1 mMaj2 nAdd1 nAdd2 :
      BitVec 64} {e1 e2 : BitVec 32}
    {ta1 ta2 min1 min2 ti1 ti2 ui1 ui2 bu1 bu2 uv1 uv2 vv1 vv2 xs1 xs2
      idx1 idx2 add1 add2 rul1 rul2 : List (BitVec 64)}
    {F : Mem 64 → Prop} {q : BitVec 64}
    (hta : ta1.length = ta2.length) (hmin : min1.length = min2.length)
    (hti : ti1.length = ti2.length) (hui : ui1.length = ui2.length)
    (hbu : bu1.length = bu2.length) (huv : uv1.length = uv2.length)
    (hvv : vv1.length = vv2.length) (hxs : xs1.length = xs2.length)
    (hidx : idx1.length = idx2.length) (hadd : add1.length = add2.length)
    (hrul : rul1.length = rul2.length)
    (hq : ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tf1 min1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx1 mMaj1 nAdd1
            idx1 add1 rul1 F))) mX → q ∈ mX) :
    ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
            idx2 add2 rul2 F))) mX → q ∈ mX := by
  let sr : BitVec 64 := if q = 1#64 then 2#64 else 1#64
  have hqSr : q ≠ sr := by
    dsimp only [sr]; by_cases h : q = 1#64
    · rw [ite_eq_left h, h]; decide
    · rw [ite_eq_right h]; exact h
  let Rest1 := cell64 st rt ⋆ cell (t := i32) (st + 164#64) e1 ⋆
    sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆ cell64 (st + 4912#64 + 8#64) 0#64 ⋆
    cell64 (st + 4912#64 + 16#64) 64#64 ⋆ cell64 (st + 4912#64 + 24#64) 128#64 ⋆
    cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆ cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆
    v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
      (v2RecBuildExtraMem st levels recNm mC1 nMin1 tf1 min1 ti1 ui1 bu1 uv1 vv1 xs1
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx1 mMaj1 nAdd1
          idx1 add1 rul1 F))
  have hSwap1 : ∀ mX, v2IndTcOuterMem st rt pool sr sr lh1 ln1 e1
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tf1 min1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx1 mMaj1 nAdd1
            idx1 add1 rul1 F))) mX → q ∈ mX := by
    intro mX hmX
    have h1 : ∀ mx, (cell64 (st + 16#64) envRaw ⋆ (cell64 (st + 4912#64) stRaw ⋆ Rest1)) mx →
      q ∈ mx :=
      fun mx hmx => hq mx (by unfold v2IndTcOuterMem sfCtxMem; dsimp only [Rest1] at hmx; fperm hmx)
    have h2 := v2_dr_cell64_dom (v2 := sr) h1
    have h3 : ∀ mx, (cell64 (st + 4912#64) stRaw ⋆ (cell64 (st + 16#64) sr ⋆ Rest1)) mx → q ∈ mx :=
      fun mx hmx => h2 mx (by fperm hmx)
    have h4 := v2_dr_cell64_dom (v2 := sr) h3
    exact h4 mX (by unfold v2IndTcOuterMem sfCtxMem at hmX; dsimp only [Rest1]; fperm hmX)
  let ed0 : LkDecodeEnvData := LkDecodeEnvData.empty
  let td0 : LkDecodeTcStateData := LkDecodeTcStateData.init 1#64 0#64
  let extQ : AllocMap := AllocMap.insert AllocMap.empty q 16
  have hSp0 : v2ExtFramedSplit extQ 0#64 sr sr ed0 td0
      (v2IndTcOuterMem st rt pool sr sr lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC1 nMin1 tf1 min1 ti1 ui1 bu1 uv1 vv1 xs1
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx1 mMaj1 nAdd1
              idx1 add1 rul1 F)))) := by
    intro p c hp; simp only [extQ, AllocMap.insert, AllocMap.empty] at hp
    split at hp
    · rename_i hpeq; subst hpeq
      right; right; right; right; right; exact hSwap1
    · cases hp
  have hSp2 := v2_rec_full_split_upd (lh2 := lh2) (ln2 := ln2) (e2 := e2) (ng2 := ng2)
    (mC2 := mC2) (nMin2 := nMin2) (tf2 := tf2) (nIdx2 := nIdx2) (mMaj2 := mMaj2) (nAdd2 := nAdd2)
    hta hmin hti hui hbu huv hvv hxs hidx hadd hrul hSp0
  have hSwap2 : ∀ mX, v2IndTcOuterMem st rt pool sr sr lh2 ln2 e2
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
            idx2 add2 rul2 F))) mX → q ∈ mX := by
    rcases hSp2 q 16 (by simp [extQ]) with
      ⟨h0, _⟩ | hEq | hEq | ⟨h0, _⟩ | hCache | hF
    · exact absurd rfl h0
    · exact absurd hEq hqSr
    · exact absurd hEq hqSr
    · exact absurd rfl h0
    · exfalso
      simp only [td0, LkDecodeTcStateData.init, v2TcCacheBufs, LkDecodeExprMapData.empty,
        LkDecodeExprPsetData.empty, AllocMap.empty, ↓reduceIte] at hCache
      cases hCache
    · exact hF
  let Rest2 := cell64 st rt ⋆ cell (t := i32) (st + 164#64) e2 ⋆
    sfLocalCtxMem (st + 168#64) lh2 ln2 pool ⋆ cell64 (st + 4912#64 + 8#64) 0#64 ⋆
    cell64 (st + 4912#64 + 16#64) 64#64 ⋆ cell64 (st + 4912#64 + 24#64) 128#64 ⋆
    cell (t := i32) (st + 4912#64 + 32#64) 0#32 ⋆ cell (t := i32) (st + 4912#64 + 36#64) 0#32 ⋆
    v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
      (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
          idx2 add2 rul2 F))
  intro mX hmX
  have h1 : ∀ mx, (cell64 (st + 16#64) sr ⋆ (cell64 (st + 4912#64) sr ⋆ Rest2)) mx → q ∈ mx :=
    fun mx hmx => hSwap2 mx (by
      unfold v2IndTcOuterMem sfCtxMem; dsimp only [Rest2] at hmx; fperm hmx)
  have h2 := v2_dr_cell64_dom (v2 := envRaw) h1
  have h3 : ∀ mx, (cell64 (st + 4912#64) sr ⋆ (cell64 (st + 16#64) envRaw ⋆ Rest2)) mx → q ∈ mx :=
    fun mx hmx => h2 mx (by fperm hmx)
  have h4 := v2_dr_cell64_dom (v2 := stRaw) h3
  exact h4 mX (by unfold v2IndTcOuterMem sfCtxMem at hmX; dsimp only [Rest2]; fperm hmX)

/-- Nested extra-memory predicate for `lk_v2_ind_declare_rec` (`Pos` + `RecBuild` + `RecFull`). -/
abbrev v2DrExtra (st pool nparams indName indConst ngPfx ng nindices levels recNm mC nMin tmpFv
    lparams origTy ctors elimLvl nIdxInit mMaj nAdd : BitVec 64)
    (isK hasLE : BitVec 32)
    (params ta minors ti ui bu uv vv xs indices added rulesArr : List (BitVec 64))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
    (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs
      (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit mMaj nAdd
        indices added rulesArr F))

/-- External-allocation preservation predicate from `lk_v2_ind_declare_rec` entry (`ext0` →
`ext1`). -/
abbrev v2DrKeep (st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
    levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64)
    (tmpErr0 isK hasLE : BitVec 32)
    (params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 : List (BitVec 64))
    (F : Mem 64 → Prop) (ext0 ext1 : AllocMap) : Prop :=
  ∀ q c, (q = stRaw ∨ q = envRaw ∨
    ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
      (v2DrExtra st pool nparams indName indConst ngPfx ngIdx0 nindices levels recNm 0#64 0#64
        tmpFv0 lparams origTy ctors elimLvl 0#64 0#64 nAdd0 isK hasLE
        params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F) mX → q ∈ mX) →
    q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c

/-- Shared continuation postcondition of `lk_v2_ind_declare_rec` across Passes 5a–5d. -/
abbrev v2DrQ (Q : Post [i32])
    (st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64)
    (tmpErr0 isK hasLE : BitVec 32)
    (params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (rest : Bag) (ctorList : List LkConstructor)
    (F : Mem 64 → Prop) : Prop :=
  ∀ (rc te' : BitVec 32) (lh' ln' ng' mC' nMin' tmpFv' nIdxInit' mMaj' nAdd' : BitVec 64)
    (ta' minors' ti' ui' bu' uv' vv' xs' indices' added' rulesArr' lctxN' : List (BitVec 64))
    (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
    (m' : Mem 64),
    let Radded := bagAdd (v2BagOfArrPrefix nMin'.toNat minors')
      (bagAdd (v2BagOfArrPrefix nIdxInit'.toNat indices')
        (bagAdd (v2BagOfOptPtr mC') (v2BagOfOptPtr mMaj')))
    let Rbase' := bagAdd Radded (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ta'.length = 32 → minors'.length = 64 → ti'.length = 16 → ui'.length = 16 →
    bu'.length = 64 → uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
    indices'.length = 16 → added'.length = 68 → rulesArr'.length = 64 →
    nIdxInit'.toNat ≤ nindices.toNat → nMin'.toNat ≤ ctorList.length →
    nAdd'.toNat ≤ nAdd0.toNat + 1 → ng'.toNat ≤ ngIdx0.toNat + 2600000 →
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H' →
    v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext' →
    (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
      ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧
        HeapReach H' (rcSupp Rbase') (added'[k]'hkl)) →
    (rc = 0#32 →
      (∃ mCFid, LiveExprIn H' mC' (.fvar mCFid) ∧ HeapReach H' (rcSupp Rbase') mC') ∧
      (∀ k (_hk : k < nMin'.toNat) (hkl : k < minors'.length),
        ∃ fid, LiveExprIn H' (minors'[k]'hkl) (.fvar fid) ∧
          HeapReach H' (rcSupp Rbase') (minors'[k]'hkl))) →
    v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed' td' lctxN' Rbase'
      (v2DrExtra st pool nparams indName indConst ngPfx ng' nindices levels recNm mC' nMin'
        tmpFv' lparams origTy ctors elimLvl nIdxInit' mMaj' nAdd' isK hasLE
        params ta' minors' ti' ui' bu' uv' vv' xs' indices' added' rulesArr' F) m' →
    Q (rc, ()) m'

theorem v2_dr_add_live_mono {H0 H' : LkHeapMap} {Rbase Radd : Bag} {nAdd0 : BitVec 64}
    {added0 : List (BitVec 64)}
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧ HeapReach H0 (rcSupp Rbase) (added0[k]'hkl))
    (hle0' : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H') :
    ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H' (added0[k]'hkl) nm ∧
        HeapReach H' (rcSupp (bagAdd Radd Rbase)) (added0[k]'hkl) := by
  intro k hk hkl
  obtain ⟨nm, hL, hR⟩ := hAddLive0 k hk hkl
  exact ⟨nm, liveNameIn_mono_on hle0' v2Step hR hL,
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (v2RMono hle0' hR)⟩

theorem v2_dr_le_step {H0 H1 Ha Hb : LkHeapMap} {Rbase Rbase1 Rext : Bag}
    (hSub0 : ∀ q, rcSupp Rbase q → rcSupp Rbase1 q)
    (hSub1 : ∀ q, rcSupp Rbase1 q → rcSupp Rext q)
    (hle0a : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 Ha)
    (hle1a : LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 Ha)
    (hleab : LkHeapLeOn (HeapReach Ha (rcSupp Rext)) Ha Hb) :
    LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 Hb ∧
    LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 Hb := by
  have h1 : LkHeapLeOn (HeapReach Ha (rcSupp Rbase1)) Ha Hb :=
    hleab.anti fun _ hp => heapReach_mono_roots hSub1 hp
  exact ⟨lkHeapLeOn_reach_trans hle0a (h1.anti fun _ hp => heapReach_mono_roots hSub0 hp),
    lkHeapLeOn_reach_trans hle1a h1⟩

#assert_std3 v2DrSkip
#assert_std3 v2DrPass5aTailExpr
#assert_std3 v2DrPass5bExpr
#assert_std3 v2DrPass5cHeadExpr
#assert_std3 v2DrPass5cAfterLpsExpr
#assert_std3 v2DrPass5cRulesExpr
#assert_std3 v2DrPass5dExpr
#assert_std3 v2DrPass5dTailExpr
#assert_std3 v2_dr_outer_dom_transfer
#assert_std3 v2DrExtra
#assert_std3 v2DrKeep
#assert_std3 v2DrQ
#assert_std3 v2_dr_add_live_mono
#assert_std3 v2_dr_le_step

private theorem v2_dr_liveName_ne {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem v2_dr_tcPre_add_nil
    {st rt pool envRaw stRaw lh ln indName : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr indName) R) F m) :
    v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr 1#64) R)) F m := by
  rcases hTc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hInv, hSp, hFr, hm⟩
  have hInvS := v2HeapInv_add_scalar (s := 1#64) hInv (Or.inr (by decide))
  have hEq : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr indName) R)))) 1#64 =
      bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr indName) (bagAdd (v2BagOfOptPtr 1#64) R)))) := by
    funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
    have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    rw [ite_eq_right h10]; simp only [bagSingle]
    by_cases hq1 : q = 1#64
    · subst hq1; simp; omega
    · simp [hq1]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hEq ▸ hInvS, hSp, hFr, hm⟩

private theorem v2_dr_pass5d_add_post {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE rc te1 : BitVec 32}
    {lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 nAdd' : BitVec 64}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added' rulesArr1 lctxN1 : List (BitVec 64)}
    {H0 H1 H10 : LkHeapMap} {ext0 ext1 ext9 : AllocMap}
    {ed9 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {recNmV : LkName} {ctorList : List LkConstructor}
    {F : Mem 64 → Prop} {m10 : Mem 64}
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hta1 : ta1.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (hui1 : ui1.length = 16) (hbu1 : bu1.length = 64) (huv1 : uv1.length = 64)
    (hvv1 : vv1.length = 64) (hxs1 : xs1.length = 32) (hidx1 : indices1.length = 16)
    (hrul1 : rulesArr1.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat) (hnMinLe : nMin1.toNat ≤ ctorList.length)
    (hng1Le : ng1.toNat ≤ ngIdx0.toNat + 2600000)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) recNm)
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hmC1Ok : ∃ mCFid, LiveExprIn H1 mC1 (.fvar mCFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC1)
    (hMin1Ok : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
      ∃ fid, LiveExprIn H1 (minors1[k]'hkl) (.fvar fid) ∧
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (minors1[k]'hkl))
    (hle010 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H10)
    (hle110 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat
      minors1) (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H1 H10)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hKeep89 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1
        (v2DrExtra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC1 nMin1
          tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 isK hasLE
          params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 F) mX → q ∈ mX) →
      ext1 q = some c → ext9 q = some c)
    (hOk9 : rc = 0#32 →
      nAdd0.toNat < 68 ∧ nAdd' = nAdd0 + 1#64 ∧ added' = added0.set nAdd0.toNat recNm)
    (hErr9 : rc ≠ 0#32 → nAdd' = nAdd0 ∧ added' = added0)
    (hTc10 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H10 ext9 ed9 td1 lctxN1
      (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2DrExtra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC1 nMin1
        tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd' isK hasLE
        params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added' rulesArr1 F) m10)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    Q (rc, ()) m10 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  have hKeep10 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext9 :=
    fun q c hq hbd heq0 =>
      hKeep89 q c
        (Or.imp_right (Or.imp_right (v2_dr_outer_dom_transfer (lh1 := lh0) (lh2 := lh1)
          (ln1 := ln0) (ln2 := ln1)
          (ng1 := ngIdx0) (ng2 := ng1) (mC1 := 0#64) (mC2 := mC1)
          (nMin1 := 0#64) (nMin2 := nMin1) (tf1 := tmpFv0) (tf2 := tmpFv1)
          (nIdx1 := 0#64) (nIdx2 := nIdxInit1) (mMaj1 := 0#64) (mMaj2 := mMaj1)
          (nAdd1 := nAdd0) (nAdd2 := nAdd0) (e1 := tmpErr0) (e2 := te1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) rfl (by omega))) hq)
        (hKeep1 q c hq hbd heq0)
  have hAddL' : added'.length = 68 := by
    by_cases hrc : rc = 0#32
    · rw [(hOk9 hrc).2.2, List.length_set, hadd0]
    · rw [(hErr9 hrc).2, hadd0]
  have hnAddLe' : nAdd'.toNat ≤ nAdd0.toNat + 1 := by
    by_cases hrc : rc = 0#32
    · obtain ⟨hlt, hEq, _⟩ := hOk9 hrc; rw [hEq]; bv_omega
    · rw [(hErr9 hrc).1]; omega
  have hAddOk10 : ∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
      ∃ nm, LiveNameIn H10 (added'[k]'hkl) nm ∧ HeapReach H10 (rcSupp Rbase1) (added'[k]'hkl) := by
    intro k hk hkl
    by_cases hrc : rc = 0#32
    · obtain ⟨hlt, hEqN, hEqA⟩ := hOk9 hrc
      have hltK : k < nAdd0.toNat + 1 := by rw [hEqN] at hk; bv_omega
      by_cases hkeq : k = nAdd0.toNat
      · subst hkeq
        have hget : added'[nAdd0.toNat]'hkl = recNm := by simp [hEqA, List.getElem_set_self]
        rw [hget]
        exact ⟨recNmV, liveNameIn_mono_on hle010 v2Step hRecNmR0 hRecNm0,
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
            (v2RMono hle010 hRecNmR0)⟩
      · have hk0 : k < nAdd0.toNat := by omega
        have hkl0 : k < added0.length := by omega
        have hget : added'[k]'hkl = added0[k]'hkl0 := by
          simp [hEqA, List.getElem_set_ne (Ne.symm hkeq)]
        rw [hget]; exact v2_dr_add_live_mono hAddLive0 hle010 k hk0 hkl0
    · obtain ⟨hEqN, hEqA⟩ := hErr9 hrc
      subst hEqN; subst hEqA; exact v2_dr_add_live_mono hAddLive0 hle010 k hk hkl
  have hOkPost : rc = 0#32 →
      (∃ mCFid, LiveExprIn H10 mC1 (.fvar mCFid) ∧ HeapReach H10 (rcSupp Rbase1) mC1) ∧
      (∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
        ∃ fid, LiveExprIn H10 (minors1[k]'hkl) (.fvar fid) ∧
          HeapReach H10 (rcSupp Rbase1) (minors1[k]'hkl)) := by
    intro _
    refine ⟨?_, fun k hk hkl => ?_⟩
    · obtain ⟨fid, hfL, hfR⟩ := hmC1Ok
      exact ⟨fid, liveExprIn_mono_on hle110 v2Step hfR hfL, v2RMono hle110 hfR⟩
    · obtain ⟨fid, hfL, hfR⟩ := hMin1Ok k hk hkl
      exact ⟨fid, liveExprIn_mono_on hle110 v2Step hfR hfL, v2RMono hle110 hfR⟩
  exact hQ rc te1 lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 nAdd'
    ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added' rulesArr1 lctxN1
    H10 ext9 ed9 td1 m10 hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1
    hAddL' hrul1 hnIdxLe hnMinLe hnAddLe' hng1Le hle010 hKeep10 hAddOk10 hOkPost hTc10

theorem v2_dr_pass5d_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 recTy recLps rules : BitVec 64} {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 rulesArr1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV : LkName} {recTyE : LkExpr} {recLpsV : List LkName}
    {rulesV : List LkRecursorRule} {ctorList : List LkConstructor} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16) (hctLen : ctorList.length ≤ 64)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hta1 : ta1.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (hui1 : ui1.length = 16) (hbu1 : bu1.length = 64) (huv1 : uv1.length = 64)
    (hvv1 : vv1.length = 64) (hxs1 : xs1.length = 32) (hidx1 : indices1.length = 16)
    (hrul1 : rulesArr1.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat) (hnMinLe : nMin1.toNat ≤ ctorList.length)
    (hng1Le : ng1.toNat ≤ ngIdx0.toNat + 2600000)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) recNm)
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hmC1Ok : ∃ mCFid, LiveExprIn H1 mC1 (.fvar mCFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC1)
    (hMin1Ok : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
      ∃ fid, LiveExprIn H1 (minors1[k]'hkl) (.fvar fid) ∧
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (minors1[k]'hkl))
    (hRecTyNe : recTy ≠ 0#64) (hRecTyL : LiveExprIn H1 recTy recTyE)
    (hRecLpsNe : recLps ≠ 0#64) (hRecLpsL : LiveLpsIn H1 recLps recLpsV)
    (hRulesNe : rules ≠ 0#64)
    (hRulesL : LkListRealizes H1 LkPersistMap.empty (LkRecursorRule.Realizes H1 LkPersistMap.empty)
      rulesV rules)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m1)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5dExpr st rt recTy recLps rules) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H1 := hle01
  have hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps)
        (bagAdd (v2BagOfOptPtr recTy) Rbase1)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m1 := hTc1
  have hSub01 : ∀ q, rcSupp Rbase q → rcSupp Rbase1 q := fun q hq => by
    simp only [rcSupp, Rbase1, bagAdd] at hq ⊢; omega
  have hRetOom : ∀ {H' : LkHeapMap} {m' : Mem 64},
      LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H' →
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H' ext1 ed0 td1 lctxN1 Rbase1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArr1 F))) m' →
      Q (15#32, ()) m' := fun {H' m'} hle0' hTc' =>
    hQ 15#32 te1 lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 nAdd0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 lctxN1
      H' ext1 ed0 td1 m' hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1 hadd0 hrul1
      hnIdxLe hnMinLe (by omega) hng1Le hle0' hKeep1 (v2_dr_add_live_mono hAddLive0 hle0')
      (fun h => absurd h (by decide)) hTc'
  have hIndNm1 := liveNameIn_mono_on hle01 v2Step hIndNmR0 hIndNm0
  have hIndNmNe : indName ≠ 0#64 := v2_dr_liveName_ne hIndNm1
  have hIndNmR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr rules) (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
        Rbase1))))) indName :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
      (v2RMono hle01 hIndNmR0)
  have hRecNm1 := liveNameIn_mono_on hle01 v2Step hRecNmR0 hRecNm0
  have hRecNmNe : recNm ≠ 0#64 := v2_dr_liveName_ne hRecNm1
  conv => arg 4; whnf
  obtain ⟨_, hm1_ld⟩ : ∃ R, (cell64 (st + 64#64) indName ⋆ R) m1 := by
    have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
  sym => fsteps; ftactic =>
    clear hm1_ld
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_inc_step hInc hIndNmNe hTc1 (v2_liveName_liveObj hIndNm1)
      (Or.inr (Or.inr (heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
        hIndNmR1)))
      fun m2 hle12 hTc2 => ?_
    let H2 := LkHeapMap.incAtN H1 indName 1
    obtain ⟨hle02, hle12_r⟩ := v2_dr_le_step hSub01
      (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
      hle01 (LkHeapLeOn.refl _ H1) hle12
    have hIndNm2 := liveNameIn_mono_on hle12 v2Step
      (heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
        hIndNmR1) hIndNm1
    have hRecTy2 := liveExprIn_mono_on hle12 v2Step
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe, ↓reduceIte, bagSingle]; omega)) hRecTyL
    have hRecLps2 := liveLpsIn_mono_on hle12 v2Step
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecLpsNe, ↓reduceIte,
          bagSingle]; omega)) hRecLpsL
    have hRules2 := v2_dr_rules_mono hle12
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRulesNe, ↓reduceIte, bagSingle]; omega)) hRulesL
    obtain ⟨_, hm2_ld⟩ : ∃ R, (cell64 (st + 64#64) indName ⋆ R) m2 := by
      have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
    sym => fsteps; ftactic =>
      clear hm2_ld
      apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
      have hTc2_nil := v2_dr_tcPre_add_nil hTc2
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_rec_list_cons_step (as := []) hConsNm hIndNmNe (by decide) hTc2_nil hIndNm2 rfl
        fun allP H3 m3 hle23 hallL hTc3 => ?_
      obtain ⟨hle03, hle13⟩ := v2_dr_le_step hSub01
        (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
        hle02 hle12_r hle23
      have hRules3 := v2_dr_rules_mono hle23
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRulesNe, ↓reduceIte,
            bagSingle]; omega)) hRules2
      have hRecLps3 := liveLpsIn_mono_on hle23 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecLpsNe, ↓reduceIte,
            bagSingle]; omega)) hRecLps2
      have hRecTy3 := liveExprIn_mono_on hle23 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe, ↓reduceIte,
            bagSingle]; omega)) hRecTy2
      by_cases hall0 : allP = 0#64
      · subst hall0
        sym => fsteps; ftactic =>
          have hTc3_d1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rules)
            (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr recLps) Rbase1)))
            (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc3
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hRulesNe hTc3_d1 fun _ H4 m4 hle34 hTc4 => ?_
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hRecTyNe hTc4 fun _ H5 m5 hle45 hTc5 => ?_
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hRecLpsNe hTc5 fun _ H6 m6 hle56 hTc6 => ?_
          obtain ⟨hle04, hle14⟩ := v2_dr_le_step hSub01
            (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
            hle03 hle13 hle34
          obtain ⟨hle05, hle15⟩ := v2_dr_le_step hSub01
            (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
            hle04 hle14 hle45
          obtain ⟨hle06, _⟩ := v2_dr_le_step hSub01
            (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
            hle05 hle15 hle56
          simp only [wp_ret, vals, Arg.val]
          exact hRetOom hle06 hTc6
      · have hallL3 := hallL hall0
        have hRecNm3 := liveNameIn_mono_on hle03 v2Step hRecNmR0 hRecNm0
        have hRecNmR3 : HeapReach H3 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr
            lh1) (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules)
              (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase1)))))))) recNm :=
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
            (v2RMono hle03 hRecNmR0)
        obtain ⟨_, hm3_ld⟩ : ∃ R, (cell64 (st + 128#64) recNm ⋆ R) m3 := by
          have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
          exact ⟨_, by fperm hm⟩
        sym => fsteps; ftactic =>
          clear hm3_ld
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_inc_step hInc hRecNmNe hTc3 (v2_liveName_liveObj hRecNm3)
            (Or.inr (Or.inr hRecNmR3)) fun m4 hle34 hTc4 => ?_
          let H4 := LkHeapMap.incAtN H3 recNm 1
          obtain ⟨hle04, hle14⟩ := v2_dr_le_step hSub01
            (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
            hle03 hle13 hle34
          have hRecNm4 := liveNameIn_mono_on hle04 v2Step hRecNmR0 hRecNm0
          have hRecLps4 := liveLpsIn_mono_on hle34 v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecLpsNe, ↓reduceIte,
                bagSingle]; omega)) hRecLps3
          have hRecTy4 := liveExprIn_mono_on hle34 v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe, ↓reduceIte,
                bagSingle]; omega)) hRecTy3
          have hallL4 := liveLpsIn_mono_on hle34 v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hall0, ↓reduceIte,
                bagSingle]; omega)) hallL3
          have hRules4 := v2_dr_rules_mono hle34
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRulesNe, ↓reduceIte,
                bagSingle]; omega)) hRules3
          obtain ⟨_, hm4_ld⟩ : ∃ R, (cell64 (st + 128#64) recNm ⋆ R) m4 := by
            have hm := hTc4.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
            exact ⟨_, by fperm hm⟩
          sym => fsteps; ftactic =>
            clear hm4_ld
            have hTc4_cv := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr recNm)
              (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
                (bagAdd (v2BagOfOptPtr allP) (bagAdd (v2BagOfOptPtr rules) Rbase1)))))
              (fun q => by simp only [bagAdd]; omega) hTc4
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_dr_cval_mk_step hCval hRecNmNe hRecLpsNe hRecTyNe hTc4_cv hRecNm4 hRecLps4
              hRecTy4 fun rcval H5 m5 hle45 hcvL hTc5 => ?_
            obtain ⟨hle05, hle15⟩ := v2_dr_le_step hSub01
              (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
              hle04 hle14 hle45
            have hallL5 := liveLpsIn_mono_on hle45 v2Step
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr, hall0, ↓reduceIte,
                  bagSingle]; omega)) hallL4
            have hRules5 := v2_dr_rules_mono hle45
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRulesNe, ↓reduceIte,
                  bagSingle]; omega)) hRules4
            by_cases hcv0 : rcval = 0#64
            · subst hcv0
              sym => fsteps; ftactic =>
                have hTc5_d1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr allP)
                  (bagAdd (v2BagOfOptPtr rules) Rbase1))
                  (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc5
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec hall0 hTc5_d1 fun _ H6 m6 hle56 hTc6 => ?_
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec hRulesNe hTc6 fun _ H7 m7 hle67 hTc7 => ?_
                obtain ⟨hle06, hle16⟩ := v2_dr_le_step hSub01
                  (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
                  hle05 hle15 hle56
                obtain ⟨hle07, _⟩ := v2_dr_le_step hSub01
                  (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
                  hle06 hle16 hle67
                simp only [wp_ret, vals, Arg.val]
                exact hRetOom hle07 hTc7
            · have hcvL5 := hcvL hcv0
              obtain ⟨_, hm5_ld⟩ : ∃ R, (cell64 (st + 48#64) nparams ⋆
                cell64 (st + 216#64) nindices ⋆ R) m5 := by
                have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                exact ⟨_, by fperm hm⟩
              sym => fsteps; ftactic =>
                clear hm5_ld
                apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                obtain ⟨_, hm5_ld2⟩ : ∃ R, (cell64 (st + 216#64) nindices ⋆ R) m5 := by
                  have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                  exact ⟨_, by fperm hm⟩
                sym => fsteps; ftactic =>
                  clear hm5_ld2
                  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                  have hNpBox : LiveNatIn H5 (lkBox nparams) nparams.toNat :=
                    v2_di_liveNat_lkBox nparams (by omega)
                  have hNiBox : LiveNatIn H5 (lkBox nindices) nindices.toNat :=
                    v2_di_liveNat_lkBox nindices (by omega)
                  have hNmBox : LiveNatIn H5 (lkBox 1#64) 1 := v2_di_liveNat_lkBox 1#64 (by decide)
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_dr_rec_val_mk_step hRvMk hcv0 hall0
                    (v2_di_isTaggedScalar_lkBox nparams) (v2_di_isTaggedScalar_lkBox nindices)
                    (v2_di_isTaggedScalar_lkBox 1#64) hTc5 hcvL5 hallL5
                    hNpBox hNiBox hNmBox fun rv0 H6 m6 hle56 hrv0L hTc6 => ?_
                  obtain ⟨hle06, hle16⟩ := v2_dr_le_step hSub01
                    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    hle05 hle15 hle56
                  have hRules6 := v2_dr_rules_mono hle56
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRulesNe,
                        ↓reduceIte, bagSingle]; omega)) hRules5
                  obtain ⟨_, hm6_ld⟩ : ∃ R, (cell64 (st + 248#64) nMin1 ⋆
                    cell (t := i32) (st + 144#64) isK ⋆ R) m6 := by
                    have hm := hTc6.2.2.2.2.2.2.2.2.2.2.2
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      v2RecFullExtraMem at hm
                    exact ⟨_, by fperm hm⟩
                  sym => fsteps; ftactic =>
                    clear hm6_ld
                    apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                    obtain ⟨_, hm6_ld2⟩ : ∃ R, (cell (t := i32) (st + 144#64) isK ⋆ R) m6 := by
                      have hm := hTc6.2.2.2.2.2.2.2.2.2.2.2
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                        v2RecFullExtraMem at hm
                      exact ⟨_, by fperm hm⟩
                    sym => fsteps; ftactic =>
                      clear hm6_ld2
                      have hNminBox : LiveNatIn H6 (lkBox nMin1) nMin1.toNat :=
                        v2_di_liveNat_lkBox nMin1 (by omega)
                      have hrv0Ok : rv0 = 0#64 ∨ ∃ rv : LkRecursorVal,
                          LkRecursorVal.Realizes H6 LkPersistMap.empty rv rv0 ∧
                          rv.numParams + rv.numMotives + nMin1.toNat + rv.numIndices < 2 ^ 64 ∧
                          ∃ eo, H6 rv0 = some eo ∧ eo.hdr.rc = 1#32 := by
                        by_cases h0 : rv0 = 0#64
                        · exact Or.inl h0
                        · exact Or.inr ⟨_, (hrv0L h0).1, by dsimp; omega, (hrv0L h0).2⟩
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_dr_rec_val_finish_step hRvFin (v2_di_isTaggedScalar_lkBox nMin1)
                        hRulesNe hrv0Ok hTc6 hNminBox hRules6 fun rval H7 m7 hle67 hrvalL hTc7 => ?_
                      obtain ⟨hle07, hle17⟩ := v2_dr_le_step hSub01
                        (fun q hq => by simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
                        hle06 hle16 hle67
                      by_cases hrval0 : rval = 0#64
                      · subst hrval0
                        have hTc7' := v2_pos_tcPre_rebag (R2 := Rbase1)
                          (fun q => by
                            simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc7
                        rw [wp_let]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                        simp only [wp_ret, vals, Arg.val]
                        exact hRetOom hle07 hTc7'
                      · obtain ⟨rv', hrv'L, hrv'Ar⟩ := hrvalL hrval0
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_dr_cinfo_mk_rec_step hCiRec hrval0 hTc7 hrv'L
                            fun rci H8 m8 hle78 hrciL hTc8 => ?_
                          obtain ⟨hle08, hle18⟩ := v2_dr_le_step hSub01
                            (fun q hq => by
                              simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
                            hle07 hle17 hle78
                          by_cases hrci0 : rci = 0#64
                          · subst hrci0
                            have hTc8' := v2_pos_tcPre_rebag (R2 := Rbase1)
                              (fun q => by
                                simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc8
                            rw [wp_let]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                            simp only [wp_ret, vals, Arg.val]
                            exact hRetOom hle08 hTc8'
                          · have hrciL8 := hrciL hrci0
                            obtain ⟨_, hm8_ld⟩ : ∃ R, (cell64 (st + 128#64) recNm ⋆ R) m8 := by
                              have hm := hTc8.2.2.2.2.2.2.2.2.2.2.2
                              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                v2RecBuildExtraMem at hm
                              exact ⟨_, by fperm hm⟩
                            sym => fsteps; ftactic =>
                              clear hm8_ld
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]
                              refine v2_dr_add_const_step hAddC hadd0
                                (fun rv hEq => by cases hEq; exact hrv'Ar) hrciL8
                                (TwoZoneReach.root (by
                                  simp only [rcSupp, bagAdd, v2BagOfOptPtr,
                                    hrci0, ↓reduceIte, bagSingle]; omega))
                                hTc8 fun rc nAdd' added' H9 ext9 ed9 m9 hsub89 hKeep89 hOk9 hErr9
                                  hTc9 => ?_
                              have hle89 : LkHeapLeOn (HeapReach H8 (rcSupp Rbase1)) H8 H9 :=
                                hsub89.anti fun _ _ => trivial
                              obtain ⟨hle09, hle19⟩ := v2_dr_le_step hSub01 (fun _ h => h)
                                hle08 hle18 hle89
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]
                              refine v2_pos_dec_extra_step hDec hrci0 hTc9 fun _ H10 m10 hle910
                                hTc10 => ?_
                              obtain ⟨hle010, hle110⟩ := v2_dr_le_step hSub01
                                (fun q hq => by
                                  simp only [rcSupp, Rbase1, Rbase, bagAdd] at hq ⊢; omega)
                                hle09 hle19 hle910
                              simp only [wp_ret, vals, Arg.val]
                              exact v2_dr_pass5d_add_post hta0 hmin0 hti0 hui0 hbu0
                                huv0 hvv0 hxs0 hidx0 hadd0 hrul0 hta1 hmin1 hti1 hui1 hbu1 huv1
                                hvv1 hxs1 hidx1 hrul1 hnIdxLe hnMinLe hng1Le hRecNm0 hRecNmR0
                                hAddLive0 hmC1Ok hMin1Ok hle010 hle110 hKeep1 hKeep89 hOk9 hErr9
                                hTc10 hQ

#assert_std3 v2_dr_pass5d_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRecBase
