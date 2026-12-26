/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5aMC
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5aTail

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
open UnivV2SimpleIndSafeDeclRec5b UnivV2SimpleIndSafeDeclRec5aMC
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
    throwError "SingleFile.UnivV2SimpleIndSafeDeclRec5aTail leaked arch imports: {arch.toList}"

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

/-! ## 3. Pass 5a-Tail Part 2 (`cty0..cty2`, `nm_mot`, `m_C`) & Part 1 (`mty0`, `mty`, `nm_t`,
  `m_major`) -/

theorem v2_dr_pass5a_tail_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 nIdxInit1 : BitVec 64} {te1 : BitVec 32}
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
    (hMkNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hConsLvl : Γ.Has "lk_list_cons" (v2ListConsSpec LiveLevelIn))
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkSort : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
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
    (hng1Bud : ng1.toNat + 2 + ctorList.length * 40000 ≤ ngIdx0.toNat + 2600000)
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
        HeapReach H1 (rcSupp (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (indices1[k]'hkl))
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
            indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 0#64 nAdd0
            indices1 added0 rulesArr0 F))) m1)
    (hQ : ∀ (rc te' : BitVec 32) (lh' ln' ng' mC' nMin' tmpFv' nIdxInit' mMaj' nAdd' : BitVec 64)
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
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
              indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
        ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧
          HeapReach H' (rcSupp Rbase') (added'[k]'hkl)) →
      (rc = 0#32 →
        (∃ mCFid, LiveExprIn H' mC' (.fvar mCFid) ∧ HeapReach H' (rcSupp Rbase') mC') ∧
        (∀ k (_hk : k < nMin'.toNat) (hkl : k < minors'.length),
          ∃ fid, LiveExprIn H' (minors'[k]'hkl) (.fvar fid) ∧
            HeapReach H' (rcSupp Rbase') (minors'[k]'hkl))) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed' td' lctxN' Rbase'
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
          (v2RecBuildExtraMem st levels recNm mC' nMin' tmpFv' minors' ti' ui' bu' uv' vv' xs'
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit' mMaj' nAdd'
              indices' added' rulesArr' F))) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5aTailExpr st rt) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Ridx := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) Rbase
  have hRetOom : ∀ {lh' ln' ng' : BitVec 64} {lctxN' : List (BitVec 64)} {H' : LkHeapMap} {m' : Mem
    64},
      ng'.toNat ≤ ngIdx0.toNat + 2600000 →
      LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H' →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te1 H' ext1 ed0 td1 lctxN' Ridx
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 0#64 nAdd0
              indices1 added0 rulesArr0 F))) m' →
      Q (15#32, ()) m' := by
    intro lh' ln' ng' lctxN' H' m' hng' hle0' hTc'
    have hTc'' := v2_pos_tcPre_rebag
      (R2 := bagAdd (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat minors0)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (bagAdd (v2BagOfOptPtr 0#64)
          (v2BagOfOptPtr 0#64)))) Rbase)
      (fun q => by simp [Ridx, Rbase, bagAdd, v2BagOfArrPrefix, v2BagOfOptPtr, bagEmpty]) hTc'
    exact hQ 15#32 te1 lh' ln' ng' 0#64 0#64 tmpFv0 nIdxInit1 0#64 nAdd0
      ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 lctxN'
      H' ext1 ed0 td1 m' hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx1 hadd0 hrul0
      (by rw [hnIdxEq]; omega) (by simp) (by omega) hng' hle0' hKeep1
      (fun k hk hkl => by
        obtain ⟨nm, hL, hR⟩ := hAddLive0 k hk hkl
        exact ⟨nm, liveNameIn_mono_on hle0' v2Step hR hL,
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega)
            (v2RMono hle0' hR)⟩)
      (fun h => absurd h (by decide)) hTc''
  have hIndC1 := liveExprIn_mono_on hle01 v2Step hIndCR0 hIndC0
  have hIndCNe : indConst ≠ 0#64 := by
    cases indConstE with
    | bvar _ => rcases hIndC1 with ⟨_, hc, _⟩; exact hc.1
    | fvar _ => rcases hIndC1 with ⟨_, hc, _⟩; exact hc.1
    | mvar _ => rcases hIndC1 with ⟨_, hc, _⟩; exact hc.1
    | sort _ => rcases hIndC1 with ⟨_, hc, _⟩; exact hc.1
    | const _ _ => rcases hIndC1 with ⟨_, _, hc, _⟩; exact hc.1
    | app _ _ => rcases hIndC1 with ⟨_, _, hc, _⟩; exact hc.1
    | lam _ _ _ _ => rcases hIndC1 with ⟨_, _, _, hc, _⟩; exact hc.1
    | forallE _ _ _ _ => rcases hIndC1 with ⟨_, _, _, hc, _⟩; exact hc.1
    | letE _ _ _ _ _ => rcases hIndC1 with ⟨_, _, _, _, hc, _⟩; exact hc.1
    | lit _ => rcases hIndC1 with ⟨_, hc, _⟩; exact hc.1
    | mdata _ _ => rcases hIndC1 with ⟨_, _, hc, _⟩; exact hc.1
    | proj _ _ _ => rcases hIndC1 with ⟨_, _, _, hc, _⟩; exact hc.1
  have hIndCR1 : HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
    Ridx)))) indConst :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega)
      (v2RMono hle01 hIndCR0)
  conv => arg 4; whnf
  obtain ⟨_, hm1_ic⟩ : ∃ R, (cell64 (st + 104#64) indConst ⋆ R) m1 := by
    have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
  sym => fsteps; ftactic =>
    clear hm1_ic
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_inc_step hInc hIndCNe hTc1 (v2_pos_liveExpr_liveObj hIndC1) (Or.inr (Or.inr
      hIndCR1))
      fun m2 hle12 hTc2 => ?_
    let H2 := LkHeapMap.incAtN H1 indConst 1
    have hle12_r : LkHeapLeOn (HeapReach H1 (rcSupp Ridx)) H1 H2 :=
      hle12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp
    have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H2 :=
      lkHeapLeOn_reach_trans hle01
        (hle12_r.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp)
    have hIndC2 := liveExprIn_mono_on hle02 v2Step hIndCR0 hIndC0
    obtain ⟨_, hm2_ld⟩ : ∃ R, (cell64 (st + 104#64) indConst ⋆ cell64 (st + 48#64) nparams ⋆
      R) m2 := by
      have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
    sym => fsteps; ftactic =>
      clear hm2_ld
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_rec_mk_app_n_step (argPtrs := params) hMkAppN hIndCNe (by omega) (by
        rw [hpL]; decide)
        hTc2 hIndC2
        (fun k hk hkl => by
          obtain ⟨fid, hL0, hR0⟩ := hPar0 k hk hkl
          exact ⟨.fvar fid, liveExprIn_mono_on hle02 v2Step hR0 hL0,
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega)
              (v2RMono hle02 hR0)⟩)
        (fun mx => by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; constructor <;>
            (intro h; fperm h))
        fun mty0 H3 m3 hle23 hmty0Ok hTc3 => ?_
      have hle23_r : LkHeapLeOn (HeapReach H2 (rcSupp Ridx)) H2 H3 :=
        hle23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp
      have hle13 := lkHeapLeOn_reach_trans hle12_r hle23_r
      -- `mty = (mty0 != 0) ? mk_app_n(mty0, nindices, indices) : 0`
      refine wp_join_group (ts := [i64])
        (fun (mty, ()) m4 => ∃ H4, LkHeapLeOn (HeapReach H1 (rcSupp Ridx)) H1 H4 ∧
          (mty ≠ 0#64 → ∃ e, LiveExprIn H4 mty e) ∧
          v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H4 ext1 ed0 td1 lctxN1
            (bagAdd (v2BagOfOptPtr mty) Ridx)
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta0
              (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 0#64 nAdd0
                  indices1 added0 rulesArr0 F))) m4)
        (fun _Jm ⟨mty, ()⟩ m4 ⟨H4, hle14, hmtyOk, hTc4⟩ => by
          have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H4 :=
            lkHeapLeOn_reach_trans hle01
              (hle14.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp)
          by_cases hmty0 : mty = 0#64
          · subst hmty0
            have hTc4' := v2_pos_tcPre_rebag (R2 := Ridx)
              (fun q => by simp [Ridx, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc4
            sym => fsteps; ftactic => exact hRetOom (by omega) hle04 hTc4'
          · obtain ⟨mtyE, hmtyE⟩ := hmtyOk hmty0
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_rec_mk_short_name_step hMkNm (by decide) hTc4
                fun nmT H5 m5 hle45 hnmTOk hTc5 => ?_
              have hle45_r : LkHeapLeOn (HeapReach H4 (rcSupp Ridx)) H4 H5 :=
                hle45.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp
              have hle15 := lkHeapLeOn_reach_trans hle14 hle45_r
              have hle05 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H5 :=
                lkHeapLeOn_reach_trans hle04
                  (hle45_r.anti fun p hp => heapReach_mono_roots
                    (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp)
              by_cases hnm0 : nmT = 0#64
              · subst hnm0
                sym => fsteps; ftactic =>
                  have hTc5_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr mty) Ridx)
                    (fun q => by simp [Ridx, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc5
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hmty0 hTc5_d fun _ H6 m6 hle56 hTc6 => ?_
                  have hle06 := lkHeapLeOn_reach_trans hle05
                    (hle56.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp)
                  simp only [wp_ret, vals, Arg.val]
                  exact hRetOom (by omega) hle06 hTc6
              · have hnmTL := hnmTOk hnm0
                have hmtyE5 := liveExprIn_mono_on hle45 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr, hmty0,
                      ↓reduceIte, bagSingle]; omega)) hmtyE
                have hPfx5 := liveNameIn_mono_on hle05 v2Step
                  (TwoZoneReach.root (by
                    have hne : ngPfx ≠ 0#64 := by
                      cases pfxNm with
                      | anonymous => rw [hPfx0]; decide
                      | str _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
                      | num _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
                    simp only [rcSupp, Rbase, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte,
                      bagSingle]; omega)) hPfx0
                sym => fsteps; ftactic =>
                  have hTc5_cd := v2_pos_tcPre_rebag
                    (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr nmT)
                      (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat
                        indices1) rest))))
                    (fun q => by simp only [Ridx, Rbase, bagAdd]; omega) hTc5
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_rec_lctx_mk_cdecl_step hMkCd hNgNe (by omega) hPfx5 hnmTL
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hnm0,
                        ↓reduceIte, bagSingle]; omega))
                    hmtyE5
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hmty0,
                        ↓reduceIte, bagSingle]; omega))
                    hTc5_cd fun maj H6 lh2 ln2 ng2 lctxN2 m6 hle56 hng2 _ hmajOk hTc6 => ?_
                  have hng2Le : ng2.toNat ≤ ng1.toNat + 1 := by
                    rcases hng2 with rfl | rfl
                    · omega
                    · bv_omega
                  have hTc6_d1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr nmT)
                    (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr maj) Ridx)))
                    (fun q => by simp only [Ridx, Rbase, bagAdd]; omega) hTc6
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hnm0 hTc6_d1 fun _ H7 m7 hle67 hTc7 => ?_
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hmty0 hTc7 fun _ H8 m8 hle78 hTc8 => ?_
                  have hle58_r : LkHeapLeOn (HeapReach H5 (rcSupp Ridx)) H5 H8 :=
                    lkHeapLeOn_reach_trans
                      (hle56.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp)
                      (lkHeapLeOn_reach_trans
                        (hle67.anti fun p hp => heapReach_mono_roots
                          (fun q hq => by
                            simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp)
                        (hle78.anti fun p hp => heapReach_mono_roots
                          (fun q hq => by
                            simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp))
                  have hle18 := lkHeapLeOn_reach_trans hle15 hle58_r
                  have hle08 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H8 :=
                    lkHeapLeOn_reach_trans hle05
                      (hle58_r.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp)
                  by_cases hmaj0 : maj = 0#64
                  · subst hmaj0
                    have hTc8' := v2_pos_tcPre_rebag (R2 := Ridx)
                      (fun q => by simp [Ridx, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc8
                    sym => fsteps; ftactic => exact hRetOom (by omega) hle08 hTc8'
                  · obtain ⟨majFid, hmajL6, _, _⟩ := hmajOk hmaj0
                    have hle68 : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd (v2BagOfOptPtr maj)
                      Ridx))) H6 H8 :=
                      lkHeapLeOn_reach_trans
                        (hle67.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                        (hle78.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    have hmajL8 := liveExprIn_mono_on hle68 v2Step
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hmaj0,
                          ↓reduceIte, bagSingle]; omega)) hmajL6
                    let Rest8 : Mem 64 → Prop :=
                      LkTwoZoneExtInv rt H8 LkPersistMap.empty ext1 ⋆
                      td1.mem (H8, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H8, ext1) envRaw ⋆
                      v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 te1
                        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params
                          ta0
                          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0
                            uv0 vv0 xs0
                            (cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                             cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
                             cell (t := i32) (st + 144#64) isK ⋆ cell (t :=
                               i32) (st + 156#64) hasLE ⋆
                             cell64 (st + 224#64) nIdxInit1 ⋆ cell64 (st + 256#64) nAdd0 ⋆
                             array64 (st + 400#64) indices1 ⋆ array64 (st + 1040#64) added0 ⋆
                             array64 (st + 4400#64) rulesArr0 ⋆ F)))
                    have hm8_mj : (cell64 (st + 232#64) 0#64 ⋆ Rest8) m8 := by
                      have hm := hTc8.2.2.2.2.2.2.2.2.2.2.2
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                        v2RecFullExtraMem at hm
                      dsimp only [Rest8]; unfold v2IndTcOuterMem v2IndPosExtraMem
                        v2RecBuildExtraMem; fperm hm
                    obtain ⟨hStOk, hm8s⟩ := store_cell64 maj hm8_mj
                    let m8s := storeMem m8 i64 (st + 232#64) maj
                    rw [wp_let]
                    refine ⟨fun h => absurd h (by simp [Arg.val, liftCmp, CmpOp.evalBits, hmaj0]),
                      fun _ => ?_⟩
                    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
                    rw [wp_store]; refine ⟨hStOk, ?_⟩
                    clear hm8_mj hStOk
                    let Rmaj' := bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (v2BagOfOptPtr
                      maj)
                    have hTc8s : v2IndTcPre st rt pool envRaw stRaw lh2 ln2 te1 H8 ext1 ed0 td1
                      lctxN2
                        (bagAdd Rmaj' Rbase)
                        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params
                          ta0
                          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0
                            uv0 vv0 xs0
                            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1
                              maj nAdd0
                              indices1 added0 rulesArr0 F))) m8s :=
                      v2_rec_full_tcPre_upd (lh2 := lh2) (ln2 := ln2) (ng2 := ng2) (mC2 := 0#64)
                        (nMin2 := 0#64) (tf2 := tmpFv0) (nIdx2 := nIdxInit1) (mMaj2 := maj)
                        (nAdd2 := nAdd0) (e2 := te1) (ta2 := ta0) (min2 := minors0) (ti2 := ti0)
                        (ui2 := ui0) (bu2 := bu0) (uv2 := uv0) (vv2 := vv0) (xs2 := xs0)
                        (idx2 := indices1) (add2 := added0) (rul2 := rulesArr0)
                        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                        hTc8 hTc8.2.2.2.2.2.2.2.1
                        (by
                          have hEq : bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
                              (bagAdd (v2BagOfOptPtr maj) Ridx))) =
                              bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh2)
                                (bagAdd Rmaj' Rbase))) := by
                            funext q; simp only [Ridx, Rmaj', Rbase, bagAdd]; omega
                          exact hEq ▸ hTc8.2.2.2.2.2.2.2.2.1)
                        (by
                          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                            v2RecBuildExtraMem v2RecFullExtraMem
                          dsimp only [Rest8] at hm8s
                          unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm8s
                          fperm hm8s)
                    have hIdx8 : ∀ k (_hk : k < nindices.toNat) (hkl : k < indices1.length),
                        ∃ fid, LiveExprIn H8 (indices1[k]'hkl) (.fvar fid) ∧
                          HeapReach H8 (rcSupp (bagAdd Rmaj' Rbase)) (indices1[k]'hkl) := by
                      intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hIdx1Ok k hk hkl
                      exact ⟨fid, liveExprIn_mono_on hle18 v2Step hR hL,
                        heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Ridx, Rmaj', Rbase, bagAdd] at hq ⊢; omega)
                          (v2RMono hle18 hR)⟩
                    have hmMaj8 : ∃ majFid, LiveExprIn H8 maj (.fvar majFid) ∧
                        HeapReach H8 (rcSupp (bagAdd Rmaj' Rbase)) maj :=
                      ⟨majFid, hmajL8, TwoZoneReach.root (by
                        simp only [rcSupp, Rmaj', Rbase, bagAdd, v2BagOfOptPtr, hmaj0,
                          ↓reduceIte, bagSingle]; omega)⟩
                    have hmC := v2_dr_pass5a_mC_wp hIsSc hTag hGet hInc hDec hDecArr hMkStr hMkNm
                      hNil hConsNm hConsLvl hConsRule hMkAppN hMkApp hMkSort hMkPi hMkCd hInfImp
                      hBuildMinor hBuildRule hCval hBox hRvMk hRvFin hCiRec hAddC hNgNe hTiNe hUiNe
                      hnpLe hniLe hctLen hpL hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0
                      hrul0 hidx1 hnIdxEq (by omega) hngMax hArAll hLps0 hLpsR0 hCtors0 hCtorsR0
                      hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hLvls0 hLvlDb hLvlsR0
                      hElim0 hElimDb hElimR0 hPfx0 hPar0 hAddLive0
                      hIdx8 hmMaj8 hle08 hKeep1 hTc8s hQ
                    dsimp only [v2DrPass5aMCExpr, v2DrPass5aTailExpr] at hmC; exact hmC)
        (fun Jm hJm => by
          by_cases hm0 : mty0 = 0#64
          · subst hm0; sym => fsteps; ftactic => exact ⟨H3, hle13, fun h => absurd rfl h, hTc3⟩
          · obtain ⟨mty0E, hmty0E⟩ := hmty0Ok hm0
            obtain ⟨_, hm3_ni⟩ : ∃ R, (cell64 (st + 216#64) nindices ⋆ R) m3 := by
              have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
            sym => fsteps; ftactic =>
              clear hm3_ni; apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_rec_mk_app_n_step (argPtrs := indices1) hMkAppN hm0 (by omega)
                (by rw [hidx1]; decide) hTc3 hmty0E
                (fun k hk hkl => by
                  obtain ⟨fid, hL1, hR1⟩ := hIdx1Ok k hk hkl
                  exact ⟨.fvar fid, liveExprIn_mono_on hle13 v2Step hR1 hL1,
                    heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega)
                      (v2RMono hle13 hR1)⟩)
                (fun mx => by
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    v2RecFullExtraMem
                  constructor <;> (intro h; fperm h))
                fun mty H4 m4 hle34 hmtyOk hTc4 => ?_
              have hle14 := lkHeapLeOn_reach_trans hle13
                (hle34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, Ridx, Rbase, bagAdd] at hq ⊢; omega) hp)
              dsimp only [wp]; exact hJm (mty, ()) m4 ⟨H4, hle14, hmtyOk, hTc4⟩)

#assert_std3 v2_dr_pass5a_tail_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5aTail
