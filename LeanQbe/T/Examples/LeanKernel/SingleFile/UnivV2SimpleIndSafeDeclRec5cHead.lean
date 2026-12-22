/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5c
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5cHead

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
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeDeclRec5c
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
    throwError "SingleFile.UnivV2SimpleIndSafeDeclRec5cHead leaked arch imports: {arch.toList}"

public section

/-! ## 1. Continuation Extractors & Level/List Helpers -/

/-- Exact continuation after `if (rec_ty == 0ULL) return OOM;` (Pass 5c `rec_lps`/`rec_lvls`). -/
@[expose] def v2DrPass5cLpsExpr (st rt recTy : BitVec 64) : Expr Val Cont [i32] :=
  v2DrSkip 3
    (v2KGrpB0 (ts := [i64]) (fun _ _ => True) (recTy, ())
      (v2DrSkip 35 (v2DrPass5cHeadExpr st rt)))

/-- Exact continuation after `lk_dec(rt, capp);` (Pass 5c `rt2..rt5`, `rec_ty`). -/
@[expose] def v2DrPass5cPiChainExpr (st rt rt1 : BitVec 64) : Expr Val Cont [i32] :=
  v2DrSkip 1
    (v2KCall (bs := [i64]) (rt1, ())
      (v2DrSkip 21 (v2DrPass5cHeadExpr st rt)))

private theorem v2_liveLps_ne_zero {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : p ≠ 0#64 := by
  cases lps with
  | nil => rw [h]; decide
  | cons _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem v2_liveLps_liveObj {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : LkLiveObjAtH H p := by
  cases lps with
  | nil => rw [h]; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · simp [LkPersistMap.empty] at hp

private theorem v2_liveLevel_ne_zero {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : p ≠ 0#64 := by
  cases u with
  | zero => rw [h]; decide
  | succ _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | max _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | imax _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | param _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | mvar _ => rcases h with ⟨_, hc, _⟩; exact hc.1

private theorem v2_liveLevel_liveObj {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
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

private theorem v2_liveLevel_tag_info {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    (h : LiveLevelIn H p u) :
    (u = .zero ∧ isTaggedScalar p = true) ∨
    (∃ (tg : Nat) (objs : List (BitVec 64)) (sc : List UInt8),
      tg < 256 ∧ (u = .param (match u with | .param n => n | _ => .anonymous) ↔ tg = 4) ∧
      LkTwoZoneCtor H LkPersistMap.empty p tg objs sc ∧
      (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (BitVec.ofNat 32 tg, ()) m → lkObjTagSpec (p,
        ()) m Q X) ∧
      (tg = 4 → ∃ pid uNm, u = .param uNm ∧ objs = [pid] ∧ LiveNameIn H pid uNm ∧
        TwoZoneEdge H LkPersistMap.empty p pid ∧
        (∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (pid, ()) m → lkCtorGetSpec (p, 0#32,
          ()) m Q X))) := by
  have hTagOf : ∀ {tg : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      tg < 256 → LkTwoZoneCtor H LkPersistMap.empty p tg objs sc →
      ∀ m, LkLiveHeapInv rt H m → ∀ Q X, Q (BitVec.ofNat 32 tg, ()) m → lkObjTagSpec (p,
        ()) m Q X := by
    intro tg objs sc htg hc m hLh Q X hQ
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
    rcases hc.2.2 with ⟨o, ho, htgO, _, _⟩ | ⟨_, hp, _⟩
    · obtain ⟨_, hObj⟩ := lkLiveHeapInv_obj_sep hLh ho
      dsimp only [LkHeapObj.atPtr] at hObj
      refine ⟨o.hdr, _, by fperm hObj, ?_⟩
      have hEq : BitVec.setWidth 32 o.hdr.tag = BitVec.ofNat 32 tg := by
        apply BitVec.eq_of_toNat_eq; simp [htgO]
      rw [hEq]; exact hQ
    · simp [LkPersistMap.empty] at hp
  cases u with
  | zero => exact Or.inl ⟨rfl, by rw [h]; decide⟩
  | succ _ =>
    rcases h with ⟨a, hc, _⟩
    exact Or.inr ⟨1, [a], _, by decide, by simp, hc, hTagOf (by decide) hc, fun h4 => by omega⟩
  | max _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact Or.inr ⟨2, [a, b], _, by decide, by simp, hc, hTagOf (by decide) hc, fun h4 => by omega⟩
  | imax _ _ =>
    rcases h with ⟨a, b, hc, _⟩
    exact Or.inr ⟨3, [a, b], _, by decide, by simp, hc, hTagOf (by decide) hc, fun h4 => by omega⟩
  | param uNm =>
    rcases h with ⟨pid, hc, hnm⟩
    have ⟨hed, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hc (k := 0) (by simp) (by simp)
    exact Or.inr ⟨4, [pid], _, by decide, by simp, hc, hTagOf (by decide) hc,
      fun _ => ⟨pid, uNm, rfl, rfl, hnm, hed, hGet (by decide)⟩⟩
  | mvar _ =>
    rcases h with ⟨a, hc, _⟩
    exact Or.inr ⟨5, [a], _, by decide, by simp, hc, hTagOf (by decide) hc, fun h4 => by omega⟩

private theorem v2_cell64_as_array64_singleton (a v : BitVec 64) :
    array64 a [v] = cell64 a v := by
  funext m; simp [array64, sep_emp]

/-! ## 2. Pass 5c `rec_lps`/`rec_lvls` Branch (`v2_dr_pass5c_lps_wp`) -/

private theorem v2_dr_pass5c_after_lps_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 recTy recLps recLvls : BitVec 64}
    {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 rulesArr1 lctxN1 : List (BitVec 64)}
    {H0 H1 HJ : LkHeapMap} {ext0 ext1 : AllocMap}
    {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm : LkName} {indConstE recTyE : LkExpr}
    {recLpsV : List LkName} {recLvlUs : List LkLevel}
    {ctorList : List LkConstructor} {F : Mem 64 → Prop} {mJ : Mem 64}
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64) (hnMinEq : nMin1.toNat = ctorList.length)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hta1 : ta1.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (hui1 : ui1.length = 16) (hbu1 : bu1.length = 64) (huv1 : uv1.length = 64)
    (hvv1 : vv1.length = 64) (hxs1 : xs1.length = 32) (hidx1 : indices1.length = 16)
    (hrul1 : rulesArr1.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat)
    (hng1Bud : ng1.toNat + ctorList.length * 20000 ≤ ngIdx0.toNat + 2600000)
    (hngMax : ngIdx0.toNat + 2600000 ≤ 0xFFFFFFFF)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indConst)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) recNm)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (params[k]'hkl))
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
    (hRecTyNe : recTy ≠ 0#64) (hRecTyJ : LiveExprIn HJ recTy recTyE)
    (hRecLpsOk : recLps ≠ 0#64 → LiveLpsIn HJ recLps recLpsV)
    (hRecLvlsOk : recLvls ≠ 0#64 → LiveLevelsIn HJ recLvls recLvlUs ∧
      ∀ u ∈ recLvlUs, u.DepthBounded)
    (hle0J : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 HJ)
    (hle1J : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat
      minors1) (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H1 HJ)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTcJ : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 HJ ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
        (bagAdd (v2BagOfOptPtr recTy)
          (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
            (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
              (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2DrExtra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC1 nMin1 tmpFv1
        lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 isK hasLE
        params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 F) mJ)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5cAfterLpsExpr st rt recTy recLps recLvls) mJ := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  conv => arg 4; whnf
  refine wp_join_group (ts := [])
    (fun () mE =>
      ∃ (HE : LkHeapMap),
        LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HE ∧
        v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 HE ext1 ed0 td1 lctxN1
          (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) Rbase1)))
          (v2DrExtra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC1 nMin1
            tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 isK hasLE
            params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 F) mE)
    (fun _JE () mE ⟨HE, hle0E, hTcE⟩ => by
      have hTcE_1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recLvls) Rbase1)))
        (fun q => by simp only [bagAdd]; omega) hTcE
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_dec_extra_step hDec hRecTyNe hTcE_1 fun _ H2 m2 hleE2 hTc2 => ?_
      have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H2 :=
        lkHeapLeOn_reach_trans hle0E
          (hleE2.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
      refine wp_join_group (ts := [])
        (fun () m3 => ∃ H3, LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H3 ∧
          v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3 ext1 ed0 td1 lctxN1
            (bagAdd (v2BagOfOptPtr recLvls) Rbase1)
            (v2DrExtra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC1 nMin1
              tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 isK hasLE
              params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 F) m3)
        (fun _J1 () m3 ⟨H3, hle03, hTc3⟩ => by
          refine wp_join_group (ts := [])
            (fun () m4 => ∃ H4, LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H4 ∧
              v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H4 ext1 ed0 td1 lctxN1 Rbase1
                (v2DrExtra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC1
                  nMin1 tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 isK hasLE
                  params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 F) m4)
            (fun _J2 () m4 ⟨H4, hle04, hTc4⟩ => by
              sym => fsteps; ftactic =>
                exact hQ 15#32 te1 lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 nAdd0
                  ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 lctxN1
                  H4 ext1 ed0 td1 m4 hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1 hadd0 hrul1
                  hnIdxLe (by omega) (by omega) (by omega) hle04 hKeep1
                  (v2_dr_add_live_mono hAddLive0 hle04) (fun h => absurd h (by decide)) hTc4)
            (fun J2 hJ2 => by
              by_cases hlv0 : recLvls = 0#64
              · subst hlv0; sym => fsteps; ftactic =>
                  exact ⟨H3, hle03, v2_pos_tcPre_rebag
                    (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
                    hTc3⟩
              · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hlv0 hTc3 fun _ H4 m4 hle34 hTc4 => ?_
                  have hle04 := lkHeapLeOn_reach_trans hle03
                    (hle34.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by
                        simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
                  dsimp only [wp]; exact hJ2 () m4 ⟨H4, hle04, hTc4⟩))
        (fun J1 hJ1 => by
          by_cases hlp0 : recLps = 0#64
          · subst hlp0; sym => fsteps; ftactic =>
              exact ⟨H2, hle02, v2_pos_tcPre_rebag
                (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc2⟩
          · sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_dec_extra_step hDec hlp0 hTc2 fun _ H3 m3 hle23 hTc3 => ?_
              have hle03 := lkHeapLeOn_reach_trans hle02
                (hle23.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by
                    simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
              dsimp only [wp]; exact hJ1 () m3 ⟨H3, hle03, hTc3⟩))
    (fun JE hJE => by
      by_cases hlp0 : recLps = 0#64
      · subst hlp0; sym => fsteps; ftactic => exact ⟨HJ, hle0J, hTcJ⟩
      · by_cases hlv0 : recLvls = 0#64
        · subst hlv0; sym => fsteps; ftactic => exact ⟨HJ, hle0J, hTcJ⟩
        · sym => fsteps_nogrp; ftactic =>
            have hmCJ : ∃ mCFid, LiveExprIn HJ mC1 (.fvar mCFid) ∧
              HeapReach HJ (rcSupp Rbase1) mC1 := by
              obtain ⟨fid, hL, hR⟩ := hmC1Ok
              exact ⟨fid, liveExprIn_mono_on hle1J v2Step hR hL, v2RMono hle1J hR⟩
            have hMinJ : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
                ∃ fid, LiveExprIn HJ (minors1[k]'hkl) (.fvar fid) ∧
                  HeapReach HJ (rcSupp Rbase1) (minors1[k]'hkl) := by
              intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hMin1Ok k hk hkl
              exact ⟨fid, liveExprIn_mono_on hle1J v2Step hR hL, v2RMono hle1J hR⟩
            obtain ⟨hRecLvlsJ, hRecLvlsDbJ⟩ := hRecLvlsOk hlv0
            have h5c := v2_dr_pass5c_rules_wp hIsSc hGet hInc hDec hDecArr hNil hConsNm
              hConsRule hBuildRule hCval hBox hRvMk hRvFin hCiRec hAddC hNgNe hUiNe hnpLe hniLe
              hctLen hnMinEq hpL hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
              hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1 hrul1 hnIdxLe hng1Bud hngMax hArAll
              hCtors0 hCtorsR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hPfx0 hPar0
              hAddLive0 hmCJ hMinJ hRecTyNe hRecTyJ hlp0 (hRecLpsOk hlp0) hlv0 hRecLvlsJ
              hRecLvlsDbJ hle0J hKeep1 hTcJ hQ
            dsimp only [v2DrPass5cRulesExpr, v2DrPass5cAfterLpsExpr, v2DrPass5cHeadExpr,
              v2DrPass5bExpr, v2DrPass5aTailExpr] at h5c
            exact h5c)

theorem v2_dr_pass5c_lps_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 recTy : BitVec 64} {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 rulesArr1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm : LkName} {indConstE recTyE : LkExpr}
    {elimLvlV : LkLevel} {lps : List LkName} {lvlUs : List LkLevel}
    {ctorList : List LkConstructor} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hConsLvl : Γ.Has "lk_list_cons" (v2ListConsSpec LiveLevelIn))
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64) (hnMinEq : nMin1.toNat = ctorList.length)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hta1 : ta1.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (hui1 : ui1.length = 16) (hbu1 : bu1.length = 64) (huv1 : uv1.length = 64)
    (hvv1 : vv1.length = 64) (hxs1 : xs1.length = 32) (hidx1 : indices1.length = 16)
    (hrul1 : rulesArr1.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat)
    (hng1Bud : ng1.toNat + ctorList.length * 20000 ≤ ngIdx0.toNat + 2600000)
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
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m1)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5cLpsExpr st rt recTy) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  have hSub01 : ∀ q, rcSupp Rbase q → rcSupp Rbase1 q := fun q hq => by
    simp only [rcSupp, Rbase1, bagAdd] at hq ⊢; omega
  conv => arg 4; whnf
  refine wp_join_group (ts := [i64, i64])
    (fun (recLps, recLvls, ()) mJ =>
      ∃ (HJ : LkHeapMap) (recLpsV : List LkName) (recLvlUs : List LkLevel),
        LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HJ ∧
        LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 HJ ∧
        LiveExprIn HJ recTy recTyE ∧
        (recLps ≠ 0#64 → LiveLpsIn HJ recLps recLpsV) ∧
        (recLvls ≠ 0#64 → LiveLevelsIn HJ recLvls recLvlUs ∧ ∀ u ∈ recLvlUs, u.DepthBounded) ∧
        v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 HJ ext1 ed0 td1 lctxN1
          (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) Rbase1)))
          (v2DrExtra st pool nparams indName indConst ngPfx ng1 nindices levels recNm mC1 nMin1
            tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 isK hasLE
            params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 F) mJ)
    (fun _J ⟨recLps, recLvls, ()⟩ mJ ⟨HJ, recLpsV, recLvlUs, hle0J, hle1J, hRecTyJ,
        hRecLpsOk, hRecLvlsOk, hTcJ⟩ => by
      have hAfter := v2_dr_pass5c_after_lps_wp hIsSc hGet hInc hDec hDecArr hNil hConsNm
        hConsRule hBuildRule hCval hBox hRvMk hRvFin hCiRec hAddC hNgNe hUiNe hnpLe hniLe
        hctLen hnMinEq hpL hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
        hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1 hrul1 hnIdxLe hng1Bud hngMax hArAll
        hCtors0 hCtorsR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hPfx0 hPar0
        hAddLive0 hmC1Ok hMin1Ok hRecTyNe hRecTyJ hRecLpsOk hRecLvlsOk hle0J hle1J hKeep1 hTcJ hQ
      dsimp only [v2DrPass5cAfterLpsExpr, v2DrPass5cHeadExpr,
        v2DrPass5bExpr, v2DrPass5aTailExpr] at hAfter
      exact hAfter)
    (fun J hJ => ?_)
  have hLps1 := liveLpsIn_mono_on hle01 v2Step hLpsR0 hLps0
  have hLvls1 := liveLevelsIn_mono_on hle01 v2Step hLvlsR0 hLvls0
  have hElim1 := liveLevelIn_mono_on hle01 v2Step hElimR0 hElim0
  have hLpsNe : lparams ≠ 0#64 := v2_liveLps_ne_zero hLps1
  have hLvlsNe : levels ≠ 0#64 := (v2_liveLevels_liveObj hLvls1).1
  have hElimNe : elimLvl ≠ 0#64 := v2_liveLevel_ne_zero hElim1
  have hLpsR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr recTy)
      Rbase1))) lparams :=
    heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) (v2RMono hle01 hLpsR0)
  have hElimR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr recTy)
      Rbase1))) elimLvl :=
    heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) (v2RMono hle01 hElimR0)
  obtain ⟨_, hm1_el⟩ : ∃ R, (cell64 (st + 120#64) elimLvl ⋆ cell64 (st + 40#64) lparams ⋆
      cell64 (st + 96#64) levels ⋆ R) m1 := by
    have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
      v2RecFullExtraMem at hm
    exact ⟨_, by fperm hm⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (ts := [])
      (fun () mE => mE = m1)
      (fun _Jelse () mE hmE => by
        subst hmE
        sym => fsteps; ftactic =>
          clear hm1_el
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_inc_step hInc hLpsNe hTc1 (v2_liveLps_liveObj hLps1)
            (Or.inr (Or.inr (heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
              hLpsR1)))
            fun m2 hle12 hTc2 => ?_
          obtain ⟨hle02, hle12_r⟩ := v2_dr_le_step hSub01
            (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
            hle01 (LkHeapLeOn.refl _ H1) hle12
          have hLvls2 := liveLevelsIn_mono_on hle02 v2Step hLvlsR0 hLvls0
          have hLvlsR2 : HeapReach (LkHeapMap.incAtN H1 lparams 1)
              (rcSupp (bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
                (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr recTy) Rbase1)))))) levels :=
            heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
              (v2RMono hle02 hLvlsR0)
          obtain ⟨_, hm2_ld⟩ : ∃ R, (cell64 (st + 40#64) lparams ⋆ cell64 (st + 96#64) levels ⋆
              R) m2 := by
            have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              v2RecFullExtraMem at hm
            exact ⟨_, by fperm hm⟩
          sym => fsteps; ftactic =>
            clear hm2_ld
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_pos_inc_step hInc hLvlsNe hTc2 (v2_liveLevels_liveObj hLvls2).2
              (Or.inr (Or.inr hLvlsR2)) fun m3 hle23 hTc3 => ?_
            obtain ⟨hle03, hle13⟩ := v2_dr_le_step hSub01
              (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
              hle02 hle12_r hle23
            have hRecTy3 := liveExprIn_mono_on (lkHeapLeOn_reach_trans
                (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
              v2Step
              (TwoZoneReach.root (by
                simp only [v2BagOfOptPtr, hRecTyNe, ↓reduceIte, bagSingle]; omega))
              hRecTyL
            have hLps3 := liveLpsIn_mono_on hle03 v2Step hLpsR0 hLps0
            have hLvls3 := liveLevelsIn_mono_on hle03 v2Step hLvlsR0 hLvls0
            obtain ⟨_, hm3_ld⟩ : ∃ R, (cell64 (st + 96#64) levels ⋆ R) m3 := by
              have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
              exact ⟨_, by fperm hm⟩
            sym => fsteps; ftactic =>
              clear hm3_ld
              exact ⟨_, lps, lvlUs, hle03, hle13, hRecTy3, fun _ => hLps3,
                fun _ => ⟨hLvls3, hLvlDb⟩, hTc3⟩)
      (fun Jelse hJelse => by
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
          rcases v2_liveLevel_tag_info (rt := rt) hElim1 with ⟨rfl, hscT⟩ | ⟨tg, objs, sc, htgLt, _,
            hcEl, hTagEl, hParamEl⟩
          · simp only [hscT, ↓reduceIte]; sym => fsteps; ftactic => exact rfl
          · have hscF : isTaggedScalar elimLvl = false := hcEl.2.1
            simp only [hscF, Bool.false_eq_true, ↓reduceIte]
            have hLh1 : LkLiveHeapInv rt H1 m1 :=
              lkTwoZoneExt_to_liveHeapInv (by have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ _) m1)
                hTc1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine hTagEl m1 hLh1 _ _ ?_
              by_cases htg4 : tg = 4
              · subst htg4
                obtain ⟨pid, uNm, rfl, rfl, hpidNm, hedPid, hGetPid⟩ := hParamEl rfl
                have hpidNe : pid ≠ 0#64 := by
                  cases uNm with
                  | anonymous => rw [hpidNm]; decide
                  | str _ _ => rcases hpidNm with ⟨_, _, hc, _⟩; exact hc.1
                  | num _ _ => rcases hpidNm with ⟨_, _, hc, _⟩; exact hc.1
                sym => fsteps; ftactic =>
                  clear hm1_el
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine hGetPid m1 hLh1 _ _ ?_
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_inc_step hInc hpidNe hTc1 (v2_liveName_liveObj hpidNm)
                    (Or.inr (Or.inr (TwoZoneReach.step
                      (heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hElimR1)
                      hedPid)))
                    fun m2 hle12 hTc2 => ?_
                  obtain ⟨hle02, hle12_r⟩ := v2_dr_le_step hSub01
                    (fun q hq => by
                      simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                    hle01 (LkHeapLeOn.refl _ H1) hle12
                  have hLps2 := liveLpsIn_mono_on hle02 v2Step hLpsR0 hLps0
                  have hpidNm2 := liveNameIn_mono_on hle12 v2Step
                    (TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hElimR1)
                      hedPid) hpidNm
                  have hRecTy2 := liveExprIn_mono_on hle12 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe,
                        ↓reduceIte, bagSingle]; omega)) hRecTyL
                  obtain ⟨_, hm2_lp⟩ : ∃ R, (cell64 (st + 40#64) lparams ⋆ R) m2 := by
                    have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      v2RecFullExtraMem at hm
                    exact ⟨_, by fperm hm⟩
                  sym => fsteps; ftactic =>
                    clear hm2_lp
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_inc_step hInc hLpsNe hTc2 (v2_liveLps_liveObj hLps2)
                      (Or.inr (Or.inr (heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega)
                        (v2RMono hle02 hLpsR0))))
                      fun m3 hle23 hTc3 => ?_
                    obtain ⟨hle03, hle13⟩ := v2_dr_le_step hSub01
                      (fun q hq => by
                        simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                      hle02 hle12_r hle23
                    have hpidNm3 := liveNameIn_mono_on hle23 v2Step
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hpidNe,
                          ↓reduceIte, bagSingle]; omega)) hpidNm2
                    have hLps3 := liveLpsIn_mono_on hle03 v2Step hLpsR0 hLps0
                    have hRecTy3 := liveExprIn_mono_on hle23 v2Step
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe,
                          ↓reduceIte, bagSingle]; omega)) hRecTy2
                    obtain ⟨_, hm3_lp⟩ : ∃ R, (cell64 (st + 40#64) lparams ⋆ R) m3 := by
                      have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                        v2RecFullExtraMem at hm
                      exact ⟨_, by fperm hm⟩
                    sym => fsteps; ftactic =>
                      clear hm3_lp
                      have hTc3_c := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr pid)
                        (bagAdd (v2BagOfOptPtr lparams) (bagAdd (v2BagOfOptPtr recTy) Rbase1)))
                        (fun q => by simp only [Rbase1, Radded, Rbase, bagAdd]; omega) hTc3
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_rec_list_cons_step hConsNm hpidNe hLpsNe hTc3_c hpidNm3 hLps3
                        fun recLps H4 m4 hle34 hRecLps4 hTc4 => ?_
                      obtain ⟨hle04, hle14⟩ := v2_dr_le_step hSub01
                        (fun q hq => by
                          simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                        hle03 hle13 hle34
                      have hRecTy4 := liveExprIn_mono_on hle34 v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe,
                            ↓reduceIte, bagSingle]; omega)) hRecTy3
                      have hElim4 := liveLevelIn_mono_on hle04 v2Step hElimR0 hElim0
                      obtain ⟨_, hm4_el⟩ : ∃ R, (cell64 (st + 120#64) elimLvl ⋆
                          cell64 (st + 96#64) levels ⋆ R) m4 := by
                        have hm := hTc4.2.2.2.2.2.2.2.2.2.2.2
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                          v2RecFullExtraMem at hm
                        exact ⟨_, by fperm hm⟩
                      sym => fsteps; ftactic =>
                        clear hm4_el
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_inc_step hInc hElimNe hTc4 (v2_liveLevel_liveObj hElim4)
                          (Or.inr (Or.inr (heapReach_mono_roots
                            (fun q hq => by
                              simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                            (v2RMono hle04 hElimR0))))
                          fun m5 hle45 hTc5 => ?_
                        obtain ⟨hle05, hle15⟩ := v2_dr_le_step hSub01
                          (fun q hq => by
                            simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                          hle04 hle14 hle45
                        have hLvls5 := liveLevelsIn_mono_on hle05 v2Step hLvlsR0 hLvls0
                        have hRecTy5 := liveExprIn_mono_on hle45 v2Step
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe,
                              ↓reduceIte, bagSingle]; omega)) hRecTy4
                        have hRecLps5 : recLps ≠ 0#64 →
                            LiveLpsIn (LkHeapMap.incAtN H4 elimLvl 1) recLps (uNm :: lps) :=
                          fun hne => liveLpsIn_mono_on hle45 v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne,
                                ↓reduceIte, bagSingle]; omega)) (hRecLps4 hne)
                        obtain ⟨_, hm5_lv⟩ : ∃ R, (cell64 (st + 96#64) levels ⋆ R) m5 := by
                          have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2
                          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                            v2RecBuildExtraMem at hm
                          exact ⟨_, by fperm hm⟩
                        sym => fsteps; ftactic =>
                          clear hm5_lv
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_pos_inc_step hInc hLvlsNe hTc5 (v2_liveLevels_liveObj hLvls5).2
                            (Or.inr (Or.inr (heapReach_mono_roots
                              (fun q hq => by
                                simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                              (v2RMono hle05 hLvlsR0))))
                            fun m6 hle56 hTc6 => ?_
                          obtain ⟨hle06, hle16⟩ := v2_dr_le_step hSub01
                            (fun q hq => by
                              simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                            hle05 hle15 hle56
                          have hElim6 := liveLevelIn_mono_on hle06 v2Step hElimR0 hElim0
                          have hLvls6 := liveLevelsIn_mono_on hle06 v2Step hLvlsR0 hLvls0
                          have hRecTy6 := liveExprIn_mono_on hle56 v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, bagAdd, v2BagOfOptPtr,
                                hRecTyNe, ↓reduceIte, bagSingle]; omega)) hRecTy5
                          have hRecLps6 : recLps ≠ 0#64 →
                              LiveLpsIn (LkHeapMap.incAtN (LkHeapMap.incAtN H4 elimLvl 1) levels 1)
                                recLps (uNm :: lps) :=
                            fun hne => liveLpsIn_mono_on hle56 v2Step
                              (TwoZoneReach.root (by
                                simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne,
                                  ↓reduceIte, bagSingle]; omega)) (hRecLps5 hne)
                          obtain ⟨_, hm6_ld⟩ : ∃ R, (cell64 (st + 120#64) elimLvl ⋆
                              cell64 (st + 96#64) levels ⋆ R) m6 := by
                            have hm := hTc6.2.2.2.2.2.2.2.2.2.2.2
                            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                              v2RecBuildExtraMem v2RecFullExtraMem at hm
                            exact ⟨_, by fperm hm⟩
                          sym => fsteps; ftactic =>
                            clear hm6_ld
                            have hTc6_c := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr elimLvl)
                              (bagAdd (v2BagOfOptPtr levels) (bagAdd (v2BagOfOptPtr recLps)
                                (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
                              (fun q => by simp only [bagAdd]; omega) hTc6
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_rec_list_cons_step hConsLvl hElimNe hLvlsNe hTc6_c hElim6
                              hLvls6 fun recLvls H7 m7 hle67 hRecLvls7 hTc7 => ?_
                            obtain ⟨hle07, hle17⟩ := v2_dr_le_step hSub01
                              (fun q hq => by
                                simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                              hle06 hle16 hle67
                            have hRecTy7 := liveExprIn_mono_on hle67 v2Step
                              (TwoZoneReach.root (by
                                simp only [rcSupp, bagAdd, v2BagOfOptPtr,
                                  hRecTyNe, ↓reduceIte, bagSingle]; omega)) hRecTy6
                            have hRecLps7 : recLps ≠ 0#64 → LiveLpsIn H7 recLps (uNm :: lps) :=
                              fun hne => liveLpsIn_mono_on hle67 v2Step
                                (TwoZoneReach.root (by
                                  simp only [rcSupp, bagAdd, v2BagOfOptPtr,
                                    hne, ↓reduceIte, bagSingle]; omega)) (hRecLps6 hne)
                            dsimp only [wp]
                            exact hJ (recLps, recLvls, ()) m7
                              ⟨H7, uNm :: lps, .param uNm :: lvlUs, hle07, hle17, hRecTy7, hRecLps7,
                               fun hne => ⟨hRecLvls7 hne, fun u hu => by
                                 rcases List.mem_cons.mp hu with rfl | hu'
                                 · exact hElimDb
                                 · exact hLvlDb u hu'⟩, hTc7⟩
              · have htgNe : BitVec.ofNat 32 tg ≠ 4#32 := by
                  intro h; apply htg4
                  have h1 := congrArg BitVec.toNat h
                  simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1
                sym => fsteps; ftactic => exact rfl)

/-! ## 3. Pass 5c Pi-Chain (`rt2..rt5`, `rec_ty`) & Head (`ca0`, `capp`, `rt1`) -/

private theorem v2_dr_5c_opt_dec_join {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh1 ln1 x y : BitVec 64} {te1 : BitVec 32}
    {H1' H2' : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {lctxN1 : List (BitVec 64)} {Rbase1 : Bag} {F : Mem 64 → Prop} {m2' : Mem 64}
    {bD : Tup Cont [[]] → Blocks Val Cont [i32] [[]]}
    {eD : Tup Cont [[]] → Expr Val Cont [i32]}
    (_hle12 : LkHeapLeOn (HeapReach H1' (rcSupp (bagAdd (v2BagOfOptPtr x) Rbase1))) H1' H2')
    (_hy2 : y ≠ 0#64 → ∃ yE, LiveExprIn H2' y yE)
    (_hTc2 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H2' ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr y) (bagAdd (v2BagOfOptPtr x) Rbase1)) F m2')
    (hEn : ∀ (JD : Cont []),
      (∀ H3' m3', LkHeapLeOn (HeapReach H1' (rcSupp Rbase1)) H1' H3' →
        (y ≠ 0#64 → ∃ yE, LiveExprIn H3' y yE) →
        v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3' ext1 ed0 td1 lctxN1
          (bagAdd (v2BagOfOptPtr y) Rbase1) F m3' → JD () m3') →
      wp Γ Q (fun _ _ _ _ => False) (eD (JD, ())) m2')
    (hBd : ∀ (JD : Cont []) (H3' : LkHeapMap) (m3' : Mem 64),
      LkHeapLeOn (HeapReach H1' (rcSupp Rbase1)) H1' H3' →
      (y ≠ 0#64 → ∃ yE, LiveExprIn H3' y yE) →
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3' ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr y) Rbase1) F m3' →
      wp Γ Q (fun _ _ _ _ => False) (Blocks.get (bD (JD, ())) .here ()) m3') :
    wp Γ Q (fun _ _ _ _ => False) (.group (sig := [[]]) bD eD) m2' :=
  wp_join_group (ts := [])
    (fun () m3' => ∃ H3', LkHeapLeOn (HeapReach H1' (rcSupp Rbase1)) H1' H3' ∧
      (y ≠ 0#64 → ∃ yE, LiveExprIn H3' y yE) ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3' ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr y) Rbase1) F m3')
    (fun JD () m3' ⟨H3', hle3, hy3, hTc3⟩ => hBd JD H3' m3' hle3 hy3 hTc3)
    (fun JD hJD => hEn JD fun H3' m3' hle3 hy3 hTc3 => hJD () m3' ⟨H3', hle3, hy3, hTc3⟩)

private theorem v2_dr_5c_do_opt_dec {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh1 ln1 x y : BitVec 64} {te1 : BitVec 32}
    {H1' H2' : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {lctxN1 : List (BitVec 64)} {Rbase1 : Bag} {F : Mem 64 → Prop} {m2' : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hle12 : LkHeapLeOn (HeapReach H1' (rcSupp (bagAdd (v2BagOfOptPtr x) Rbase1))) H1' H2')
    (hy2 : y ≠ 0#64 → ∃ yE, LiveExprIn H2' y yE)
    (hTc2 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H2' ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr y) (bagAdd (v2BagOfOptPtr x) Rbase1)) F m2')
    (JD : Cont [])
    (hJD : ∀ H3' m3', LkHeapLeOn (HeapReach H1' (rcSupp Rbase1)) H1' H3' →
      (y ≠ 0#64 → ∃ yE, LiveExprIn H3' y yE) →
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H3' ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr y) Rbase1) F m3' → JD () m3') :
    wp Γ Q (fun _ _ _ _ => False)
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
               args := (Arg.var x, Arg.imm 0, ()) } fun p =>
        .jnz (Arg.var p.1)
          (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var x,
            ()) fun _ => .jump JD ())
          (.jump JD ())) m2' := by
  by_cases hx0 : x = 0#64
  · subst hx0
    sym => fsteps; ftactic =>
      exact hJD H2' m2'
        (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        hy2 (v2_pos_tcPre_rebag (fun q => by
          simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc2)
  · sym => fsteps; ftactic =>
      have hTc2_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr x) (bagAdd (v2BagOfOptPtr y)
        Rbase1)) (fun q => by simp only [bagAdd]; omega) hTc2
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_dec_extra_step hDec hx0 hTc2_d fun _ H3 m3 hle23 hTc3 => ?_
      have hle13 : LkHeapLeOn (HeapReach H1' (rcSupp Rbase1)) H1' H3 :=
        lkHeapLeOn_reach_trans
          (hle12.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hle23.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      have hy3 : y ≠ 0#64 → ∃ yE, LiveExprIn H3 y yE := fun hne => by
        obtain ⟨yE, hyE⟩ := hy2 hne
        exact ⟨yE, liveExprIn_mono_on hle23 v2Step
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hyE⟩
      dsimp only [wp]; exact hJD H3 m3 hle13 hy3 hTc3

private theorem v2_dr_5c_peel_mC_tf
    {st rt pool envRaw stRaw lh1 ln1 nparams indName indConst ngPfx ng1 nindices levels recNm
      mC1 nMin1 tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 : BitVec 64}
    {te1 isK hasLE : BitVec 32}
    {params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 lctxN1 : List (BitVec 64)}
    {H5 : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {m5 : Mem 64}
    (hTc5 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H5 ext1 ed0 td1 lctxN1 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m5) :
    (cell64 (st + 240#64) mC1 ⋆ cell64 (st + 264#64) tmpFv1 ⋆
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext1 ⋆
       td1.mem (H5, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H5, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
           (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
            cell64 (st + 248#64) nMin1 ⋆ array64 (st + 528#64) minors1 ⋆
            array64 (st + 2352#64) ti1 ⋆ array64 (st + 2480#64) ui1 ⋆
            array64 (st + 2608#64) bu1 ⋆ array64 (st + 3120#64) uv1 ⋆
            array64 (st + 3632#64) vv1 ⋆ array64 (st + 4144#64) xs1 ⋆
            v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArr1 F)))) m5 := by
  have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
  unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm

private theorem v2_dr_5c_upd_mC_tf
    {st rt pool envRaw stRaw lh1 ln1 nparams indName indConst ngPfx ng1 nindices levels recNm
      mC1 nMin1 tmpFv1 lparams origTy ctors elimLvl nIdxInit1 mMaj1 nAdd0 : BitVec 64}
    {te1 isK hasLE : BitVec 32}
    {params ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 lctxN1 : List (BitVec 64)}
    {H5 : LkHeapMap} {ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {m5 m5s : Mem 64}
    (hTc5 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H5 ext1 ed0 td1 lctxN1 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m5)
    (hm5s : (cell64 (st + 264#64) mC1 ⋆ cell64 (st + 240#64) mC1 ⋆
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext1 ⋆
       td1.mem (H5, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H5, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1
         (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
           (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
            cell64 (st + 248#64) nMin1 ⋆ array64 (st + 528#64) minors1 ⋆
            array64 (st + 2352#64) ti1 ⋆ array64 (st + 2480#64) ui1 ⋆
            array64 (st + 2608#64) bu1 ⋆ array64 (st + 3120#64) uv1 ⋆
            array64 (st + 3632#64) vv1 ⋆ array64 (st + 4144#64) xs1 ⋆
            v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArr1 F)))) m5s) :
    v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H5 ext1 ed0 td1 lctxN1 R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 mC1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m5s :=
  v2_rec_full_tcPre_upd (lh2 := lh1) (ln2 := ln1) (ng2 := ng1) (mC2 := mC1)
    (nMin2 := nMin1) (tf2 := mC1) (nIdx2 := nIdxInit1) (mMaj2 := mMaj1)
    (nAdd2 := nAdd0) (e2 := te1) (ta2 := ta1) (min2 := minors1) (ti2 := ti1)
    (ui2 := ui1) (bu2 := bu1) (uv2 := uv1) (vv2 := vv1) (xs2 := xs1)
    (idx2 := indices1) (add2 := added0) (rul2 := rulesArr1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hTc5 hTc5.2.2.2.2.2.2.2.1 hTc5.2.2.2.2.2.2.2.2.1
    (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        unfold v2IndTcOuterMem v2IndPosExtraMem at hm5s; fperm hm5s)

theorem v2_dr_pass5c_pi_chain_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 rt1 : BitVec 64} {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 rulesArr1 lctxN1 : List (BitVec 64)}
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
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hConsLvl : Γ.Has "lk_list_cons" (v2ListConsSpec LiveLevelIn))
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hInfImp : Γ.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64) (hnMinEq : nMin1.toNat = ctorList.length)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hta1 : ta1.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (hui1 : ui1.length = 16) (hbu1 : bu1.length = 64) (huv1 : uv1.length = 64)
    (hvv1 : vv1.length = 64) (hxs1 : xs1.length = 32) (hidx1 : indices1.length = 16)
    (hrul1 : rulesArr1.length = 64)
    (hnIdxEq : nIdxInit1 = nindices)
    (hng1Bud : ng1.toNat + ctorList.length * 20000 ≤ ngIdx0.toNat + 2600000)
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
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (indices1[k]'hkl))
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
    (hrt1Ok : rt1 ≠ 0#64 → ∃ e1, LiveExprIn H1 rt1 e1)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr rt1)
        (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m1)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5cPiChainExpr st rt rt1) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  conv => arg 4; whnf
  -- Step 1: `rt2 = (rt1 != 0) ? mk_pi(indices, rt1) : 0; if (rt1 != 0) dec(rt1);`
  refine wp_join_group (ts := [i64])
    (fun (rt2, ()) m2 => ∃ H2, LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr rt1)
      Rbase1))) H1 H2 ∧
      (rt2 ≠ 0#64 → ∃ e, LiveExprIn H2 rt2 e) ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H2 ext1 ed0 td1 lctxN1
        (bagAdd (v2BagOfOptPtr rt2) (bagAdd (v2BagOfOptPtr rt1) Rbase1))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArr1 F))) m2)
    (fun _J1 ⟨rt2, ()⟩ m2 ⟨H2, hle12, hrt2Ok, hTc2⟩ => by
      refine v2_dr_5c_opt_dec_join hle12 hrt2Ok hTc2
        (fun JD hJD => v2_dr_5c_do_opt_dec hDec hle12 hrt2Ok hTc2 JD hJD)
        fun _JD H3 m3 hle13 hrt2_3 hTc3 => ?_
      -- Step 2: `rt3 = (rt2 != 0) ? mk_pi(minors, rt2) : 0; if (rt2 != 0) dec(rt2);`
      refine wp_join_group (ts := [i64])
        (fun (rt3, ()) m4 => ∃ H4, LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd (v2BagOfOptPtr rt2)
          Rbase1))) H3 H4 ∧
          (rt3 ≠ 0#64 → ∃ e, LiveExprIn H4 rt3 e) ∧
          v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H4 ext1 ed0 td1 lctxN1
            (bagAdd (v2BagOfOptPtr rt3) (bagAdd (v2BagOfOptPtr rt2) Rbase1))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
              (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
                  indices1 added0 rulesArr1 F))) m4)
        (fun _J2 ⟨rt3, ()⟩ m4 ⟨H4, hle34, hrt3Ok, hTc4⟩ => by
          refine v2_dr_5c_opt_dec_join hle34 hrt3Ok hTc4
            (fun JD hJD => v2_dr_5c_do_opt_dec hDec hle34 hrt3Ok hTc4 JD hJD)
            fun _JD2 H5 m5 hle35 hrt3_5 hTc5 => ?_
          have hle15 := lkHeapLeOn_reach_trans hle13 hle35
          have hm5_tf := v2_dr_5c_peel_mC_tf hTc5
          sym => fsteps_nogrp; ftactic =>
            rename_i m5s hm5s
            clear hm5_tf
            have hTc5s := v2_dr_5c_upd_mC_tf hTc5 (by fperm hm5s)
            -- Step 3: `rt4 = (rt3 != 0) ? mk_pi([m_C], rt3) : 0; if (rt3 != 0) dec(rt3);`
            refine wp_join_group (ts := [i64])
              (fun (rt4, ()) m6 => ∃ H6, LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr
                rt3) Rbase1))) H5 H6 ∧
                (rt4 ≠ 0#64 → ∃ e, LiveExprIn H6 rt4 e) ∧
                v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H6 ext1 ed0 td1 lctxN1
                  (bagAdd (v2BagOfOptPtr rt4) (bagAdd (v2BagOfOptPtr rt3) Rbase1))
                  (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
                    (v2RecBuildExtraMem st levels recNm mC1 nMin1 mC1 minors1 ti1 ui1 bu1 uv1 vv1
                      xs1
                      (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1
                        nAdd0 indices1 added0 rulesArr1 F))) m6)
              (fun _J3 ⟨rt4, ()⟩ m6 ⟨H6, hle56, hrt4Ok, hTc6⟩ => by
                refine v2_dr_5c_opt_dec_join hle56 hrt4Ok hTc6
                  (fun JD hJD => v2_dr_5c_do_opt_dec hDec hle56 hrt4Ok hTc6 JD hJD)
                  fun _JD3 H7 m7 hle57 hrt4_7 hTc7 => ?_
                have hle17 := lkHeapLeOn_reach_trans hle15 hle57
                have hle07 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H7 :=
                  lkHeapLeOn_reach_trans hle01
                    (hle17.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by
                        simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
                -- Step 4: `rt5 = (rt4 != 0) ? mk_pi(params, rt4) : 0; if (rt4 != 0) dec(rt4);`
                refine wp_join_group (ts := [i64])
                  (fun (rt5, ()) m8 => ∃ H8, LkHeapLeOn (HeapReach H7 (rcSupp (bagAdd (v2BagOfOptPtr
                    rt4) Rbase1))) H7 H8 ∧
                    (rt5 ≠ 0#64 → ∃ e, LiveExprIn H8 rt5 e) ∧
                    v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H8 ext1 ed0 td1 lctxN1
                      (bagAdd (v2BagOfOptPtr rt5) (bagAdd (v2BagOfOptPtr rt4) Rbase1))
                      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params
                        ta1
                        (v2RecBuildExtraMem st levels recNm mC1 nMin1 mC1 minors1 ti1 ui1 bu1 uv1
                          vv1 xs1
                          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1
                            mMaj1 nAdd0 indices1 added0 rulesArr1 F))) m8)
                  (fun _J4 ⟨rt5, ()⟩ m8 ⟨H8, hle78, hrt5Ok, hTc8⟩ => by
                    refine v2_dr_5c_opt_dec_join hle78 hrt5Ok hTc8
                      (fun JD hJD => v2_dr_5c_do_opt_dec hDec hle78 hrt5Ok hTc8 JD hJD)
                      fun _JD4 H9 m9 hle79 hrt5_9 hTc9 => ?_
                    have hle19 := lkHeapLeOn_reach_trans hle17 hle79
                    -- Step 5: `rec_ty = (rt5 != 0) ? infer_implicit(rt5, 1u) : 0; ...`
                    refine wp_join_group (ts := [i64])
                      (fun (recTy, ()) m10 => ∃ H10, LkHeapLeOn (HeapReach H9 (rcSupp (bagAdd
                        (v2BagOfOptPtr rt5) Rbase1))) H9 H10 ∧
                        (recTy ≠ 0#64 → ∃ e, LiveExprIn H10 recTy e) ∧
                        v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H10 ext1 ed0 td1 lctxN1
                          (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr rt5) Rbase1))
                          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices
                            params ta1
                            (v2RecBuildExtraMem st levels recNm mC1 nMin1 mC1 minors1 ti1 ui1 bu1
                              uv1 vv1 xs1
                              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1
                                mMaj1 nAdd0 indices1 added0 rulesArr1 F))) m10)
                      (fun _J5 ⟨recTy, ()⟩ m10 ⟨H10, hle910, hrecTyOk, hTc10⟩ => by
                        refine v2_dr_5c_opt_dec_join hle910 hrecTyOk hTc10
                          (fun JD hJD => v2_dr_5c_do_opt_dec hDec hle910 hrecTyOk hTc10 JD hJD)
                          fun _JD5 H11 m11 hle911 hrecTy11 hTc11 => ?_
                        have hle111 := lkHeapLeOn_reach_trans hle19 hle911
                        have hle011 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H11 :=
                          lkHeapLeOn_reach_trans hle01
                            (hle111.anti fun p hp => heapReach_mono_roots
                              (fun q hq => by
                                simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                              hp)
                        by_cases hrt0 : recTy = 0#64
                        · subst hrt0
                          have hTc11' := v2_pos_tcPre_rebag (R2 := Rbase1)
                            (fun q => by
                              simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc11
                          sym => fsteps; ftactic =>
                            exact hQ 15#32 te1 lh1 ln1 ng1 mC1 nMin1 mC1 nIdxInit1 mMaj1 nAdd0
                              ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 lctxN1
                              H11 ext1 ed0 td1 m11 hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1
                              hadd0 hrul1 (by rw [hnIdxEq]; omega) (by omega) (by omega) (by omega)
                              hle011 hKeep1 (v2_dr_add_live_mono hAddLive0 hle011)
                              (fun h => absurd h (by decide)) hTc11'
                        · obtain ⟨recTyE, hRecTyL⟩ := hrecTy11 hrt0
                          have hmC11 : ∃ mCFid, LiveExprIn H11 mC1 (.fvar mCFid) ∧
                            HeapReach H11 (rcSupp Rbase1) mC1 := by
                            obtain ⟨fid, hL, hR⟩ := hmC1Ok
                            exact ⟨fid, liveExprIn_mono_on hle111 v2Step hR hL,
                              v2RMono hle111 hR⟩
                          have hMin11 : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
                              ∃ fid, LiveExprIn H11 (minors1[k]'hkl) (.fvar fid) ∧
                                HeapReach H11 (rcSupp Rbase1) (minors1[k]'hkl) := by
                            intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hMin1Ok k hk hkl
                            exact ⟨fid, liveExprIn_mono_on hle111 v2Step hR hL,
                              v2RMono hle111 hR⟩
                          sym => fsteps_nogrp; ftactic =>
                            have hLps := v2_dr_pass5c_lps_wp hIsSc hTag hGet hInc hDec hDecArr hNil
                              hConsNm hConsLvl hConsRule hBuildRule hCval hBox hRvMk hRvFin hCiRec
                              hAddC hNgNe hUiNe hnpLe hniLe hctLen hnMinEq hpL
                              hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
                              hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1 hrul1
                              (by rw [hnIdxEq]; omega) hng1Bud hngMax hArAll hLps0 hLpsR0 hCtors0
                              hCtorsR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hLvls0
                              hLvlDb hLvlsR0 hElim0 hElimDb hElimR0 hPfx0 hPar0 hAddLive0 hmC11
                              hMin11 hrt0 hRecTyL hle011 hKeep1 hTc11 hQ
                            dsimp only [v2DrPass5cLpsExpr, v2DrPass5cHeadExpr, v2DrPass5bExpr,
                              v2DrPass5aTailExpr] at hLps
                            exact hLps)
                      (fun J5 hJ5 => by
                        by_cases h50 : rt5 = 0#64
                        · subst h50; sym => fsteps; ftactic =>
                            exact ⟨H9, LkHeapLeOn.refl _ H9, fun h => absurd rfl h,
                              v2_pos_tcPre_rebag (fun q => by
                                simp [Rbase1, Radded, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc9⟩
                        · obtain ⟨rt5E, hrt5E⟩ := hrt5_9 h50
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_rec_expr_infer_implicit_step hInfImp hTc9 hrt5E
                              (TwoZoneReach.root (by
                                simp only [rcSupp, bagAdd, v2BagOfOptPtr, h50,
                                  ↓reduceIte, bagSingle]; omega))
                              fun recTy H10 m10 hle910 hrecTyOk hTc10 => ?_
                            dsimp only [wp]; exact hJ5 (recTy, ()) m10
                              ⟨H10, hle910.anti fun p hp => heapReach_mono_roots
                                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp,
                               hrecTyOk, hTc10⟩))
                  (fun J4 hJ4 => by
                    by_cases h40 : rt4 = 0#64
                    · subst h40; sym => fsteps; ftactic =>
                        exact ⟨H7, LkHeapLeOn.refl _ H7, fun h => absurd rfl h,
                          v2_pos_tcPre_rebag (fun q => by
                            simp [Rbase1, Radded, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc7⟩
                    · obtain ⟨rt4E, hrt4E⟩ := hrt4_7 h40
                      obtain ⟨_, hm7_np⟩ : ∃ R, (cell64 (st + 48#64) nparams ⋆ R) m7 := by
                        have hm := hTc7.2.2.2.2.2.2.2.2.2.2.2
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                        exact ⟨_, by fperm hm⟩
                      sym => fsteps; ftactic =>
                        clear hm7_np
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_rec_lctx_mk_bind_step (fvPtrs := params) hMkPi (by omega) (by
                          rw [hpL]; decide) hTc7 hrt4E
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr, h40,
                              ↓reduceIte, bagSingle]; omega))
                          (fun k hk hkl => by
                            obtain ⟨fid, hL0, hR0⟩ := hPar0 k hk hkl
                            exact ⟨fid, liveExprIn_mono_on hle07 v2Step hR0 hL0,
                              heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
                                (v2RMono hle07 hR0)⟩)
                          (fun mx => by
                            unfold v2IndTcSliceMem v2IndTcOuterMem
                              v2IndPosExtraMem; constructor <;> (intro h; fperm h))
                          fun rt5 H8 m8 hle78 hrt5Ok hTc8 => ?_
                        dsimp only [wp]; exact hJ4 (rt5, ()) m8
                          ⟨H8, hle78.anti fun p hp => heapReach_mono_roots
                            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp,
                           hrt5Ok, hTc8⟩))
              (fun J3 hJ3 => by
                by_cases h30 : rt3 = 0#64
                · subst h30; sym => fsteps; ftactic =>
                    exact ⟨H5, LkHeapLeOn.refl _ H5, fun h => absurd rfl h,
                      v2_pos_tcPre_rebag (fun q => by
                        simp [Rbase1, Radded, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc5s⟩
                · obtain ⟨rt3E, hrt3E⟩ := hrt3_5 h30
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_rec_lctx_mk_bind_step (fvPtrs := [mC1]) hMkPi (by simp) (by simp)
                      hTc5s hrt3E
                      (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr, h30,
                          ↓reduceIte, bagSingle]; omega))
                      (fun k hk hkl => by
                        have hk0 : k = 0 := by simp at hk; omega
                        subst hk0; simp only [List.getElem_cons_zero]
                        obtain ⟨fid, hL1, hR1⟩ := hmC1Ok
                        exact ⟨fid, liveExprIn_mono_on hle15 v2Step hR1 hL1,
                          heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega)
                            (v2RMono hle15 hR1)⟩)
                      (fun mx => by
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                        rw [v2_cell64_as_array64_singleton]; constructor <;> (intro h; fperm h))
                      fun rt4 H6 m6 hle56 hrt4Ok hTc6 => ?_
                    dsimp only [wp]; exact hJ3 (rt4, ()) m6
                      ⟨H6, hle56.anti fun p hp => heapReach_mono_roots
                        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp,
                       hrt4Ok, hTc6⟩))
        (fun J2 hJ2 => by
          by_cases h20 : rt2 = 0#64
          · subst h20; sym => fsteps; ftactic =>
              exact ⟨H3, LkHeapLeOn.refl _ H3, fun h => absurd rfl h,
                v2_pos_tcPre_rebag (fun q => by
                  simp [Rbase1, Radded, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc3⟩
          · obtain ⟨rt2E, hrt2E⟩ := hrt2_3 h20
            obtain ⟨_, hm3_nm⟩ : ∃ R, (cell64 (st + 248#64) nMin1 ⋆ R) m3 := by
              have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
              exact ⟨_, by fperm hm⟩
            sym => fsteps; ftactic =>
              clear hm3_nm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_rec_lctx_mk_bind_step (fvPtrs := minors1) hMkPi (by omega) (by
                rw [hmin1]; decide) hTc3 hrt2E
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, h20, ↓reduceIte, bagSingle]; omega))
                (fun k hk hkl => by
                  obtain ⟨fid, hL1, hR1⟩ := hMin1Ok k hk hkl
                  exact ⟨fid, liveExprIn_mono_on hle13 v2Step hR1 hL1,
                    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      (v2RMono hle13 hR1)⟩)
                (fun mx => by
                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                    v2RecBuildExtraMem; constructor <;> (intro h; fperm h))
                fun rt3 H4 m4 hle34 hrt3Ok hTc4 => ?_
              dsimp only [wp]; exact hJ2 (rt3, ()) m4
                ⟨H4, hle34.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp,
                 hrt3Ok, hTc4⟩))
    (fun J1 hJ1 => by
      by_cases h10 : rt1 = 0#64
      · subst h10; sym => fsteps; ftactic =>
          exact ⟨H1, LkHeapLeOn.refl _ H1, fun h => absurd rfl h,
            v2_pos_tcPre_rebag (fun q => by
              simp [Rbase1, Radded, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc1⟩
      · obtain ⟨rt1E, hrt1E⟩ := hrt1Ok h10
        obtain ⟨_, hm1_ni⟩ : ∃ R, (cell64 (st + 216#64) nindices ⋆ R) m1 := by
          have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
        sym => fsteps; ftactic =>
          clear hm1_ni
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_rec_lctx_mk_bind_step (fvPtrs := indices1) hMkPi (by omega) (by
            rw [hidx1]; decide) hTc1 hrt1E
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, h10, ↓reduceIte, bagSingle]; omega))
            (fun k hk hkl => by
              obtain ⟨fid, hL1, hR1⟩ := hIdx1Ok k hk hkl
              exact ⟨fid, hL1, heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hR1⟩)
            (fun mx => by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                v2RecFullExtraMem; constructor <;> (intro h; fperm h))
            fun rt2 H2 m2 hle12 hrt2Ok hTc2 => ?_
          dsimp only [wp]; exact hJ1 (rt2, ()) m2
            ⟨H2, hle12.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp,
             hrt2Ok, hTc2⟩)

theorem v2_dr_pass5c_head_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 : BitVec 64} {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 rulesArr1 lctxN1 : List (BitVec 64)}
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
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hConsLvl : Γ.Has "lk_list_cons" (v2ListConsSpec LiveLevelIn))
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γ.Has "lk_lctx_mk_pi" v2LctxMkBindSpec)
    (hInfImp : Γ.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64) (hnMinEq : nMin1.toNat = ctorList.length)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hta1 : ta1.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (hui1 : ui1.length = 16) (hbu1 : bu1.length = 64) (huv1 : uv1.length = 64)
    (hvv1 : vv1.length = 64) (hxs1 : xs1.length = 32) (hidx1 : indices1.length = 16)
    (hrul1 : rulesArr1.length = 64)
    (hnIdxEq : nIdxInit1 = nindices)
    (hng1Bud : ng1.toNat + ctorList.length * 20000 ≤ ngIdx0.toNat + 2600000)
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
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (indices1[k]'hkl))
    (hmMaj1Ok : ∃ majFid, LiveExprIn H1 mMaj1 (.fvar majFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) mMaj1)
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
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m1)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5cHeadExpr st rt) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  obtain ⟨mCFid, hmCL1, hmCR1⟩ := hmC1Ok
  obtain ⟨majFid, hmMajL1, hmMajR1⟩ := hmMaj1Ok
  have hmCNe : mC1 ≠ 0#64 := by rcases hmCL1 with ⟨_, hc, _⟩; exact hc.1
  have hmMajNe : mMaj1 ≠ 0#64 := by rcases hmMajL1 with ⟨_, hc, _⟩; exact hc.1
  conv => arg 4; whnf
  obtain ⟨_, hm1_mc⟩ : ∃ R, (cell64 (st + 240#64) mC1 ⋆ R) m1 := by
    have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm; exact ⟨_, by
      fperm hm⟩
  sym => fsteps; ftactic =>
    clear hm1_mc
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_inc_step hInc hmCNe hTc1 (v2_pos_liveExpr_liveObj hmCL1)
      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hmCR1)))
      fun m2 hle12 hTc2 => ?_
    let H2 := LkHeapMap.incAtN H1 mC1 1
    have hle12_r : LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 H2 :=
      hle12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp
    have hmCL2 := liveExprIn_mono_on hle12_r v2Step hmCR1 hmCL1
    obtain ⟨_, hm2_ld⟩ : ∃ R, (cell64 (st + 240#64) mC1 ⋆ cell64 (st + 216#64) nindices ⋆
      R) m2 := by
      have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm; exact ⟨_, by
        fperm hm⟩
    sym => fsteps; ftactic =>
      clear hm2_ld
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_rec_mk_app_n_step (argPtrs := indices1) hMkAppN hmCNe (by omega) (by
        rw [hidx1]; decide)
        hTc2 hmCL2
        (fun k hk hkl => by
          obtain ⟨fid, hL, hR⟩ := hIdx1Ok k hk hkl
          exact ⟨.fvar fid, liveExprIn_mono_on hle12_r v2Step hR hL,
            heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
              (v2RMono hle12_r hR)⟩)
        (fun mx => by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem; constructor <;> (intro h; fperm h))
        fun ca0 H3 m3 hle23 hca0Ok hTc3 => ?_
      have hle23_r : LkHeapLeOn (HeapReach H2 (rcSupp Rbase1)) H2 H3 :=
        hle23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp
      have hle13 := lkHeapLeOn_reach_trans hle12_r hle23_r
      have hmMajL3 := liveExprIn_mono_on hle13 v2Step hmMajR1 hmMajL1
      have hmMajR3 : HeapReach H3 (rcSupp (bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr
        lh1)
          (bagAdd (v2BagOfOptPtr ca0) Rbase1))))) mMaj1 :=
        heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
          (v2RMono hle13 hmMajR1)
      obtain ⟨_, hm3_mj⟩ : ∃ R, (cell64 (st + 232#64) mMaj1 ⋆ R) m3 := by
        have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm
        exact ⟨_, by fperm hm⟩
      sym => fsteps; ftactic =>
        clear hm3_mj
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_inc_step hInc hmMajNe hTc3 (v2_pos_liveExpr_liveObj hmMajL3) (Or.inr (Or.inr
          hmMajR3))
          fun m4 hle34 hTc4 => ?_
        let H4 := LkHeapMap.incAtN H3 mMaj1 1
        have hle34_r : LkHeapLeOn (HeapReach H3 (rcSupp Rbase1)) H3 H4 :=
          hle34.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp
        have hle14 := lkHeapLeOn_reach_trans hle13 hle34_r
        -- `capp = (ca0 != 0) ? mk_app(ca0, m_major) : 0`
        refine wp_join_group (ts := [i64])
          (fun (capp, ()) m5 => ∃ H5, LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 H5 ∧
            (ca0 = 0#64 → capp = 0#64) ∧
            (capp ≠ 0#64 → ca0 ≠ 0#64 ∧ ∃ e, LiveExprIn H5 capp e) ∧
            v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H5 ext1 ed0 td1 lctxN1
              (if ca0 = 0#64 then bagAdd (v2BagOfOptPtr mMaj1) Rbase1
               else bagAdd (v2BagOfOptPtr capp) Rbase1)
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
                (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
                  (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
                    indices1 added0 rulesArr1 F))) m5)
          (fun _Jc ⟨capp, ()⟩ m5 ⟨H5, hle15, hca0Z, hcappOk, hTc5⟩ => by
            by_cases hcapp0 : capp = 0#64
            · subst hcapp0
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (ts := [])
                  (fun () m6 => ∃ H6, LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 H6 ∧
                    v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H6 ext1 ed0 td1 lctxN1 Rbase1
                      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params
                        ta1
                        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1
                          vv1 xs1
                          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1
                            mMaj1 nAdd0
                            indices1 added0 rulesArr1 F))) m6)
                  (fun _Jd () m6 ⟨H6, hle16, hTc6⟩ => by
                    have hle06 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H6 :=
                      lkHeapLeOn_reach_trans hle01
                        (hle16.anti fun p hp => heapReach_mono_roots
                          (fun q hq => by
                            simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
                    sym => fsteps; ftactic =>
                      exact hQ 15#32 te1 lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 nAdd0
                        ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 added0 rulesArr1 lctxN1
                        H6 ext1 ed0 td1 m6 hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1 hadd0
                          hrul1
                        (by rw [hnIdxEq]; omega) (by omega) (by omega) (by omega) hle06 hKeep1
                        (v2_dr_add_live_mono hAddLive0 hle06)
                        (fun h => absurd h (by decide)) hTc6)
                  (fun Jd hJd => by
                    by_cases hca : ca0 = 0#64
                    · subst hca; rw [ite_eq_left rfl] at hTc5
                      obtain ⟨_, hm5_mj⟩ : ∃ R, (cell64 (st + 232#64) mMaj1 ⋆ R) m5 := by
                        have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                          v2RecFullExtraMem at hm
                        exact ⟨_, by fperm hm⟩
                      sym => fsteps; ftactic =>
                        clear hm5_mj
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec hmMajNe hTc5 fun _ H6 m6 hle56 hTc6 => ?_
                        have hle16 := lkHeapLeOn_reach_trans hle15
                          (hle56.anti fun p hp => heapReach_mono_roots
                            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                        dsimp only [wp]; exact hJd () m6 ⟨H6, hle16, hTc6⟩
                    · rw [ite_eq_right hca] at hTc5
                      sym => fsteps; ftactic =>
                        exact ⟨H5, hle15, v2_pos_tcPre_rebag
                          (fun q => by
                            simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc5⟩)
            · obtain ⟨hca0Ne, cappE, hcappE⟩ := hcappOk hcapp0
              rw [ite_eq_right hca0Ne] at hTc5
              -- `st->tmp_fvar = st->m_major; rt1 = mk_pi([m_major], capp); dec(capp);`
              have hm5_tf : (cell64 (st + 232#64) mMaj1 ⋆ cell64 (st + 264#64) tmpFv1 ⋆
                  (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext1 ⋆
                   td1.mem (H5, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H5, ext1) envRaw ⋆
                   v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te1
                     (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params
                       ta1
                       (cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
                        cell64 (st + 240#64) mC1 ⋆ cell64 (st + 248#64) nMin1 ⋆
                        array64 (st + 528#64) minors1 ⋆ array64 (st + 2352#64) ti1 ⋆
                        array64 (st + 2480#64) ui1 ⋆ array64 (st + 2608#64) bu1 ⋆
                        array64 (st + 3120#64) uv1 ⋆ array64 (st + 3632#64) vv1 ⋆
                        array64 (st + 4144#64) xs1 ⋆
                        cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                        cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
                        cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
                        cell64 (st + 224#64) nIdxInit1 ⋆ cell64 (st + 256#64) nAdd0 ⋆
                        array64 (st + 400#64) indices1 ⋆ array64 (st + 1040#64) added0 ⋆
                        array64 (st + 4400#64) rulesArr1 ⋆ F)))) m5 := by
                have hm := hTc5.2.2.2.2.2.2.2.2.2.2.2
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2RecFullExtraMem at hm
                unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm
              sym => fsteps; ftactic =>
                rename_i m5s hm5s
                clear hm5_tf
                have hTc5s : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H5 ext1 ed0 td1 lctxN1
                    (bagAdd (v2BagOfOptPtr capp) Rbase1)
                    (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
                      (v2RecBuildExtraMem st levels recNm mC1 nMin1 mMaj1 minors1 ti1 ui1 bu1 uv1
                        vv1 xs1
                        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1
                          nAdd0
                          indices1 added0 rulesArr1 F))) m5s :=
                  v2_rec_full_tcPre_upd (lh2 := lh1) (ln2 := ln1) (ng2 := ng1) (mC2 := mC1)
                    (nMin2 := nMin1) (tf2 := mMaj1) (nIdx2 := nIdxInit1) (mMaj2 := mMaj1)
                    (nAdd2 := nAdd0) (e2 := te1) (ta2 := ta1) (min2 := minors1) (ti2 := ti1)
                    (ui2 := ui1) (bu2 := bu1) (uv2 := uv1) (vv2 := vv1) (xs2 := xs1)
                    (idx2 := indices1) (add2 := added0) (rul2 := rulesArr1)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    hTc5 hTc5.2.2.2.2.2.2.2.1 hTc5.2.2.2.2.2.2.2.2.1
                    (by
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                        v2RecFullExtraMem
                      unfold v2IndTcOuterMem v2IndPosExtraMem at hm5s; fperm hm5s)
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_lctx_mk_bind_step (fvPtrs := [mMaj1]) hMkPi (by simp) (by simp)
                  hTc5s hcappE
                  (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr, hcapp0,
                      ↓reduceIte, bagSingle]; omega))
                  (fun k hk hkl => by
                    have hk0 : k = 0 := by simp at hk; omega
                    subst hk0; simp only [List.getElem_cons_zero]
                    exact ⟨majFid, liveExprIn_mono_on hle15 v2Step hmMajR1 hmMajL1,
                      heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega)
                        (v2RMono hle15 hmMajR1)⟩)
                  (fun mx => by
                    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    rw [v2_cell64_as_array64_singleton]; constructor <;> (intro h; fperm h))
                  fun rt1 H6 m6 hle56 hrt1Ok hTc6 => ?_
                have hTc6_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr capp)
                  (bagAdd (v2BagOfOptPtr rt1) Rbase1))
                  (fun q => by simp only [bagAdd]; omega) hTc6
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec hcapp0 hTc6_d fun _ H7 m7 hle67 hTc7 => ?_
                have hle57 : LkHeapLeOn (HeapReach H5 (rcSupp Rbase1)) H5 H7 :=
                  lkHeapLeOn_reach_trans
                    (hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    (hle67.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                have hle17 := lkHeapLeOn_reach_trans hle15 hle57
                have hle07 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H7 :=
                  lkHeapLeOn_reach_trans hle01
                    (hle17.anti fun p hp => heapReach_mono_roots
                      (fun q hq => by
                        simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
                have hrt1_7 : rt1 ≠ 0#64 → ∃ e, LiveExprIn H7 rt1 e := fun hne => by
                  obtain ⟨e, he⟩ := hrt1Ok hne
                  exact ⟨e, liveExprIn_mono_on hle67 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne,
                        ↓reduceIte, bagSingle]; omega)) he⟩
                have hIdx7 : ∀ k (_hk : k < nindices.toNat) (hkl : k < indices1.length),
                    ∃ fid, LiveExprIn H7 (indices1[k]'hkl) (.fvar fid) ∧
                      HeapReach H7 (rcSupp Rbase1) (indices1[k]'hkl) := by
                  intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hIdx1Ok k hk hkl
                  exact ⟨fid, liveExprIn_mono_on hle17 v2Step hR hL,
                    v2RMono hle17 hR⟩
                have hmC7 : ∃ mCFid, LiveExprIn H7 mC1 (.fvar mCFid) ∧
                  HeapReach H7 (rcSupp Rbase1) mC1 :=
                  ⟨mCFid, liveExprIn_mono_on hle17 v2Step hmCR1 hmCL1,
                    v2RMono hle17 hmCR1⟩
                have hMin7 : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
                    ∃ fid, LiveExprIn H7 (minors1[k]'hkl) (.fvar fid) ∧
                      HeapReach H7 (rcSupp Rbase1) (minors1[k]'hkl) := by
                  intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hMin1Ok k hk hkl
                  exact ⟨fid, liveExprIn_mono_on hle17 v2Step hR hL,
                    v2RMono hle17 hR⟩
                have hPi := v2_dr_pass5c_pi_chain_wp hIsSc hTag hGet hInc hDec hDecArr hNil
                  hConsNm hConsLvl hConsRule hMkPi hInfImp hBuildRule hCval hBox hRvMk hRvFin
                  hCiRec hAddC hNgNe hUiNe hnpLe hniLe hctLen hnMinEq hpL
                  hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
                  hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1 hrul1 hnIdxEq hng1Bud hngMax hArAll
                  hLps0 hLpsR0 hCtors0 hCtorsR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0
                  hLvls0 hLvlDb hLvlsR0 hElim0 hElimDb hElimR0 hPfx0 hPar0 hAddLive0
                  hIdx7 hmC7 hMin7 hrt1_7 hle07 hKeep1 hTc7 hQ
                dsimp only [v2DrPass5cPiChainExpr, v2DrPass5cHeadExpr, v2DrPass5bExpr,
                  v2DrPass5aTailExpr] at hPi
                exact hPi)
          (fun Jc hJc => by
            by_cases hca0 : ca0 = 0#64
            · subst hca0
              sym => fsteps; ftactic =>
                exact ⟨H4, hle14, fun _ => rfl, fun h => absurd rfl h, by
                  rw [ite_eq_left rfl]
                  exact v2_pos_tcPre_rebag (fun q => by
                    simp [Rbase1, Radded, Rbase, bagAdd, v2BagOfOptPtr, bagEmpty]) hTc4⟩
            · obtain ⟨ca0E, hca0E3⟩ := hca0Ok hca0
              have hca0E4 := liveExprIn_mono_on hle34 v2Step
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hca0, ↓reduceIte,
                    bagSingle]; omega)) hca0E3
              have hmMajL4 := liveExprIn_mono_on hle14 v2Step hmMajR1 hmMajL1
              obtain ⟨_, hm4_mj⟩ : ∃ R, (cell64 (st + 232#64) mMaj1 ⋆ R) m4 := by
                have hm := hTc4.2.2.2.2.2.2.2.2.2.2.2
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2RecFullExtraMem at hm
                exact ⟨_, by fperm hm⟩
              sym => fsteps; ftactic =>
                clear hm4_mj
                have hTc4_a := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ca0)
                  (bagAdd (v2BagOfOptPtr mMaj1) Rbase1))
                  (fun q => by simp only [Rbase1, Radded, Rbase, bagAdd]; omega) hTc4
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_rec_expr_mk_app_step hMkApp hca0 hmMajNe hTc4_a hca0E4 hmMajL4
                  fun capp H5 m5 hle45 hcappL hTc5 => ?_
                have hle15 := lkHeapLeOn_reach_trans hle14
                  (hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                dsimp only [wp]; exact hJc (capp, ()) m5
                  ⟨H5, hle15, fun h => absurd h hca0, fun hne => ⟨hca0, _, hcappL hne⟩, by
                    rw [ite_eq_right hca0]; exact hTc5⟩)

#assert_std3 v2DrPass5cLpsExpr
#assert_std3 v2DrPass5cPiChainExpr
#assert_std3 v2_dr_pass5c_lps_wp
#assert_std3 v2_dr_pass5c_pi_chain_wp
#assert_std3 v2_dr_pass5c_head_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5cHead
