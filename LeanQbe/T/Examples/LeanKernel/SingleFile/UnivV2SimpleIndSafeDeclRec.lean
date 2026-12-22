/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5aTail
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

/-!
# Option-B `SimpleInductV2` Pass 5a Loop & `lk_v2_ind_declare_rec_wp` (`31/32`)
(`SingleFile/UnivV2SimpleIndSafeDeclRec`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp`**) total memory-safety verification of
`lk_v2_ind_declare_rec` (`31/32`), closing Pass 5a unconditionally via the `MR 146`
`if (idx_k != st->nindices) { return LK_V2_AD_OTHER; }` guard and handing off to
`v2_dr_pass5a_tail_wp`! -/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.ProofsCoreAlgName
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
open UnivV2SimpleIndSafeDeclRec5b UnivV2SimpleIndSafeDeclRec5aMC UnivV2SimpleIndSafeDeclRec5aTail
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
    throwError "SingleFile.UnivV2SimpleIndSafeDeclRec leaked arch imports: {arch.toList}"

/-! ## 1. Private Helpers for Pass 5a Index Loop -/

private theorem v2_dr_idx_mono {H H' : LkHeapMap} {Rbase : Bag} {n : Nat}
    {indices : List (BitVec 64)}
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix n indices) Rbase))) H H')
    (hIdx : ∀ k (_hk : k < n) (hkl : k < indices.length),
      ∃ fid, LiveExprIn H (indices[k]'hkl) (.fvar fid) ∧
        HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix n indices) Rbase)) (indices[k]'hkl)) :
    ∀ k (_hk : k < n) (hkl : k < indices.length),
      ∃ fid, LiveExprIn H' (indices[k]'hkl) (.fvar fid) ∧
        HeapReach H' (rcSupp (bagAdd (v2BagOfArrPrefix n indices) Rbase)) (indices[k]'hkl) := by
  intro k hk hkl
  obtain ⟨fid, hL, hR⟩ := hIdx k hk hkl
  exact ⟨fid, liveExprIn_mono_on hle v2Step hR hL,
    v2RMono hle hR⟩

private theorem v2_dr_ret_err_post {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE rc te1 : BitVec 32}
    {lh1 ln1 ng1 nIdxInit1 : BitVec 64}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      indices1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {ctorList : List LkConstructor} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hrcNe : rc ≠ 0#32)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx1 : indices1.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat) (hng1Le : ng1.toNat ≤ ngIdx0.toNat + 2600000)
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2DrExtra st pool nparams indName indConst ngPfx ng1 nindices levels recNm 0#64 0#64
        tmpFv0 lparams origTy ctors elimLvl nIdxInit1 0#64 nAdd0 isK hasLE
        params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 F) m1)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    Q (rc, ()) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat minors0)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr 0#64) (v2BagOfOptPtr 0#64)))
  have hTc' := v2_pos_tcPre_rebag (R2 := bagAdd Radded Rbase)
    (fun q => by
      have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
      simp only [Radded, Rbase, h0n, v2BagOfArrPrefix, v2BagOfOptPtr, ↓reduceIte,
        bagAdd, bagEmpty]; omega) hTc1
  exact hQ rc te1 lh1 ln1 ng1 0#64 0#64 tmpFv0 nIdxInit1 0#64 nAdd0
    ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices1 added0 rulesArr0 lctxN1
    H1 ext1 ed0 td1 m1
    hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx1 hadd0 hrul0
    hnIdxLe (Nat.zero_le _) (Nat.le_succ _) hng1Le hle01 hKeep1
    (fun k hk hkl => by
      obtain ⟨nm, hL, hR⟩ := hAddLive0 k hk hkl
      exact ⟨nm, liveNameIn_mono_on hle01 v2Step hR hL,
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (v2RMono hle01 hR)⟩)
    (fun h => absurd h hrcNe) hTc'


private theorem v2_dr_peel_outer_to_full
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices levels recNm
      mC nMin tmpFv : BitVec 64}
    {tmpErr : BitVec 32}
    {params ta minors ti ui bu uv vv xs : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} :
    ∃ R, ∀ (P : Mem 64 → Prop) (m : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H ext ed td
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs P))) m ↔
      (cell64 st rt ⋆ (P ⋆ R)) m := by
  let R1 : Mem 64 → Prop :=
    LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  let R2 : Mem 64 → Prop :=
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
    cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    sfNameGenMem (st + 192#64) ngPfx ng ⋆ cell64 (st + 216#64) nindices ⋆
    array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta
  let R3 : Mem 64 → Prop :=
    cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
    cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
    array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆
    array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
    array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆
    array64 (st + 4144#64) xs
  have h1 : ∀ (Q1 : Mem 64 → Prop) (m : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln tmpErr H ext ed td Q1) m ↔
      (cell64 st rt ⋆ (Q1 ⋆ R1)) m := fun Q1 m => by
    dsimp only [R1]; unfold v2IndTcSliceMem v2IndTcOuterMem
    constructor <;> (intro h; fperm h)
  have h2 : ∀ (Q2 : Mem 64 → Prop) (m : Mem 64),
      v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta Q2 m ↔
      (Q2 ⋆ R2) m := fun Q2 m => by
    dsimp only [R2]; unfold v2IndPosExtraMem
    constructor <;> (intro h; fperm h)
  have h3 : ∀ (P : Mem 64 → Prop) (m : Mem 64),
      v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs P m ↔
      (P ⋆ R3) m := fun P m => by
    dsimp only [R3]; unfold v2RecBuildExtraMem
    constructor <;> (intro h; fperm h)
  refine ⟨R3 ⋆ (R2 ⋆ R1), fun P m => ?_⟩
  rw [h1]
  have h23 : ∀ mx, v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta
      (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs P) mx ↔
      (P ⋆ (R3 ⋆ R2)) mx := fun mx => by
    rw [h2]; constructor
    · intro h; obtain ⟨a, b, hab, hd, ha, hb⟩ := sep_iff.mp h
      rw [h3] at ha; exact (by fperm (sep_iff.mpr ⟨a, b, hab, hd, ha, hb⟩) : (P ⋆ (R3 ⋆ R2)) mx)
    · intro h; have h' : ((P ⋆ R3) ⋆ R2) mx := by fperm h
      obtain ⟨a, b, hab, hd, ha, hb⟩ := sep_iff.mp h'
      exact sep_iff.mpr ⟨a, b, hab, hd, (h3 P a).mpr ha, hb⟩
  constructor
  · intro h; obtain ⟨a, b, hab, hd, ha, hb⟩ := sep_iff.mp h
    obtain ⟨c, d, hcd, hd2, hc, hdR⟩ := sep_iff.mp hb
    rw [h23] at hc
    exact (by fperm (sep_iff.mpr ⟨a, b, hab, hd, ha, sep_iff.mpr ⟨c, d, hcd, hd2, hc, hdR⟩⟩) :
      (cell64 st rt ⋆ (P ⋆ (R3 ⋆ (R2 ⋆ R1)))) m)
  · intro h; have h' : (cell64 st rt ⋆ ((P ⋆ (R3 ⋆ R2)) ⋆ R1)) m := by fperm h
    obtain ⟨a, b, hab, hd, ha, hb⟩ := sep_iff.mp h'
    obtain ⟨c, d, hcd, hd2, hc, hdR⟩ := sep_iff.mp hb
    exact sep_iff.mpr ⟨a, b, hab, hd, ha, sep_iff.mpr ⟨c, d, hcd, hd2, (h23 c).mpr hc, hdR⟩⟩

private theorem v2_dr_recFull_idx_equiv
    {st lparams origTy ctors elimLvl mMaj nAdd : BitVec 64} {isK hasLE : BitVec 32}
    {added rulesArr : List (BitVec 64)} {F : Mem 64 → Prop} :
    ∃ R, ∀ (nIdx' : BitVec 64) (idx' : List (BitVec 64)) (m : Mem 64),
      v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx' mMaj nAdd
        idx' added rulesArr F m ↔
      (array64 (st + 400#64) idx' ⋆ (cell64 (st + 224#64) nIdx' ⋆ R)) m := by
  let R : Mem 64 → Prop :=
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
    cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
    cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
    cell64 (st + 232#64) mMaj ⋆ cell64 (st + 256#64) nAdd ⋆
    array64 (st + 1040#64) added ⋆ array64 (st + 4400#64) rulesArr ⋆ F
  refine ⟨R, fun nIdx' idx' m => ?_⟩
  dsimp only [R]; unfold v2RecFullExtraMem
  constructor <;> (intro h; fperm h)

private def v2DrKLoad64 (v : BitVec 64) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .load (t := Ty.bits 64) _ k => k v
  | e => e

private theorem v2_dr_liveName_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | num _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

private def v2DrPass5aExitExpr (st rt curF iF idxKF : BitVec 64) (rcF : BitVec 32) :
    Expr Val Cont [i32] :=
  match v2DrSkip 5 (v2DrKLoad64 rt (lk_v2_ind_declare_rec_body Val Cont (st, ()))) with
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 32]]) bs _ =>
    (bs (fun _ _ => True, ())).get .here (curF, iF, idxKF, rcF, ())
  | e => e

private theorem v2_dr_pass5a_exit_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE rcF teF : BitVec 32}
    {curF iF idxKF lhF lnF ngF : BitVec 64}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      indicesF lctxNF : List (BitVec 64)}
    {H0 HF : LkHeapMap} {ext0 extF : AllocMap} {ed0 : LkDecodeEnvData} {tdF : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm : LkName} {indConstE : LkExpr}
    {elimLvlV : LkLevel} {lps : List LkName} {lvlUs : List LkLevel}
    {ctorList : List LkConstructor} {F : Mem 64 → Prop} {mF : Mem 64}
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
    (hpL : params.length = 16) (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64)
    (hti0 : ti0.length = 16) (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64)
    (huv0 : uv0.length = 64) (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32)
    (hidx0 : indices0.length = 16) (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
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
    (hidxF : indicesF.length = 16) (hidxLeF : idxKF.toNat ≤ nindices.toNat)
    (hngLeF : ngF.toNat ≤ ngIdx0.toNat + 16)
    (hIdxOkF : ∀ k (_hk : k < idxKF.toNat) (hkl : k < indicesF.length),
      ∃ fid, LiveExprIn HF (indicesF[k]'hkl) (.fvar fid) ∧
        HeapReach HF (rcSupp (bagAdd (v2BagOfArrPrefix idxKF.toNat indicesF)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (indicesF[k]'hkl))
    (hle0F : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 HF)
    (hKeepF : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 extF)
    (hTcF : v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HF extF ed0 tdF lctxNF
      (bagAdd (v2BagOfOptPtr curF)
        (bagAdd (v2BagOfArrPrefix idxKF.toNat indicesF) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE idxKF 0#64 nAdd0
            indicesF added0 rulesArr0 F))) mF)
    (hQ : v2DrQ Q st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices
      levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
      params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 H0 ext0 rest
      ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5aExitExpr st rt curF iF idxKF rcF) mF := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  conv => arg 4; whnf
  -- Step 1: `if (curF != 0) lk_dec(rt, curF);`
  refine wp_join_group (ts := [])
    (fun () mD => ∃ HD,
      LkHeapLeOn (HeapReach HF (rcSupp (bagAdd (v2BagOfArrPrefix idxKF.toNat indicesF) Rbase)))
        HF HD ∧
      v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HD extF ed0 tdF lctxNF
        (bagAdd (v2BagOfArrPrefix idxKF.toNat indicesF) Rbase)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE idxKF 0#64 nAdd0
              indicesF added0 rulesArr0 F))) mD)
    (fun _Jd () mD ⟨HD, hleFD, hTcD⟩ => by
      have hle0D : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HD :=
        lkHeapLeOn_reach_trans hle0F
          (hleFD.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      by_cases hrcF : rcF = 0#32
      · subst hrcF
        sym => fsteps_nogrp; ftactic =>
          -- Step 3 (MR 146 guard!): `if (idx_k != st->nindices) return LK_V2_AD_OTHER;`
          obtain ⟨_, hmD_ni⟩ : ∃ R, (cell64 (st + 216#64) nindices ⋆ R) mD := by
            have hm := hTcD.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
            exact ⟨_, by fperm hm⟩
          rw [wp_load]
          refine load_cell64_step _ hmD_ni rfl ?_
          clear hmD_ni
          rw [wp_let]
          by_cases hIdxEq : idxKF = nindices
          · subst hIdxEq
            have hIdxOkD := v2_dr_idx_mono hleFD hIdxOkF
            have hngBudD : ngF.toNat + 2 + ctorList.length * 40000 ≤ ngIdx0.toNat + 2600000 := by
              omega
            have hTail := v2_dr_pass5a_tail_wp hIsSc hTag hGet hInc hDec hDecArr
              hMkStr hMkNm hNil hConsNm hConsLvl hConsRule hMkAppN hMkApp hMkSort
              hMkPi hMkCd hInfImp hBuildMinor hBuildRule hCval hBox hRvMk hRvFin
              hCiRec hAddC hNgNe hTiNe hUiNe hnpLe hniLe hctLen hpL
              hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
              hidxF rfl hngBudD hngMax hArAll hLps0 hLpsR0 hCtors0 hCtorsR0
              hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hLvls0 hLvlDb hLvlsR0
              hElim0 hElimDb hElimR0 hPfx0 hPar0 hAddLive0 hIdxOkD
              hle0D hKeepF hTcD hQ
            refine ⟨fun h => by simp [Arg.val, liftCmp, CmpOp.evalBits] at h, fun _ => ?_⟩
            dsimp only [v2DrPass5aTailExpr] at hTail
            exact hTail
          · refine ⟨fun _ => ?_, fun h => by
              simp [Arg.val, liftCmp, CmpOp.evalBits, hIdxEq] at h⟩
            exact v2_dr_ret_err_post (rc := 13#32) (by decide)
              hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidxF hadd0 hrul0
              hidxLeF (by omega) hAddLive0 hle0D hKeepF hTcD hQ
      · sym => fsteps_nogrp; ftactic =>
          exact v2_dr_ret_err_post hrcF
            hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidxF hadd0 hrul0
            hidxLeF (by omega) hAddLive0 hle0D hKeepF hTcD hQ)
    (fun Jd hJd => by
      by_cases hcf0 : curF = 0#64
      · subst hcf0
        sym => fsteps_nogrp; ftactic =>
          exact ⟨HF, LkHeapLeOn.refl _ HF,
            v2_pos_tcPre_rebag (fun q => by
              simp only [Rbase, v2BagOfOptPtr, ↓reduceIte, bagAdd, bagEmpty]; omega) hTcF⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hcf0 hTcF fun _ HD mD hleFD hTcD => ?_
          exact hJd () mD ⟨HD, hleFD.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp, hTcD⟩)

private theorem v2_dr_peel_rt_origTy
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 lctxN0 : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {Rbase : Bag} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hTc0 : v2IndTcPre st rt pool envRaw stRaw lh0 ln0 tmpErr0 H0 ext0 ed0 td0 lctxN0 Rbase
      (v2DrExtra st pool nparams indName indConst ngPfx ngIdx0 nindices levels recNm 0#64 0#64
        tmpFv0 lparams origTy ctors elimLvl 0#64 0#64 nAdd0 isK hasLE
        params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F) m0) :
    ∃ R, (cell64 st rt ⋆ cell64 (st + 72#64) origTy ⋆ R) m0 := by
  obtain ⟨R1, hPeel⟩ := v2_dr_peel_outer_to_full (st := st) (rt := rt) (pool := pool)
    (envRaw := envRaw) (stRaw := stRaw) (lh := lh0) (ln := ln0) (nparams := nparams)
    (indName := indName) (indConst := indConst) (ngPfx := ngPfx) (ng := ngIdx0)
    (nindices := nindices) (levels := levels) (recNm := recNm) (mC := 0#64) (nMin := 0#64)
    (tmpFv := tmpFv0) (tmpErr := tmpErr0) (params := params) (ta := ta0) (minors := minors0)
    (ti := ti0) (ui := ui0) (bu := bu0) (uv := uv0) (vv := vv0) (xs := xs0)
    (H := H0) (ext := ext0) (ed := ed0) (td := td0)
  have h1 := (hPeel _ m0).mp hTc0.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨m1, m2, h12, hd12, hrt, h2⟩ := sep_iff.mp h1
  obtain ⟨m3, m4, h34, hd34, hfull, hR1⟩ := sep_iff.mp h2
  unfold v2RecFullExtraMem at hfull
  obtain ⟨m5, m6, h56, hd56, hor, hm6⟩ := sep_iff.mp
    (by fperm hfull : (cell64 (st + 72#64) origTy ⋆ _) m3)
  have hA : (cell64 (st + 72#64) origTy ⋆ (Eq m6 ⋆ R1)) m2 := by
    have hx : ((cell64 (st + 72#64) origTy ⋆ Eq m6) ⋆ R1) m2 :=
      sep_iff.mpr ⟨m3, m4, h34, hd34, sep_iff.mpr ⟨m5, m6, h56, hd56, hor, rfl⟩, hR1⟩
    fperm hx
  have hFin : (cell64 st rt ⋆ cell64 (st + 72#64) origTy ⋆ (Eq m6 ⋆ R1)) m0 := by
    have hx := sep_iff.mpr ⟨m1, m2, h12, hd12, hrt, hA⟩
    fperm hx
  exact ⟨_, hFin⟩

private theorem v2_dr_peel_idx_cell_equiv
    {st rt pool envRaw stRaw lhM lnM nparams indName indConst ngPfx ngM nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl idxK nAdd0 : BitVec 64}
    {teI isK hasLE : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesI added0 rulesArr0 lctxNM : List (BitVec 64)}
    {HM : LkHeapMap} {extI : AllocMap} {ed0 : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {mM : Mem 64}
    (_hTcM : v2IndTcPre st rt pool envRaw stRaw lhM lnM teI HM extI ed0 tdI lctxNM R
      (v2DrExtra st pool nparams indName indConst ngPfx ngM nindices levels recNm 0#64 0#64
        tmpFv0 lparams origTy ctors elimLvl idxK 0#64 nAdd0 isK hasLE
        params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesI added0 rulesArr0 F) mM) :
    ∃ R, ∀ (nIdx' : BitVec 64) (idx' : List (BitVec 64)) (mx : Mem 64),
      (LkTwoZoneExtInv rt HM LkPersistMap.empty extI ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lhM lnM teI HM extI ed0 tdI
          (v2DrExtra st pool nparams indName indConst ngPfx ngM nindices levels recNm 0#64 0#64
            tmpFv0 lparams origTy ctors elimLvl nIdx' 0#64 nAdd0 isK hasLE
            params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 idx' added0 rulesArr0 F)) mx ↔
      (array64 (st + 400#64) idx' ⋆ cell64 (st + 224#64) nIdx' ⋆ R) mx := by
  obtain ⟨R1, hPeelM⟩ := v2_dr_peel_outer_to_full (st := st) (rt := rt) (pool := pool)
    (envRaw := envRaw) (stRaw := stRaw) (lh := lhM) (ln := lnM) (nparams := nparams)
    (indName := indName) (indConst := indConst) (ngPfx := ngPfx) (ng := ngM)
    (nindices := nindices) (levels := levels) (recNm := recNm) (mC := 0#64) (nMin := 0#64)
    (tmpFv := tmpFv0) (tmpErr := teI) (params := params) (ta := ta0) (minors := minors0)
    (ti := ti0) (ui := ui0) (bu := bu0) (uv := uv0) (vv := vv0) (xs := xs0)
    (H := HM) (ext := extI) (ed := ed0) (td := tdI)
  obtain ⟨R2, hFullM⟩ := v2_dr_recFull_idx_equiv (st := st) (lparams := lparams) (origTy := origTy)
    (ctors := ctors) (elimLvl := elimLvl) (mMaj := 0#64) (nAdd := nAdd0) (isK := isK)
    (hasLE := hasLE) (added := added0) (rulesArr := rulesArr0) (F := F)
  refine ⟨cell64 st rt ⋆ R2 ⋆ R1, fun nIdx' idx' mx => ?_⟩
  rw [hPeelM]
  constructor
  · intro h; obtain ⟨a, b, hab, hd, ha, hb⟩ := sep_iff.mp h
    obtain ⟨c, d, hcd, hd2, hc, hdR⟩ := sep_iff.mp hb
    rw [hFullM] at hc
    exact (by fperm (sep_iff.mpr ⟨a, b, hab, hd, ha, sep_iff.mpr ⟨c, d, hcd, hd2, hc, hdR⟩⟩) :
      (array64 (st + 400#64) idx' ⋆ cell64 (st + 224#64) nIdx' ⋆ (cell64 st rt ⋆ R2 ⋆ R1)) mx)
  · intro h
    have h' : (cell64 st rt ⋆ ((array64 (st + 400#64) idx' ⋆
        (cell64 (st + 224#64) nIdx' ⋆ R2)) ⋆ R1)) mx := by fperm h
    obtain ⟨a, b, hab, hd, ha, hb⟩ := sep_iff.mp h'
    obtain ⟨c, d, hcd, hd2, hc, hdR⟩ := sep_iff.mp hb
    exact sep_iff.mpr ⟨a, b, hab, hd, ha,
      sep_iff.mpr ⟨c, d, hcd, hd2, (hFullM nIdx' idx' c).mpr hc, hdR⟩⟩

private theorem v2_dr_update_indices_post
    {st rt pool envRaw stRaw lhM lnM nparams indName indConst ngPfx ngM nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 cur idxK ifv : BitVec 64}
    {teI isK hasLE : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesI added0 rulesArr0 lctxNM : List (BitVec 64)}
    {HM : LkHeapMap} {extI : AllocMap} {ed0 : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
    {rest : Bag} {fidM : LkName} {F Ridx : Mem 64 → Prop} {mM mM1 : Mem 64}
    (hidxL : indicesI.length = 16) (hidxKlt : idxK.toNat < nindices.toNat)
    (hniLe : nindices.toNat ≤ 16) (hIfv0 : ifv ≠ 0#64)
    (hifvE : LiveExprIn HM ifv (.fvar fidM))
    (hidx1Eq : (idxK + 1#64).toNat = idxK.toNat + 1)
    (hIdxOkM_old : ∀ k (_hk : k < idxK.toNat) (hkl : k < indicesI.length),
      ∃ fid, LiveExprIn HM (indicesI[k]'hkl) (.fvar fid) ∧
        HeapReach HM (rcSupp (bagAdd (v2BagOfArrPrefix idxK.toNat indicesI)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (indicesI[k]'hkl))
    (hTcM : v2IndTcPre st rt pool envRaw stRaw lhM lnM teI HM extI ed0 tdI lctxNM
      (bagAdd (v2BagOfOptPtr ifv) (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix idxK.toNat indicesI) rest))))
      (v2DrExtra st pool nparams indName indConst ngPfx ngM nindices levels recNm 0#64 0#64
        tmpFv0 lparams origTy ctors elimLvl idxK 0#64 nAdd0 isK hasLE
        params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesI added0 rulesArr0 F) mM)
    (hEqM : ∀ (nIdx' : BitVec 64) (idx' : List (BitVec 64)) (mx : Mem 64),
      (LkTwoZoneExtInv rt HM LkPersistMap.empty extI ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lhM lnM teI HM extI ed0 tdI
          (v2DrExtra st pool nparams indName indConst ngPfx ngM nindices levels recNm 0#64 0#64
            tmpFv0 lparams origTy ctors elimLvl nIdx' 0#64 nAdd0 isK hasLE
            params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 idx' added0 rulesArr0 F)) mx ↔
      (array64 (st + 400#64) idx' ⋆ cell64 (st + 224#64) nIdx' ⋆ Ridx) mx)
    (hmM1 : (array64 (st + 400#64) (indicesI.set idxK.toNat ifv) ⋆
      cell64 (st + 224#64) (idxK + 1#64) ⋆ Ridx) mM1) :
    let indicesM := indicesI.set idxK.toNat ifv
    let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
    v2IndTcPre st rt pool envRaw stRaw lhM lnM teI HM extI ed0 tdI lctxNM
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (idxK + 1#64).toNat indicesM) Rbase))
      (v2DrExtra st pool nparams indName indConst ngPfx ngM nindices levels recNm 0#64 0#64
        tmpFv0 lparams origTy ctors elimLvl (idxK + 1#64) 0#64 nAdd0 isK hasLE
        params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesM added0 rulesArr0 F) mM1 ∧
    HeapReach HM (rcSupp (bagAdd (v2BagOfArrPrefix (idxK + 1#64).toNat indicesM) Rbase)) ifv ∧
    (∀ k (_hk : k < (idxK + 1#64).toNat) (hkl : k < indicesM.length),
      ∃ fid, LiveExprIn HM (indicesM[k]'hkl) (.fvar fid) ∧
        HeapReach HM (rcSupp (bagAdd (v2BagOfArrPrefix (idxK + 1#64).toNat indicesM) Rbase))
          (indicesM[k]'hkl)) := by
  let indicesM := indicesI.set idxK.toNat ifv
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  have hidxML : indicesM.length = 16 := by simp [indicesM, hidxL]
  have hTcM1 := v2_pos_tcPre_rebag
    (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfArrPrefix (idxK + 1#64).toNat indicesM) Rbase))
    (fun q => by
      have hSet := v2_bagOfArrPrefix_set_append (n := idxK.toNat) (arr := indicesI) (x := ifv)
        (by omega) q
      simp only [indicesM, hidx1Eq, Rbase, bagAdd] at hSet ⊢; omega)
    (v2_rec_full_tcPre_upd (nIdx2 := idxK + 1#64) (idx2 := indicesM)
      rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl hTcM
      hTcM.2.2.2.2.2.2.2.1 hTcM.2.2.2.2.2.2.2.2.1
      ((hEqM (idxK + 1#64) indicesM mM1).mpr hmM1))
  have hIfvR : HeapReach HM
      (rcSupp (bagAdd (v2BagOfArrPrefix (idxK + 1#64).toNat indicesM) Rbase)) ifv :=
    TwoZoneReach.root (by
      have hSet := v2_bagOfArrPrefix_set_append (n := idxK.toNat) (arr := indicesI) (x := ifv)
        (by omega) ifv
      simp only [rcSupp, indicesM, hidx1Eq, bagAdd, v2BagOfOptPtr] at hSet ⊢
      rw [ite_eq_right hIfv0] at hSet
      simp only [bagSingle, ↓reduceIte] at hSet; omega)
  refine ⟨hTcM1, hIfvR, fun k hk hkl => ?_⟩
  by_cases hke : k = idxK.toNat
  · subst hke; simp only [List.getElem_set_self]; exact ⟨fidM, hifvE, hIfvR⟩
  · rw [List.getElem_set_ne (by omega)]
    obtain ⟨fid, hL, hR⟩ := hIdxOkM_old k (by omega) (by omega)
    exact ⟨fid, hL, heapReach_mono_roots (fun q hq => by
      have hSet := v2_bagOfArrPrefix_set_append (n := idxK.toNat) (arr := indicesI) (x := ifv)
        (by omega) q
      simp only [rcSupp, hidx1Eq, bagAdd] at hSet hq ⊢; omega) hR⟩

private theorem v2_dr_param_load_facts
    {st rt pool envRaw stRaw lhI lnI nparams indName indConst ngPfx ngI nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl idxK nAdd0 i : BitVec 64}
    {teI isK hasLE : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesI added0 rulesArr0 lctxNI : List (BitVec 64)}
    {H0 HI : LkHeapMap} {extI : AllocMap} {ed0 : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
    {Rbase R : Bag} {F : Mem 64 → Prop} {mI : Mem 64}
    (hpL : params.length = 16) (hnpLe : nparams.toNat ≤ 16) (hilt : i.toNat < nparams.toNat)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp Rbase) (params[k]'hkl))
    (hle0I : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HI)
    (hTcI : v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI R
      (v2DrExtra st pool nparams indName indConst ngPfx ngI nindices levels recNm 0#64 0#64
        tmpFv0 lparams origTy ctors elimLvl idxK 0#64 nAdd0 isK hasLE
        params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesI added0 rulesArr0 F) mI) :
    ∃ (fidP : LkName) (R1 : Mem 64 → Prop),
      (cell64 (st + 272#64 + BitVec.ofNat 64 i.toNat * 8#64) (params[i.toNat]'(by omega)) ⋆ R1) mI ∧
      LiveExprIn HI (params[i.toNat]'(by omega)) (.fvar fidP) ∧
      HeapReach HI (rcSupp (bagAdd (v2BagOfArrPrefix idxK.toNat indicesI) Rbase))
        (params[i.toNat]'(by omega)) := by
  obtain ⟨_, hParArr⟩ : ∃ R1, (array64 (st + 272#64) params ⋆ R1) mI := by
    have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2DrExtra v2IndPosExtraMem at hm; exact ⟨_, by fperm hm⟩
  have hspP := array64_split_idx (i := i.toNat) (by omega) (by rw [hpL]; decide) hParArr
  obtain ⟨fidP, hparP0, hparPR0⟩ := hPar0 i.toNat hilt (by omega)
  exact ⟨fidP, _, by fperm hspP, liveExprIn_mono_on hle0I v2Step hparPR0 hparP0,
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (v2RMono hle0I hparPR0)⟩

private theorem v2_dr_inst_dec_post {H0 HA HB HC : LkHeapMap} {Rbase RextB : Bag}
    {idxK' : BitVec 64} {indicesA : List (BitVec 64)}
    (hle0A : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HA)
    (h1 : LkHeapLeOn (HeapReach HA (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase)))
      HA HB)
    (hleBC : LkHeapLeOn (HeapReach HB (rcSupp RextB)) HB HC)
    (hSub : ∀ q, rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase) q → rcSupp RextB q)
    (hIdxOkA : ∀ k (_hk : k < idxK'.toNat) (hkl : k < indicesA.length),
      ∃ fid, LiveExprIn HA (indicesA[k]'hkl) (.fvar fid) ∧
        HeapReach HA (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase))
          (indicesA[k]'hkl)) :
    LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HC ∧
    (∀ k (_hk : k < idxK'.toNat) (hkl : k < indicesA.length),
      ∃ fid, LiveExprIn HC (indicesA[k]'hkl) (.fvar fid) ∧
        HeapReach HC (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase))
          (indicesA[k]'hkl)) := by
  have hleAC : LkHeapLeOn
      (HeapReach HA (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase))) HA HC :=
    lkHeapLeOn_reach_trans h1 (hleBC.anti fun _ hp => heapReach_mono_roots hSub hp)
  exact ⟨lkHeapLeOn_reach_trans hle0A
      (hleAC.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp),
    v2_dr_idx_mono hleAC hIdxOkA⟩

public section

/-! ## 2. Complete Total Memory Safety of `lk_v2_ind_declare_rec` (`31/32`) -/

/-- Complete total memory safety (`XPost := False`, `M = 0`, `fuel = 128`, `0` leaks) of
`lk_v2_ind_declare_rec` (`31/32`), closing Pass 5a unconditionally via `MR 146`'s
`if (idx_k != st->nindices) { return LK_V2_AD_OTHER; }` guard! -/
theorem lk_v2_ind_declare_rec_wp (Γ : Env) {rt pool : BitVec 64}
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
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec) :
    ∀ xs m Q, lkV2IndDeclareRecSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_declare_rec.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_declare_rec]
  rintro ⟨st, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lh0, ln0, nparams, indName, indConst, ngPfx, ngIdx0, nindices, levels, recNm,
     tmpFv0, lparams, origTy, ctors, elimLvl, nAdd0, tmpErr0, isK, hasLE,
     params, ta0, minors0, ti0, ui0, bu0, uv0, vv0, xs0, indices0, added0, rulesArr0, lctxN0,
     H0, ext0, ed0, td0, rest, indNm, recNmV, pfxNm, indConstE, origTyE, elimLvlV, lps, lvlUs,
     ctorList, F,
     hNgNe, hTiNe, hUiNe, hnpLe, hniLe, hctLen, _hnAddBud,
     hpL, hta0, hmin0, hti0, hui0, hbu0, huv0, hvv0, hxs0, hidx0, hadd0, hrul0,
     hngMax, hArAll, hLps0, hLpsR0, hOrig0, hOrigR0, hCtors0, hCtorsR0, hIndNm0, hIndNmR0,
     hIndC0, hIndCR0, hRecNm0, hRecNmR0, hLvls0, hLvlDb, hLvlsR0, hElim0, hElimDb, hElimR0,
     hPfx0, hPar0, hAddLive0, hTc0, hQ⟩
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  -- Load `rt = st->rt` and `st->orig_ty`, then `cur = lk_v2_ind_tc_whnf(st, st->orig_ty)`
  unfold Func.wp lk_v2_ind_declare_rec_body
  obtain ⟨_, hm0_ld⟩ := v2_dr_peel_rt_origTy hTc0
  sym => fsteps_nogrp; ftactic =>
    clear hm0_ld
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_pos_whnf_step hWhnf hTc0 hOrig0
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hOrigR0)
      fun cur0 te1 H1 ext1 td1 m1 hPres01 hcur0Err hcur0Ok hTc1 => ?_
    have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H1 :=
      hPres01.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp
    have hKeep01 : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
        nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
        params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 ext1 :=
      v2_rec_full_pres_extKeep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ _ _ _ h => h) hPres01
    by_cases hCur0 : cur0 = 0#64
    · subst hCur0
      have hte1Ne : te1 ≠ 0#32 := hcur0Err rfl
      obtain ⟨_, hm1_te⟩ : ∃ R, (cell (t := i32) (st + 164#64) te1 ⋆ R) m1 := by
        have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; exact ⟨_, by fperm hm⟩
      sym => fsteps_nogrp; ftactic =>
        clear hm1_te
        have hTc1' := v2_pos_tcPre_rebag
          (R2 := bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat indices0) Rbase)
          (fun q => by
            have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
            simp only [Rbase, h0n, v2BagOfArrPrefix, v2BagOfOptPtr, ↓reduceIte,
              bagAdd, bagEmpty]) hTc1
        exact v2_dr_ret_err_post hte1Ne hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
          (by simp) (by omega) hAddLive0 hle01 hKeep01 hTc1' hQ
    · obtain ⟨_, cur0E, hcur0E⟩ := hcur0Ok hCur0
      sym => fsteps_nogrp; ftactic =>
        -- Pass 5a `while` loop exit join (`[i64, i64, i64, i32]` = `(curF, iF, idxKF, rcF)`)
        let exitInv : Tup Val [i64, i64, i64, i32] → Mem 64 → Prop :=
          fun (curF, _iF, idxKF, rcF, _) mF =>
            ∃ (lhF lnF ngF : BitVec 64) (teF : BitVec 32)
              (indicesF lctxNF : List (BitVec 64))
              (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData),
              indicesF.length = 16 ∧ idxKF.toNat ≤ nindices.toNat ∧
              ngF.toNat ≤ ngIdx0.toNat + 16 ∧
              (∀ k (_hk : k < idxKF.toNat) (hkl : k < indicesF.length),
                ∃ fid, LiveExprIn HF (indicesF[k]'hkl) (.fvar fid) ∧
                  HeapReach HF (rcSupp (bagAdd (v2BagOfArrPrefix idxKF.toNat indicesF) Rbase))
                    (indicesF[k]'hkl)) ∧
              LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HF ∧
              v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
                nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
                params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 extF ∧
              v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HF extF ed0 tdF lctxNF
                (bagAdd (v2BagOfOptPtr curF)
                  (bagAdd (v2BagOfArrPrefix idxKF.toNat indicesF) Rbase))
                (v2DrExtra st pool nparams indName indConst ngPfx ngF nindices levels recNm 0#64
                  0#64 tmpFv0 lparams origTy ctors elimLvl idxKF 0#64 nAdd0 isK hasLE
                  params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesF added0 rulesArr0 F) mF
        refine wp_join_group (ts := [i64, i64, i64, i32]) exitInv
          (fun _Je (curF, iF, idxKF, rcF, ()) mF
            ⟨lhF, lnF, ngF, teF, indicesF, lctxNF, HF, extF, tdF,
              hidxF, hidxLeF, hngLeF, hIdxOkF, hle0F, hKeepF, hTcF⟩ => by
              have hEx := v2_dr_pass5a_exit_wp (iF := iF) (rcF := rcF) hIsSc hTag hGet hInc hDec
                hDecArr hMkStr hMkNm hNil hConsNm hConsLvl hConsRule hMkAppN hMkApp hMkSort
                hMkPi hMkCd hInfImp hBuildMinor hBuildRule hCval hBox hRvMk hRvFin hCiRec hAddC
                hNgNe hTiNe hUiNe hnpLe hniLe hctLen hpL hta0 hmin0 hti0 hui0 hbu0
                huv0 hvv0 hxs0 hidx0 hadd0 hrul0 hngMax hArAll hLps0 hLpsR0 hCtors0 hCtorsR0
                hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hLvls0 hLvlDb hLvlsR0
                hElim0 hElimDb hElimR0 hPfx0 hPar0 hAddLive0
                hidxF hidxLeF hngLeF hIdxOkF hle0F hKeepF hTcF hQ
              dsimp only [v2DrPass5aExitExpr, v2DrSkip, v2DrKLoad64, v2CcDefaultTup] at hEx
              exact hEx)
          (fun Je hJe => by
            -- Pass 5a `while (lk_obj_tag(cur) == 7)` loop via `wp_while_record`
            let loopInv : (BitVec 64 × BitVec 64 × BitVec 64 × LkExpr ×
                BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
                List (BitVec 64) × List (BitVec 64) ×
                LkHeapMap × AllocMap × LkDecodeTcStateData) → Mem 64 → Prop :=
              fun ⟨cur, i, idxK, curE, lhI, lnI, ngI, teI, indicesI, lctxNI, HI, extI, tdI⟩ mI =>
                cur ≠ 0#64 ∧ LiveExprIn HI cur curE ∧
                i.toNat ≤ nparams.toNat + nindices.toNat ∧
                idxK.toNat ≤ nindices.toNat ∧
                (i.toNat < nparams.toNat → idxK = 0#64) ∧
                (nparams.toNat ≤ i.toNat → idxK.toNat = i.toNat - nparams.toNat) ∧
                ngI.toNat ≤ ngIdx0.toNat + idxK.toNat ∧
                indicesI.length = 16 ∧
                (∀ k (_hk : k < idxK.toNat) (hkl : k < indicesI.length),
                  ∃ fid, LiveExprIn HI (indicesI[k]'hkl) (.fvar fid) ∧
                    HeapReach HI (rcSupp (bagAdd (v2BagOfArrPrefix idxK.toNat indicesI) Rbase))
                      (indicesI[k]'hkl)) ∧
                LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HI ∧
                v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
                  nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE
                  params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F ext0 extI ∧
                v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed0 tdI lctxNI
                  (bagAdd (v2BagOfOptPtr cur)
                    (bagAdd (v2BagOfArrPrefix idxK.toNat indicesI) Rbase))
                  (v2DrExtra st pool nparams indName indConst ngPfx ngI nindices levels recNm 0#64
                    0#64 tmpFv0 lparams origTy ctors elimLvl idxK 0#64 nAdd0 isK hasLE
                    params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesI added0 rulesArr0 F) mI
            refine wp_while_record (ts := [i64, i64, i64])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × LkExpr ×
                BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
                List (BitVec 64) × List (BitVec 64) ×
                LkHeapMap × AllocMap × LkDecodeTcStateData)
              (fun s => (s.1, s.2.1, s.2.2.1, ()))
              (fun s => nparams.toNat + nindices.toNat - s.2.1.toNat) (fun _ => True) loopInv emp
              (fun _L hL => hL (cur0, 0#64, 0#64, cur0E, lh0, ln0, ngIdx0, te1,
                indices0, lctxN0, H1, ext1, td1) m1 trivial (by
                  rw [sep_emp]
                  have hTc1' := v2_pos_tcPre_rebag
                    (R2 := bagAdd (v2BagOfOptPtr cur0)
                      (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat indices0) Rbase))
                    (fun q => by
                      have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
                      simp only [Rbase, h0n, v2BagOfArrPrefix, bagAdd, bagEmpty]; omega) hTc1
                  exact ⟨hCur0, hcur0E, by simp, by simp, fun _ => rfl, fun h => by simp at h ⊢,
                    by simp, hidx0, fun _ hk => by simp at hk, hle01, hKeep01, hTc1'⟩))
              fun L ⟨cur, i, idxK, curE, lhI, lnI, ngI, teI, indicesI, lctxNI, HI, extI, tdI⟩
                mI _ hmI ihL => ?_
            rw [sep_emp] at hmI
            rcases hmI with ⟨hcurNe, hcurE, hiLe, hidxLe, hiLt0, hiGeEq, hngLe, hidxL,
              hIdxOkI, hle0I, hKeepI, hTcI⟩
            dsimp only [Blocks.get]
            have hLhI : LkLiveHeapInv rt HI mI :=
              lkTwoZoneExt_to_liveHeapInv
                (by have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                  (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI)
                hTcI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            obtain ⟨_, _, tagI, _, hTagI, _, hFor7I⟩ := v2_pos_expr_info (rt := rt) hcurE
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine hTagI mI hLhI _ _ ?_
            by_cases h7 : tagI = 7
            · subst h7
              obtain ⟨unI, domI, bodyI, biI, _, _, _, rfl, _, _, _, _, _, _, _, _⟩ := hFor7I rfl
              sym => fsteps_nogrp; ftactic =>
                -- Join after `if (i < st->nparams)` selecting `(idxK', _rc, arg_fv)`
                refine wp_join_group (ts := [i64, i32, i64])
                  (fun (idxK', _, argFv, _) mA =>
                    ∃ (fidA : LkName) (lhA lnA ngA : BitVec 64)
                      (indicesA lctxNA : List (BitVec 64)) (HA : LkHeapMap),
                      indicesA.length = 16 ∧ idxK'.toNat ≤ nindices.toNat ∧
                      i.toNat + 1 ≤ nparams.toNat + nindices.toNat ∧
                      (i.toNat + 1 < nparams.toNat → idxK' = 0#64) ∧
                      (nparams.toNat ≤ i.toNat + 1 → idxK'.toNat = i.toNat + 1 - nparams.toNat) ∧
                      ngA.toNat ≤ ngIdx0.toNat + idxK'.toNat ∧
                      LiveExprIn HA cur (.forallE unI domI bodyI biI) ∧
                      LiveExprIn HA argFv (.fvar fidA) ∧
                      HeapReach HA (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase))
                        argFv ∧
                      (∀ k (_hk : k < idxK'.toNat) (hkl : k < indicesA.length),
                        ∃ fid, LiveExprIn HA (indicesA[k]'hkl) (.fvar fid) ∧
                          HeapReach HA (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA)
                            Rbase)) (indicesA[k]'hkl)) ∧
                      LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HA ∧
                      v2IndTcPre st rt pool envRaw stRaw lhA lnA teI HA extI ed0 tdI lctxNA
                        (bagAdd (v2BagOfOptPtr cur)
                          (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase))
                        (v2DrExtra st pool nparams indName indConst ngPfx ngA nindices levels
                          recNm 0#64 0#64 tmpFv0 lparams origTy ctors elimLvl idxK' 0#64 nAdd0
                          isK hasLE params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indicesA added0
                          rulesArr0 F) mA)
                  (fun _Ja (idxK', _, argFv, ()) mA
                    ⟨fidA, lhA, lnA, ngA, indicesA, lctxNA, HA, hidxAL, hidxALe, hi1Le,
                     hi1Lt0, hi1GeEq, hngALe, hcurEA, hargE, hargR, hIdxOkA, hle0A, hTcA⟩ => by
                    -- `inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), arg_fv)`
                    have hLhA : LkLiveHeapInv rt HA mA :=
                      lkTwoZoneExt_to_liveHeapInv
                        (by have hm := hTcA.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                          (LkTwoZoneExtInv rt HA LkPersistMap.empty extI ⋆ _) mA)
                        hTcA.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                    obtain ⟨bPA, hbLA, hedBA, hGetBA⟩ := v2_pos_forall_body_get (rt := rt) hcurEA
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                    refine hGetBA mA hLhA _ _ ?_
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_pos_inst1_step hInst hbLA
                        (TwoZoneReach.step (TwoZoneReach.root (by
                          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
                          simp only [bagSingle, ↓reduceIte]; omega)) hedBA)
                        hargE
                        (heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hargR)
                        hTcA fun inst HB mB hleAB hinstE hTcB => ?_
                      have hTcB_s := v2_pos_tcPre_rebag
                        (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst)
                          (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase)))
                        (fun q => by simp only [bagAdd]; omega) hTcB
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_dec_extra_step hDec hcurNe hTcB_s fun _ HC mC hleBC hTcC => ?_
                        obtain ⟨hle0C, hIdxOkC⟩ := v2_dr_inst_dec_post hle0A
                          (hleAB.anti fun _ _ => trivial) hleBC
                          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIdxOkA
                        by_cases hInst0 : inst = 0#64
                        · subst hInst0
                          sym => fsteps_nogrp; ftactic =>
                            exact ⟨lhA, lnA, ngA, teI, indicesA, lctxNA, HC, extI, tdI,
                              hidxAL, hidxALe, by omega, hIdxOkC, hle0C, hKeepI, hTcC⟩
                        · have hinstEC : LiveExprIn HC inst (bodyI.instantiatePure 0 [.fvar fidA]
                              false) :=
                            liveExprIn_mono_on hleBC v2Step
                              (TwoZoneReach.root (by
                                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hInst0]
                                simp only [bagSingle, ↓reduceIte]; omega)) (hinstE hInst0)
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_pos_whnf_step hWhnf hTcC hinstEC
                              (TwoZoneReach.root (by
                                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hInst0]
                                simp only [bagSingle, ↓reduceIte]; omega))
                              fun curN teW HW extW tdW mW hPresCW hcurNErr hcurNOk hTcW => ?_
                            have hTcW_s := v2_pos_tcPre_rebag
                              (R2 := bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr curN)
                                (bagAdd (v2BagOfArrPrefix idxK'.toNat indicesA) Rbase)))
                              (fun q => by simp only [bagAdd]; omega) hTcW
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]
                              refine v2_pos_dec_extra_step hDec hInst0 hTcW_s fun _ HD mD hleWD
                                hTcD => ?_
                              obtain ⟨hle0D, hIdxOkD⟩ := v2_dr_inst_dec_post hle0C
                                (hPresCW.2.anti fun _ hp => heapReach_mono_roots
                                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                                hleWD (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                                hIdxOkC
                              have hKeepD : v2DrKeep st rt pool envRaw stRaw lh0 ln0 nparams
                                  indName indConst ngPfx ngIdx0 nindices levels recNm tmpFv0
                                  lparams origTy ctors elimLvl nAdd0 tmpErr0 isK hasLE params ta0
                                  minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0 F
                                  ext0 extW :=
                                v2_rec_full_pres_extKeep rfl rfl rfl rfl rfl rfl rfl rfl (by omega)
                                  rfl rfl hKeepI hPresCW
                              by_cases hCN0 : curN = 0#64
                              · subst hCN0
                                obtain ⟨_, hmD_te⟩ : ∃ R, (cell (t := i32) (st + 164#64) teW ⋆
                                    R) mD := by
                                  have hm := hTcD.2.2.2.2.2.2.2.2.2.2.2
                                  unfold v2IndTcSliceMem v2IndTcOuterMem at hm
                                  exact ⟨_, by fperm hm⟩
                                sym => fsteps_nogrp; ftactic =>
                                  clear hmD_te
                                  exact ⟨lhA, lnA, ngA, teW, indicesA, lctxNA, HD, extW, tdW,
                                    hidxAL, hidxALe, by omega, hIdxOkD, hle0D, hKeepD, hTcD⟩
                              · obtain ⟨_, curNE, hcurNEW⟩ := hcurNOk hCN0
                                have hcurNED : LiveExprIn HD curN curNE :=
                                  liveExprIn_mono_on hleWD v2Step
                                    (TwoZoneReach.root (by
                                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]
                                      rw [ite_eq_right hCN0]
                                      simp only [bagSingle, ↓reduceIte]; omega)) hcurNEW
                                have hi1Eq : (i + 1#64).toNat = i.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                sym => fsteps_nogrp; ftactic =>
                                  exact ihL (curN, i + 1#64, idxK', curNE, lhA, lnA, ngA, teW,
                                    indicesA, lctxNA, HD, extW, tdW) mD
                                    (by dsimp only; omega) trivial
                                    (by rw [sep_emp]
                                        exact ⟨hCN0, hcurNED, by omega, hidxALe,
                                          fun h => hi1Lt0 (by omega), fun h => by
                                            rw [hi1Eq]; exact hi1GeEq (by omega),
                                          hngALe, hidxAL, hIdxOkD, hle0D, hKeepD, hTcD⟩))
                  (fun Ja hJa => by
                    -- Branch: `if (i < st->nparams)` vs `else`
                    obtain ⟨_, hmI_np⟩ : ∃ R, (cell64 (st + 48#64) nparams ⋆ R) mI := by
                      have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2
                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                      exact ⟨_, by fperm hm⟩
                    by_cases hilt : i.toNat < nparams.toNat
                    · have hult : i.ult nparams = true := by simpa [BitVec.ult] using hilt
                      obtain ⟨fidP, _, hspP, hparPI, hparPRI⟩ :=
                        v2_dr_param_load_facts hpL hnpLe hilt hPar0 hle0I hTcI
                      have hOffP : st + 272#64 + i * 8#64 =
                          st + 272#64 + BitVec.ofNat 64 i.toNat * 8#64 := by
                        simp [BitVec.ofNat_toNat]
                      sym => fsteps_nogrp; ftactic =>
                        have hidx0I : idxK = 0#64 := hiLt0 hilt
                        exact ⟨fidP, lhI, lnI, ngI, indicesI, lctxNI, HI, hidxL, hidxLe, by omega,
                         fun _ => hidx0I, fun h => by rw [hidx0I]; simp; omega,
                         hngLe, hcurE, hparPI, hparPRI, hIdxOkI, hle0I, hTcI⟩
                    · have hultF : i.ult nparams = false := by simp [BitVec.ult]; omega
                      have hidxEqI : idxK.toNat = i.toNat - nparams.toNat := hiGeEq (by omega)
                      obtain ⟨_, hmI_ni⟩ : ∃ R, (cell64 (st + 216#64) nindices ⋆ R) mI := by
                        have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2
                        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm
                        exact ⟨_, by fperm hm⟩
                      by_cases hIdxGe : nindices.toNat ≤ idxK.toNat
                      · have hultK : idxK.ult nindices = false := by simp [BitVec.ult]; omega
                        have huleK : nindices.ule idxK = true := by simp [BitVec.ule]; omega
                        sym => fsteps_nogrp; ftactic =>
                          clear hmI_np hmI_ni
                          exact ⟨lhI, lnI, ngI, teI, indicesI, lctxNI, HI, extI, tdI,
                            hidxL, hidxLe, by omega, hIdxOkI, hle0I, hKeepI, hTcI⟩
                      · have hultK : idxK.ult nindices = true := by simp [BitVec.ult]; omega
                        have huleK : nindices.ule idxK = false := by simp [BitVec.ule]; omega
                        sym => fsteps_nogrp; ftactic =>
                          clear hmI_np hmI_ni
                          have hpfxNe : ngPfx ≠ 0#64 := v2_dr_liveName_ne_zero hPfx0
                          have hpfxI : LiveNameIn HI ngPfx pfxNm :=
                            liveNameIn_mono_on hle0I v2Step
                              (TwoZoneReach.root (by
                                simp only [rcSupp, Rbase, bagAdd, v2BagOfOptPtr]
                                rw [ite_eq_right hpfxNe]
                                simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
                          have hTcI_mk := v2_pos_tcPre_rebag
                            (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                              (bagAdd (v2BagOfArrPrefix idxK.toNat indicesI) rest)))
                            (fun q => by simp only [Rbase, bagAdd]; omega) hTcI
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_dr_mk_local_for_step hMkLoc hNgNe (by omega) hpfxI hcurE
                            (TwoZoneReach.root (by
                              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe]
                              simp only [bagSingle, ↓reduceIte]; omega))
                            hTcI_mk fun ifv lhM lnM ngM lctxNM HM mM hleIM hngM hifv0 hifvOk hTcM =>
                              ?_
                          have hleIM_all : LkHeapLeOn
                              (HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr cur)
                                (bagAdd (v2BagOfArrPrefix idxK.toNat indicesI) Rbase)))) HI HM :=
                            hleIM.anti fun p hp => heapReach_mono_roots
                              (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp
                          obtain ⟨hle0M, hIdxOkM_old⟩ := v2_dr_inst_dec_post hle0I
                            (LkHeapLeOn.refl _ HI) hleIM_all
                            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIdxOkI
                          by_cases hIfv0 : ifv = 0#64
                          · subst hIfv0
                            have hngM0 : ngM.toNat ≤ ngIdx0.toNat + 16 := by
                              rcases hngM with rfl | rfl
                              · omega
                              · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]; omega
                            sym => fsteps_nogrp; ftactic =>
                              exact ⟨lhM, lnM, ngM, teI, indicesI, lctxNM, HM, extI, tdI,
                                hidxL, hidxLe, hngM0, hIdxOkM_old, hle0M, hKeepI,
                                v2_pos_tcPre_rebag (fun q => by
                                  simp only [Rbase, v2BagOfOptPtr, ↓reduceIte, bagAdd,
                                    bagEmpty]; omega) hTcM⟩
                          · obtain ⟨fidM, hifvE, _⟩ := hifvOk hIfv0
                            have hcurEM : LiveExprIn HM cur (.forallE unI domI bodyI biI) :=
                              liveExprIn_mono_on hleIM_all v2Step
                                (TwoZoneReach.root (by
                                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]
                                  rw [ite_eq_right hcurNe]
                                  simp only [bagSingle, ↓reduceIte]; omega)) hcurE
                            have hidx1Eq : (idxK + 1#64).toNat = idxK.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hngMLe : ngM.toNat ≤ ngIdx0.toNat + (idxK + 1#64).toNat := by
                              rcases hngM with rfl | rfl
                              · omega
                              · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega), hidx1Eq]; omega
                            obtain ⟨Ridx, hEqM⟩ := v2_dr_peel_idx_cell_equiv hTcM
                            have hmM_st := (hEqM idxK indicesI mM).mp hTcM.2.2.2.2.2.2.2.2.2.2.2
                            have hIdxDiv : (idxK * 8#64).toNat / 8 = idxK.toNat := by
                              rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                                Nat.mod_eq_of_lt (by omega)]; omega
                            sym => fsteps_nogrp; ftactic =>
                              rename_i _ pk hpk _ _ mM1 hmM1
                              rw [hIdxDiv] at hpk; subst hpk
                              obtain ⟨hTcM1, hIfvR, hIdxOkM⟩ := v2_dr_update_indices_post hidxL
                                (by omega) hniLe hIfv0 hifvE hidx1Eq hIdxOkM_old hTcM hEqM
                                (by fperm hmM1)
                              have hidx1' : (idxK + 1).toNat = idxK.toNat + 1 := hidx1Eq
                              exact ⟨fidM, lhM, lnM, ngM, indicesI.set idxK.toNat ifv, lctxNM, HM,
                                by simp [hidxL], by rw [hidx1']; omega, by omega,
                                fun h => absurd h (by omega), fun _ => by rw [hidx1']; omega,
                                hngMLe, hcurEM, hifvE, hIfvR, hIdxOkM, hle0M, hTcM1⟩)
            · have hne7 : BitVec.ofNat 32 tagI ≠ 7#32 := fun h => h7 (by
                have := congrArg BitVec.toNat h; simp at this; omega)
              sym => fsteps_nogrp; ftactic =>
                exact ⟨lhI, lnI, ngI, teI, indicesI, lctxNI, HI, extI, tdI,
                  hidxL, hidxLe, by omega, hIdxOkI, hle0I, hKeepI, hTcI⟩)

#assert_std3 lk_v2_ind_declare_rec_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec
