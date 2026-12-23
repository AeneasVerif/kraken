/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecks1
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckType

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict arch-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeCheckType leaked arch imports: {arch.toList}"

public section

private theorem v2_ct2_err_post {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
    ngIdx0 lh ln ic ng ni lv rl rn np : BitVec 64} {te nz rc : BitVec 32}
    {par ta : List (BitVec 64)} {H0 H : LkHeapMap} {ext0 ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {lps : List LkName} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hrc : rc ≠ 0#32) (hpL : par.length = 16) (hnp : np.toNat ≤ nparams.toNat) (hni : ni.toNat ≤ 16)
    (hng : ng.toNat ≤ ngIdx0.toNat + 32)
    (hPres : LkDecodePreservesReach (H0, ext0) (H, ext)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng ni par ta
            (v2CtExtraMem st lparams origTy lv rl rn nz np F)) mF → q ∈ mF))
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2CtOwnedBag par np rn rl ic lv ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng ni par ta
        (v2CtExtraMem st lparams origTy lv rl rn nz np F)) m) :
    v2CheckTypePost st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0
      ta H0 ext0 envData lps rest F rc m :=
  ⟨lh, ln, ic, ng, ni, lv, rl, rn, np, te, nz, par, H, ext, td, lctxN,
    hpL, hnp, hni, hng, hPres, fun h => absurd h hrc, hTc⟩

private theorem v2_ct2_mk_rec_name_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm : BitVec 64}
    {te : BitVec 32} {nmV : LkName} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkRec : Γ.Has "lk_mk_rec_name" v2MkRecNameSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hNm : LiveNameIn H nm nmV)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) nm)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        rest))))) H H' →
      (r ≠ 0#64 → ∃ rN, LiveNameIn H' r rN) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData td lctxN (bagAdd (v2BagOfOptPtr r)
        rest) F m' →
      Q (r, ()) m') :
    Γ "lk_mk_rec_name" [i64, i64] [i64] (rt, nm, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkRec
  have ⟨_, _, _, _, _, _, _, _, hInv, _, hFr, hm⟩ := hPre
  refine ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)), nmV,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInv, hFr, hNm, hNmR, hm, fun r H' m' hle hInv' hrN hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr 0#64)
            rest))) := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) r =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r)
            rest))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr0]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hrN (v2_ct_tcPre_of_heapStep hPre hle hInv'' hm')

private theorem v2_ct2_lparams_to_levels_step {Γ : Env} {st rt pool envRaw stRaw lh ln lp : BitVec
  64}
    {te : BitVec 32} {lps : List LkName} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hLp2L : Γ.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (hLp : LiveLpsIn H lp lps)
    (hLpR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) lp)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        rest))))) H H' →
      (r ≠ 0#64 → LiveLevelsIn H' r (lps.map LkLevel.param)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData td lctxN (bagAdd (v2BagOfOptPtr r)
        rest) F m' →
      Q (r, ()) m') :
    Γ "lk_level_lparams_to_levels" [i64, i64] [i64] (rt, lp, ()) m Q (fun _ _ _ _ => False) := by
  apply hLp2L
  have ⟨_, _, _, _, _, _, _, _, hInv, _, hFr, hm⟩ := hPre
  refine ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)), lps,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInv, hFr, hLp, hLpR, hm, fun r H' m' hle hInv' hrL hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr 0#64)
            rest))) := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))) r =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r)
            rest))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr0]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  exact hQ r H' m' hle hrL (v2_ct_tcPre_of_heapStep hPre hle hInv'' hm')

private theorem v2_ct2_expr_mk_const_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm us : BitVec
  64}
    {te : BitVec 32} {nmV : LkName} {usV : List LkLevel} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkC : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hNmNe : nm ≠ 0#64) (hUsNe : us ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr nm) (bagAdd (v2BagOfOptPtr us) rest)) F m)
    (hNm : LiveNameIn H nm nmV) (hUs : LiveLevelsIn H us usV) (hDb : ∀ u ∈ usV, u.DepthBounded)
    (hQ : ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        rest))))) H H' →
      (r ≠ 0#64 → LiveExprIn H' r (.const nmV usV)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext envData td lctxN (bagAdd (v2BagOfOptPtr r)
        rest) F m' →
      Q (r, ()) m') :
    Γ "lk_expr_mk_const" [i64, i64, i64] [i64] (rt, nm, us, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkC
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSp, hFr, hm⟩ := hPre
  let Rbase := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 (rcAdd1 Rbase nm) us) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr nm) (bagAdd (v2BagOfOptPtr us) rest)))) =
        rcAdd1 (rcAdd1 Rbase nm) us := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hNmNe, ite_eq_right hUsNe]; simp only [bagSingle]
      split <;> split <;> omega
    exact hEq ▸ hInv
  refine ⟨H, ext, Rbase, nmV, usV, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td
    F,
    hInvS, hFr, hNm, hUs, hDb, hm, fun r H' m' hle hInv' hrE hm' => ?_⟩
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : Rbase = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd
        (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hr0]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv''.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv''.1.1
      (hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rbase, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hLctx' : LiveLctxChainMemSafe H' lctxN lh :=
    v2_ct_lctx_mono_bag hle (fun q => by simp only [Rbase, bagAdd]; omega) hLctx
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext envData td
    F) :=
    fun q cc hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
      hSp q cc hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext envData td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H')) (by
      unfold v2IndTcSliceMem at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact hQ r H' m' hle hrE ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSp,
    hFr', hm''⟩

private theorem v2_ct2_check_struct_step {Γ : Env} {st rt pool envRaw stRaw lh ln e : BitVec 64}
    {te : BitVec 32} {eE : LkExpr} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (heE : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) e)
    (hQ : ∀ (sr : BitVec 32) (m' : Mem 64),
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m' → Q (sr,
        ()) m') :
    Γ "lk_expr_check_structural" [i64, i64] [i32] (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  apply hStruct
  have ⟨a, b, c, d, e1, f, g, h, hInv, j, hFr, hm⟩ := hPre
  exact ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)), eE,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInv, heE, heR, hFr, hm, fun sr m' hm' => hQ sr m' ⟨a, b, c, d, e1, f, g, h, hInv, j, hFr, hm'⟩⟩

private theorem v2_ct2_level_unary_step {Γ : Env} {fn : Sym} {st rt pool envRaw stRaw lh ln u :
  BitVec 64}
    {te : BitVec 32} {uL : LkLevel} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hU : Γ.Has fn v2LevelUnaryPredSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m)
    (huL : LiveLevelIn H u uL)
    (huR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      rest)))) u)
    (hQ : ∀ (r : BitVec 32) (m' : Mem 64), (r = 0#32 ∨ r = 1#32 ∨ r = 2#32) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest F m' → Q (r, ()) m') :
    Γ fn [i64, i64] [i32] (rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply hU
  have ⟨a, b, c, d, e1, f, g, h, hInv, j, hFr, hm⟩ := hPre
  exact ⟨H, ext, bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest)), uL,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F,
    hInv, hFr, huL, huR, hm, fun r m' hr hm' => hQ r m' hr ⟨a, b, c, d, e1, f, g, h, hInv, j, hFr,
      hm'⟩⟩

private theorem v2_ct2_par_in_bag {n : Nat} {xs : List (BitVec 64)} {j : Nat}
    (hj : j < n) (hjl : j < xs.length) (hne : xs[j]'hjl ≠ 0#64) :
    1 ≤ v2BagOfArrPrefix n xs (xs[j]'hjl) := by
  induction n generalizing xs j with
  | zero => omega
  | succ m ih =>
    cases xs with
    | nil => cases hjl
    | cons a as =>
      cases j with
      | zero =>
        simp only [v2BagOfArrPrefix, bagAdd, v2BagOfOptPtr, List.getElem_cons_zero] at hne ⊢
        rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega
      | succ j' =>
        simp only [v2BagOfArrPrefix, bagAdd, List.getElem_cons_succ] at hne ⊢
        have := ih (xs := as) (j := j') (by omega) (by simp at hjl; omega) hne; omega

private theorem v2_ct2_params_mono {H H' : LkHeapMap} {R : Bag}
    {n : Nat} {par : List (BitVec 64)} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hLctx : LiveLctxChainMemSafe H lctxN lh)
    (hLhIn : ∀ q, v2BagOfOptPtr lh q ≤ R q)
    (hParIn : ∀ q, v2BagOfArrPrefix n par q ≤ R q)
    (hPar : ∀ k (_hk : k < n) (hkl : k < par.length),
      ∃ fid, LiveExprIn H (par[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H lctxN fid) :
    ∀ k (_hk : k < n) (hkl : k < par.length),
      ∃ fid, LiveExprIn H' (par[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H' lctxN fid := by
  intro k hk hkl
  obtain ⟨fid, hfk, hmemk⟩ := hPar k hk hkl
  have hne : par[k]'hkl ≠ 0#64 := (v2_pos_expr_info (rt := 0#64) hfk).1
  have hpkR : HeapReach H (rcSupp R) (par[k]'hkl) := TwoZoneReach.root (by
    have h1 := v2_ct2_par_in_bag hk hkl hne; have h2 := hParIn (par[k]'hkl); unfold rcSupp; omega)
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp R) lh := fun _ => TwoZoneReach.root (by
    have hne0 := (v2_pos_lctx_live_info hLctx).1
    have h1 := hLhIn lh; simp only [v2BagOfOptPtr] at h1; rw [ite_eq_right hne0] at h1
    simp only [bagSingle, ↓reduceIte] at h1; unfold rcSupp; omega)
  exact ⟨fid, liveExprIn_mono_on hle v2Step hpkR hfk,
    v2FvarInLctx_mono hle hLctx hLhR hmemk⟩

private theorem v2_ct2_frame_cells {st rt pool envRaw stRaw lh ln lparams nparams indName origTy
    ic ngPfx ng ni lv rl rn np : BitVec 64} {te nz : BitVec 32} {par ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (h : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN rest
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng ni par ta
        (v2CtExtraMem st lparams origTy lv rl rn nz np F)) m) :
    (∃ R, (cell (t := i32) (st + 164#64) te ⋆ R) m) ∧
    (∃ R, (cell64 (st + 48#64) nparams ⋆ R) m) ∧
    (∃ R, (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
      cell64 (st + 64#64) indName ⋆ R) m) ∧
    (∃ R, (cell64 (st + 64#64) indName ⋆ R) m) ∧
    (∃ R, (cell64 (st + 72#64) origTy ⋆ R) m) ∧
    (∃ R, (cell64 (st + 72#64) origTy ⋆ cell64 (st + 40#64) lparams ⋆ R) m) ∧
    (∃ R, (cell64 (st + 40#64) lparams ⋆ R) m) := by
  have hm := h.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm
  exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩,
    ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩

private def v2CtField (e : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  e |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) 0#64

private def v2CtJnzEF (e : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  e |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE

private def v2CtLoopGroupExpr (st rt cur0 : BitVec 64) : Expr Val Cont [i32] :=
  lk_v2_ind_check_type_body Val Cont (st, ())
    |> v2KLoad (t := i64) rt
    |> v2CtField |> v2CtField |> v2CtField |> v2KCall (bs := [i32]) (0#32, ()) |> v2CtJnzEF
    |> v2CtField |> v2KCall (bs := [i64]) (0#64, ()) |> v2CtJnzEF
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KStore
    |> v2CtField |> v2CtField |> v2KCall (bs := [i32]) (0#32, ()) |> v2CtJnzEF
    |> v2CtField |> v2KCall (bs := [i32]) (0#32, ()) |> v2CtJnzEF
    |> v2CtField |> v2KCall (bs := [i32]) (0#32, ()) |> v2CtJnzEF
    |> v2CtField |> v2KCall (bs := [i32]) (0#32, ()) |> v2CtJnzEF
    |> v2CtField |> v2CtField |> v2KCall (bs := [i64]) (0#64, ()) |> v2CtJnzEF
    |> v2KCall (bs := [i32]) (0#32, ())
    |> v2CtField |> v2KCall (bs := [i64]) (0#64, ()) |> v2CtJnzEF
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KStore
    |> v2CtField |> v2KCall (bs := [i64]) (cur0, ()) |> v2CtJnzEF

private def v2CtPostLoopExpr (st rt curF iF nidxF shF snF : BitVec 64) (hsF rcF : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  v2CtLoopGroupExpr st rt 0#64
    |> v2KGrpB0 (ts := [i64, i64, i64, i64, i64, i32, i32]) J1
         (curF, iF, nidxF, shF, snF, hsF, rcF, ())

private def v2CtPostLoopEExpr (st rt curF iF nidxF shF snF : BitVec 64)
    (hsF rcF rc1 rc2 : BitVec 32) (J1 : Cont [i64, i64, i64, i64, i64, i32, i32])
    (Ja Jb : Cont [i32]) (Jc Jd : Cont []) : Expr Val Cont [i32] :=
  v2CtPostLoopExpr st rt curF iF nidxF shF snF hsF rcF J1
    |> v2KGrpB0 (ts := [i32]) Ja (rc1, ())
    |> v2KGrpB0 (ts := [i32]) Jb (rc2, ())
    |> v2KGrpB0 (ts := []) Jc ()
    |> v2KGrpB0 (ts := []) Jd ()

private def v2CtLoopBodyExpr (st rt cur0 : BitVec 64)
    (J1 : Cont [i64, i64, i64, i64, i64, i32, i32]) : Expr Val Cont [i32] :=
  v2CtLoopGroupExpr st rt cur0
    |> v2KGrpE (ts := [i64, i64, i64, i64, i64, i32, i32]) J1

private def v2CtLoopCmpExpr (st rt cur0 cur i nidx sh sn : BitVec 64) (hs : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i64, i32, i32])
    (L : Cont [i64, i64, i64, i64, i64, i32]) (Js : Cont [i64, i64, i64, i64, i64, i32,
      i32]) : Expr Val Cont [i32] :=
  v2CtLoopBodyExpr st rt cur0 J1
    |> v2KGrpB0 (ts := [i64, i64, i64, i64, i64, i32]) L (cur, i, nidx, sh, sn, hs, ())
    |> v2KCall (bs := [i32]) (7#32, ())
    |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KGrpE (ts := [i64, i64, i64, i64, i64, i32, i32]) Js
    |> v2CtField |> v2KLet (ts := [.bool]) (true, ())

private def v2CtLoopParamExpr (st rt cur0 cur i nidx sh sn : BitVec 64) (hs : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i64, i32, i32])
    (L : Cont [i64, i64, i64, i64, i64, i32]) (Js : Cont [i64, i64, i64, i64, i64, i32,
      i32]) : Expr Val Cont [i32] :=
  v2CtLoopCmpExpr st rt cur0 cur i nidx sh sn hs J1 L Js |> v2KJnzT

private def v2CtLoopIdxExpr (st rt cur0 cur i nidx sh sn : BitVec 64) (hs : BitVec 32)
    (J1 : Cont [i64, i64, i64, i64, i64, i32, i32])
    (L : Cont [i64, i64, i64, i64, i64, i32]) (Js : Cont [i64, i64, i64, i64, i64, i32,
      i32]) : Expr Val Cont [i32] :=
  v2CtLoopCmpExpr st rt cur0 cur i nidx sh sn hs J1 L Js |> v2KJnzE

private def v2CtLoopExitPost (st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
    ngIdx0 rnm lvls : BitVec 64) (isNz0 : BitVec 32) (ta : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (envData : LkDecodeEnvData)
    (lps : List LkName) (rnmV : LkName) (rest : Bag) (F : Mem 64 → Prop) :
    Tup Val [i64, i64, i64, i64, i64, i32, i32] → Mem 64 → Prop :=
  fun (curF, iF, nidxF, shF, _snF, hsF, rcF, _) mF =>
    let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)
    ∃ (lhF lnF ngF npF : BitVec 64) (teF : BitVec 32) (parF : List (BitVec 64))
      (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData)
      (lctxNF savedNF : List (BitVec 64)),
      parF.length = 16 ∧ iF.toNat ≤ nparams.toNat ∧ npF.toNat ≤ nparams.toNat ∧ nidxF.toNat ≤ 16 ∧
      ngF.toNat ≤ ngIdx0.toNat + 32 ∧
      (rcF = 0#32 → npF = iF ∧ curF ≠ 0#64 ∧ ∃ curFE, LiveExprIn HF curF curFE) ∧
      ((hsF = 0#32 ∧ shF = 0#64 ∧
        ∀ k (_hk : k < npF.toNat) (hkl : k < parF.length),
          ∃ fid, LiveExprIn HF (parF[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HF lctxNF fid) ∨
       (hsF = 1#32 ∧ iF = nparams ∧ npF = nparams ∧ LiveLctxChainMemSafe HF savedNF shF ∧
        ∀ k (_hk : k < nparams.toNat) (hkl : k < parF.length),
          ∃ fid, LiveExprIn HF (parF[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HF savedNF fid)) ∧
      LiveNameIn HF rnm rnmV ∧ LiveLevelsIn HF lvls (lps.map LkLevel.param) ∧
      LkDecodePreservesReach (H0, ext0) (HF, extF) Rkeep
        (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhF lnF teF
            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngF 0#64 parF ta
              (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 npF F)) mX → q ∈ mX) ∧
      v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HF extF envData tdF lctxNF
        (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr shF)
          (bagAdd (v2CtOwnedBag parF npF rnm 0#64 0#64 lvls ngPfx) rest)))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngF 0#64 parF ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 npF F)) mF

private def v2CtLoopInv (st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
    ngIdx0 rnm lvls : BitVec 64) (isNz0 : BitVec 32) (ta : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (envData : LkDecodeEnvData)
    (lps : List LkName) (rnmV : LkName) (rest : Bag) (F : Mem 64 → Prop) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      LkExpr × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 64) ×
      LkHeapMap × AllocMap × LkDecodeTcStateData × List (BitVec 64) × List (BitVec 64)) →
    Mem 64 → Prop :=
  fun ⟨cur, i, nidx, sh, _sn, hs, curE, lhI, lnI, ngI, teI, parI, HI, extI, tdI, lctxNI,
    savedNI⟩ mI =>
    let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)
    parI.length = 16 ∧ i.toNat ≤ nparams.toNat ∧ nidx.toNat ≤ 16 ∧
    ngI.toNat ≤ ngIdx0.toNat + i.toNat + nidx.toNat ∧
    cur ≠ 0#64 ∧ LiveExprIn HI cur curE ∧
    ((hs = 0#32 ∧ sh = 0#64 ∧
      ∀ k (_hk : k < i.toNat) (hkl : k < parI.length),
        ∃ fid, LiveExprIn HI (parI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI lctxNI fid) ∨
     (hs = 1#32 ∧ i = nparams ∧ LiveLctxChainMemSafe HI savedNI sh ∧
      ∀ k (_hk : k < nparams.toNat) (hkl : k < parI.length),
        ∃ fid, LiveExprIn HI (parI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI savedNI fid)) ∧
    LiveNameIn HI rnm rnmV ∧ LiveLevelsIn HI lvls (lps.map LkLevel.param) ∧
    LkDecodePreservesReach (H0, ext0) (HI, extI) Rkeep
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhI lnI teI
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) mX → q ∈ mX) ∧
    v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI envData tdI lctxNI
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2CtOwnedBag parI i rnm 0#64 0#64 lvls ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) mI


private theorem v2_ct_post_loop_E_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 rnm lvls
      curF iF npF nidxF shF snF lhD lnD ngF rlB : BitVec 64}
    {hsF rcF rc1 rc2 teB nzB : BitVec 32}
    {parF ta : List (BitVec 64)}
    {H0 HD : LkHeapMap} {ext0 extB : AllocMap}
    {envData : LkDecodeEnvData} {tdB : LkDecodeTcStateData} {lctxND : List (BitVec 64)}
    {lps : List LkName} {indNm rnmV : LkName} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i64, i32, i32]} {Ja Jb : Cont [i32]} {Jc Jd : Cont []}
    {mD : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkC : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hIndNmNe0 : indName ≠ 0#64) (hrnm0 : rnm ≠ 0#64) (hLv0 : lvls ≠ 0#64)
    (hpLF : parF.length = 16) (hnpFLe : npF.toNat ≤ nparams.toNat) (hniFLe : nidxF.toNat ≤ 16)
    (hngFLe : ngF.toNat ≤ ngIdx0.toNat + 32)
    (hindNm0 : LiveNameIn H0 indName indNm) (hindNmR0 : HeapReach H0 (rcSupp rest) indName)
    (hrc2D : rc2 = 0#32 → npF = nparams ∧ rlB ≠ 0#64 ∧ (∃ uR, LiveLevelIn HD rlB uR) ∧
      ∀ k (_hk : k < nparams.toNat) (hkl : k < parF.length),
        ∃ fid, LiveExprIn HD (parF[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HD lctxND fid)
    (hrnmD : LiveNameIn HD rnm rnmV) (hlvlsD : LiveLevelsIn HD lvls (lps.map LkLevel.param))
    (hPres0D : LkDecodePreservesReach (H0, ext0) (HD, extB)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhD lnD teB
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngF 0#64 parF ta
            (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F)) mX → q ∈ mX))
    (hTcD : v2IndTcPre st rt pool envRaw stRaw lhD lnD teB HD extB envData tdB lctxND
      (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64 lvls ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngF 0#64 parF ta
        (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F)) mD)
    (hQ : ∀ rc m', v2CheckTypePost st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
      ngIdx0 ta H0 ext0 envData lps rest F rc m' → Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CtPostLoopEExpr st rt curF iF nidxF shF snF hsF rcF rc1 rc2 J1 Ja Jb Jc Jd) mD := by
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hQ_box : Unit → _ := fun () => hQ; clear hQ
  conv => arg 4; whnf
  -- Post-loop step E: `if (rc != 0) return rc; st->nindices = nidx; mk_const`!
  by_cases hrc2 : rc2 ≠ 0#32
  · sym => fsteps; ftactic =>
      exact hQ_box () rc2 mD (v2_ct2_err_post hrc2 hpLF hnpFLe (by decide) hngFLe hPres0D hTcD)
  · have hrc2' : rc2 = 0#32 := Classical.not_not.mp hrc2; subst hrc2'
    obtain ⟨rfl, hrlNe, ⟨uR, huRLive⟩, hParOk⟩ := hrc2D rfl
    have hmD_ni : (cell64 (st + 216#64) 0#64 ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 96#64) lvls ⋆
        (LkTwoZoneExtInv rt HD LkPersistMap.empty extB ⋆ cell64 st rt ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
         cell (t := i32) (st + 164#64) teB ⋆ sfLocalCtxMem (st + 168#64) lhD lnD pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 48#64) npF ⋆ cell64 (st + 104#64) 0#64 ⋆
         sfNameGenMem (st + 192#64) ngPfx ngF ⋆ array64 (st + 272#64) parF ⋆
         array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
         cell64 (st + 72#64) origTy ⋆ cell64 (st + 112#64) rlB ⋆
         cell64 (st + 128#64) rnm ⋆ cell (t := i32) (st + 136#64) nzB ⋆
         cell64 (st + 208#64) npF ⋆ F ⋆
         tdB.mem (HD, extB) stRaw rt pool envRaw ⋆ envData.mem (HD, extB) envRaw)) mD := by
      have hm := hTcD.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm; fperm hm
    sym => fsteps; ftactic =>
      rename_i mE hmE
      have hTcE := v2_ct_tcPre_upd (ic2 := 0#64) (ng2 := ngF) (ni2 := nidxF)
        (lv2 := lvls) (rl2 := rlB) (rn2 := rnm) (e2 := teB) (nz2 := nzB) (np2 := npF) rfl hTcD
        (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmE)
      have hindNmD : LiveNameIn HD indName indNm :=
        liveNameIn_mono_on hPres0D.2 v2Step
          (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hindNmR0) hindNm0
      have hindNmRD : HeapReach HD (rcSupp Rkeep) indName :=
        v2RMono hPres0D.2 (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hindNmR0)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_inc_step hInc hIndNmNe0 hTcE (v2_liveName_liveObj hindNmD)
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hindNmRD)))
        fun mE1 hleDE1 hTcE1 => ?_
      let HE1 := LkHeapMap.incAtN HD indName 1
      have hlvlsE1 : LiveLevelsIn HE1 lvls (lps.map LkLevel.param) :=
        liveLevelsIn_mono_on hleDE1 v2Step
          (TwoZoneReach.root (by
            simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
            simp only [bagSingle, ↓reduceIte]; omega)) hlvlsD
      have hmE1_lv : (cell64 (st + 96#64) lvls ⋆
          (LkTwoZoneExtInv rt HE1 LkPersistMap.empty extB ⋆ cell64 st rt ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
           cell (t := i32) (st + 164#64) teB ⋆ sfLocalCtxMem (st + 168#64) lhD lnD pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 48#64) npF ⋆ cell64 (st + 64#64) indName ⋆
           cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngF ⋆
           cell64 (st + 216#64) nidxF ⋆ array64 (st + 272#64) parF ⋆
           array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
           cell64 (st + 72#64) origTy ⋆ cell64 (st + 112#64) rlB ⋆
           cell64 (st + 128#64) rnm ⋆ cell (t := i32) (st + 136#64) nzB ⋆
           cell64 (st + 208#64) npF ⋆ F ⋆
           tdB.mem (HE1, extB) stRaw rt pool envRaw ⋆ envData.mem (HE1, extB) envRaw)) mE1 := by
        have hm := hTcE1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm; fperm hm
      sym => fsteps; ftactic =>
        clear hmE1_lv
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_inc_step hInc hLv0 hTcE1 (v2_liveLevels_liveObj hlvlsE1).2
          (Or.inr (Or.inr (TwoZoneReach.root (by
            simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
            simp only [bagSingle, ↓reduceIte]; omega))))
          fun mE2 hleE12 hTcE2 => ?_
        let HE2 := LkHeapMap.incAtN HE1 lvls 1
        have hleDE2 : LkHeapLeOn (HeapReach HD (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
          lhD) (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64 lvls ngPfx) rest))))) HD HE2 :=
          lkHeapLeOn_reach_trans hleDE1 (hleE12.anti fun p hp =>
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        have hindNmE2 : LiveNameIn HE2 indName indNm :=
          liveNameIn_mono_on hleDE2 v2Step
            (heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hindNmRD) hindNmD
        have hlvlsE2 : LiveLevelsIn HE2 lvls (lps.map LkLevel.param) :=
          liveLevelsIn_mono_on hleE12 v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
              simp only [bagSingle, ↓reduceIte]; omega)) hlvlsE1
        have hTcE2_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr indName) (bagAdd
          (v2BagOfOptPtr lvls)
          (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64 lvls ngPfx) rest)))
          (fun q => by simp only [bagAdd]; omega) hTcE2
        have hmE2_mk : (cell64 (st + 64#64) indName ⋆ cell64 (st + 96#64) lvls ⋆
            (LkTwoZoneExtInv rt HE2 LkPersistMap.empty extB ⋆ cell64 st rt ⋆
             cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
             cell (t := i32) (st + 164#64) teB ⋆ sfLocalCtxMem (st + 168#64) lhD lnD pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             cell64 (st + 48#64) npF ⋆ cell64 (st + 104#64) 0#64 ⋆
             sfNameGenMem (st + 192#64) ngPfx ngF ⋆ cell64 (st + 216#64) nidxF ⋆
             array64 (st + 272#64) parF ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
             cell64 (st + 72#64) origTy ⋆ cell64 (st + 112#64) rlB ⋆ cell64 (st + 128#64) rnm ⋆
             cell (t := i32) (st + 136#64) nzB ⋆ cell64 (st + 208#64) npF ⋆ F ⋆
             tdB.mem (HE2, extB) stRaw rt pool envRaw ⋆ envData.mem (HE2, extB) envRaw)) mE2 := by
          have hm := hTcE2.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm; fperm hm
        sym => fsteps; ftactic =>
          clear hmE2_mk
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_ct2_expr_mk_const_step hMkC hIndNmNe0 hLv0 hTcE2_s hindNmE2 hlvlsE2
            (fun u hu => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu;
              unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide)
            fun ic HF2 mF2 hleE2F2 hicL hTcF2 => ?_
          have hleDF2 : LkHeapLeOn (HeapReach HD (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr
            lhD) (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64 lvls ngPfx) rest))))) HD HF2 :=
            lkHeapLeOn_reach_trans hleDE2 (hleE2F2.anti fun p hp =>
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          have hleDF2_k : LkHeapLeOn (HeapReach HD (rcSupp Rkeep)) HD HF2 :=
            hleDF2.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp
          have hPres0F2 : LkDecodePreservesReach (H0, ext0) (HF2, extB) Rkeep
              (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
                ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhD lnD teB
                  (v2IndPosExtraMem st pool npF indName ic ngPfx ngF nidxF parF ta
                    (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F)) mX → q ∈ mX) :=
            v2_pos_pres_trans
              (v2_ct_pres_upd (lh2 := lhD) (ln2 := lnD) (e2 := teB) (ic2 := ic) (ng2 := ngF) (ni2 :=
                nidxF)
                (lv2 := lvls) (rl2 := rlB) (rn2 := rnm) (nz2 := nzB) (np2 := npF) rfl hPres0D)
              ⟨lkDecodePreservesOn_of_heapLeOn hleDF2_k (fun _ _ _ h => h), hleDF2_k⟩
          by_cases hic0 : ic = 0#64
          · subst hic0; sym => fsteps; ftactic =>
              exact hQ_box () 15#32 mF2 (v2_ct2_err_post (by decide) hpLF (Nat.le_refl _) hniFLe
                hngFLe hPres0F2
                (v2_pos_tcPre_rebag (fun q => by
                  simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty];
                  omega) hTcF2))
          · have hmF2_ic : (cell64 (st + 104#64) 0#64 ⋆
                (LkTwoZoneExtInv rt HF2 LkPersistMap.empty extB ⋆ cell64 st rt ⋆
                 cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                 cell (t := i32) (st + 164#64) teB ⋆ sfLocalCtxMem (st + 168#64) lhD lnD pool ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 cell64 (st + 48#64) npF ⋆ cell64 (st + 64#64) indName ⋆
                 sfNameGenMem (st + 192#64) ngPfx ngF ⋆ cell64 (st + 216#64) nidxF ⋆
                 array64 (st + 272#64) parF ⋆ array64 (st + 2096#64) ta ⋆
                 v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F ⋆
                 tdB.mem (HF2, extB) stRaw rt pool envRaw ⋆ envData.mem (HF2,
                   extB) envRaw)) mF2 := by
              have hm := hTcF2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
                v2IndPosExtraMem at hm; fperm hm
            sym => fsteps; ftactic =>
              rename_i mF3 hmF3
              have hTcF3 := v2_pos_tcPre_rebag (R2 := bagAdd (v2CtOwnedBag parF npF rnm rlB ic lvls
                ngPfx) rest)
                (fun q => by
                  simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
                (v2_ct_tcPre_upd (ic2 := ic) (ng2 := ngF) (ni2 := nidxF) (lv2 := lvls) (rl2 := rlB)
                  (rn2 := rnm) (e2 := teB) (nz2 := nzB) (np2 := npF) rfl hTcF2
                  (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmF3))
              exact hQ_box () 0#32 mF3 ⟨lhD, lnD, ic, ngF, nidxF, lvls, rlB, rnm, npF, teB, nzB,
                parF, HF2, extB, tdB, lctxND,
                hpLF, Nat.le_refl _, hniFLe, hngFLe, hPres0F2,
                fun _ => ⟨hrnm0, ⟨rnmV, liveNameIn_mono_on hleDF2 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                    rw [ite_eq_right hrnm0]; simp only [bagSingle, ↓reduceIte]; omega)) hrnmD⟩,
                  hLv0, liveLevelsIn_mono_on hleDF2 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
                    simp only [bagSingle, ↓reduceIte]; omega)) hlvlsD,
                  rfl, v2_ct2_params_mono hleDF2 hTcD.2.2.2.2.2.2.2.1
                    (fun q => by simp only [bagAdd]; omega)
                    (fun q => by simp only [v2CtOwnedBag, bagAdd]; omega) hParOk,
                  hrlNe, ⟨uR, liveLevelIn_mono_on hleDF2 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                      rw [ite_eq_right hrlNe]; simp only [bagSingle, ↓reduceIte]; omega)) huRLive⟩,
                  hic0, ⟨_, hicL hic0⟩⟩, hTcF3⟩


private theorem v2_ct_post_loop_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 rnm lvls
      curF iF nidxF shF snF : BitVec 64}
    {isNz0 hsF rcF : BitVec 32} {ta : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {envData : LkDecodeEnvData}
    {lps : List LkName} {indNm rnmV : LkName} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i64, i32, i32]} {mF : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hSort : Γ.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hNz : Γ.Has "lk_level_is_never_zero" v2LevelUnaryPredSpec)
    (hMkC : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hIndNmNe0 : indName ≠ 0#64) (hrnm0 : rnm ≠ 0#64) (hLv0 : lvls ≠ 0#64)
    (hindNm0 : LiveNameIn H0 indName indNm) (hindNmR0 : HeapReach H0 (rcSupp rest) indName)
    (hExit : v2CtLoopExitPost st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0
      rnm lvls isNz0 ta H0 ext0 envData lps rnmV rest F (curF, iF, nidxF, shF, snF, hsF, rcF,
        ()) mF)
    (hQ : ∀ rc m', v2CheckTypePost st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
      ngIdx0 ta H0 ext0 envData lps rest F rc m' → Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CtPostLoopExpr st rt curF iF nidxF shF snF hsF rcF J1) mF := by
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)
  rcases hExit with ⟨lhF, lnF, ngF, npF, teF, parF, HF, extF, tdF, lctxNF, savedNF,
    hpLF, hiFLe, hnpFLe, hniFLe, hngFLe, hcurFLive, hParInvF, hrnmF, hlvlsF, hPres0F, hTcF⟩
  let ParInv (H : LkHeapMap) : Prop :=
    (hsF = 0#32 ∧ shF = 0#64 ∧
      ∀ k (_hk : k < npF.toNat) (hkl : k < parF.length),
        ∃ fid, LiveExprIn H (parF[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H lctxNF fid) ∨
    (hsF = 1#32 ∧ iF = nparams ∧ npF = nparams ∧ LiveLctxChainMemSafe H savedNF shF ∧
      ∀ k (_hk : k < nparams.toNat) (hkl : k < parF.length),
        ∃ fid, LiveExprIn H (parF[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H savedNF fid)
  let Pres0 (lh ln rl : BitVec 64) (te nz : BitVec 32) (H : LkHeapMap) (ext : AllocMap) : Prop :=
    LkDecodePreservesReach (H0, ext0) (H, ext) Rkeep
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngF 0#64 parF ta
            (v2CtExtraMem st lparams origTy lvls rl rnm nz npF F)) mX → q ∈ mX)
  have hParMono : ∀ {HA HB : LkHeapMap} {R : Bag},
      LkHeapLeOn (HeapReach HA (rcSupp R)) HA HB →
      LiveLctxChainMemSafe HA lctxNF lhF →
      (∀ q, v2BagOfOptPtr lhF q ≤ R q) → (∀ q, v2BagOfOptPtr shF q ≤ R q) →
      (∀ q, v2BagOfArrPrefix npF.toNat parF q ≤ R q) → ParInv HA → ParInv HB := by
    intro HA HB R hle hLctx hLh hSh hParIn hP
    rcases hP with ⟨h1, h2, hP0⟩ | ⟨h1, h2, h3, hSA, hP1⟩
    · exact Or.inl ⟨h1, h2, v2_ct2_params_mono hle hLctx hLh hParIn hP0⟩
    · exact Or.inr ⟨h1, h2, h3, v2_ct_lctx_mono_bag hle hSh hSA,
        v2_ct2_params_mono hle hSA hSh (by rw [← h3]; exact hParIn) hP1⟩
  conv => arg 4; whnf
  -- Post-loop step A: `if (rc == 0 && i != st->nparams) rc = 4;`
  refine wp_join_group (ts := [i32])
    (fun (rc1, _) mA => mA = mF ∧
      (rc1 = 0#32 → rcF = 0#32 ∧ iF = nparams))
    (fun Ja (rc1, _) mA ⟨hmA, hrc1Ok⟩ => by
      subst hmA
      -- Post-loop step B: `if (rc1 == 0) { se = ensure_sort; ... }`
      refine wp_join_group (ts := [i32])
        (fun (rc2, _) mB =>
          ∃ (rlB : BitVec 64) (teB nzB : BitVec 32)
            (HB : LkHeapMap) (extB : AllocMap) (tdB : LkDecodeTcStateData),
            (rc2 = 0#32 → npF = nparams ∧ rlB ≠ 0#64 ∧ ∃ uR, LiveLevelIn HB rlB uR) ∧
            ParInv HB ∧ LiveNameIn HB rnm rnmV ∧ LiveLevelsIn HB lvls (lps.map LkLevel.param) ∧
            Pres0 lhF lnF rlB teB nzB HB extB ∧
            v2IndTcPre st rt pool envRaw stRaw lhF lnF teB HB extB envData tdB lctxNF
              (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr shF)
                (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64 lvls ngPfx) rest)))
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngF 0#64 parF ta
                (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F)) mB)
        (fun Jb (rc2, _) mB ⟨rlB, teB, nzB, HB, extB, tdB, hrc2Ok, hParB, hrnmB, hlvlsB, hPres0B,
          hTcB⟩ => by
          -- Post-loop step C: `if (cur != 0) lk_dec(rt, cur);`
          refine wp_join_group (ts := [])
            (fun _ mC =>
              ∃ (HC : LkHeapMap),
                (rc2 = 0#32 → npF = nparams ∧ rlB ≠ 0#64 ∧ ∃ uR, LiveLevelIn HC rlB uR) ∧
                ParInv HC ∧ LiveNameIn HC rnm rnmV ∧ LiveLevelsIn HC lvls (lps.map LkLevel.param) ∧
                Pres0 lhF lnF rlB teB nzB HC extB ∧
                v2IndTcPre st rt pool envRaw stRaw lhF lnF teB HC extB envData tdB lctxNF
                  (bagAdd (v2BagOfOptPtr shF)
                    (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64 lvls ngPfx) rest))
                  (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngF 0#64 parF ta
                    (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F)) mC)
            (fun Jc _ mC ⟨HC, hrc2C, hParC, hrnmC, hlvlsC, hPres0C, hTcC⟩ => by
              -- Post-loop step D: `if (have_saved != 0) { restore lctx; lk_dec(old_h); }`
              refine wp_join_group (ts := [])
                (fun _ mD =>
                  ∃ (lhD lnD : BitVec 64) (HD : LkHeapMap) (lctxND : List (BitVec 64)),
                    (rc2 = 0#32 → npF = nparams ∧ rlB ≠ 0#64 ∧ (∃ uR, LiveLevelIn HD rlB uR) ∧
                      ∀ k (_hk : k < nparams.toNat) (hkl : k < parF.length),
                        ∃ fid, LiveExprIn HD (parF[k]'hkl) (.fvar fid) ∧
                          v2FvarInLctx HD lctxND fid) ∧
                    LiveNameIn HD rnm rnmV ∧ LiveLevelsIn HD lvls (lps.map LkLevel.param) ∧
                    Pres0 lhD lnD rlB teB nzB HD extB ∧
                    v2IndTcPre st rt pool envRaw stRaw lhD lnD teB HD extB envData tdB lctxND
                      (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64 lvls ngPfx) rest)
                      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngF 0#64 parF ta
                        (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F)) mD)
                (fun Jd _ mD ⟨lhD, lnD, HD, lctxND, hrc2D, hrnmD, hlvlsD, hPres0D, hTcD⟩ => by
                  exact v2_ct_post_loop_E_wp (curF := curF) (iF := iF) (shF := shF) (snF :=
                    snF) (hsF := hsF)
                    (rcF := rcF) (rc1 := rc1) (J1 := J1) (Ja := Ja) (Jb := Jb) (Jc := Jc) (Jd := Jd)
                    hInc hMkC hIndNmNe0 hrnm0 hLv0 hpLF hnpFLe hniFLe hngFLe hindNm0 hindNmR0
                    hrc2D hrnmD hlvlsD hPres0D hTcD hQ)
                fun Jd hJd => by
                  rcases hParC with ⟨rfl, rfl, hPar0⟩ | ⟨rfl, _, rfl, hSavedC, hPar1⟩
                  · sym => fsteps; ftactic =>
                      exact ⟨lhF, lnF, HC, lctxNF,
                        fun h => have ⟨rfl, hrlNe, huR⟩ := hrc2C h; ⟨rfl, hrlNe, huR, hPar0⟩,
                        hrnmC, hlvlsC, hPres0C,
                        v2_pos_tcPre_rebag (fun q => by
                          simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcC⟩
                  · have hLhFNe := (v2_pos_lctx_live_info hTcC.2.2.2.2.2.2.2.1).1
                    have hmC_l : (cell64 (st + 168#64) lhF ⋆ cell64 (st + 176#64) lnF ⋆
                        (LkTwoZoneExtInv rt HC LkPersistMap.empty extB ⋆ cell64 st rt ⋆
                         cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teB ⋆
                         cell64 (st + 184#64) pool ⋆
                         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                         v2IndPosExtraMem st pool npF indName 0#64 ngPfx ngF 0#64 parF ta
                           (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F) ⋆
                         tdB.mem (HC, extB) stRaw rt pool envRaw ⋆ envData.mem (HC,
                           extB) envRaw)) mC := by
                      have hm := hTcC.2.2.2.2.2.2.2.2.2.2.2
                      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm;
                        simp only [BitVec.add_assoc] at hm; fperm hm
                    sym => fsteps; ftactic =>
                      rename_i _ _ mC1 hmC1
                      have hSpC1 := v2_ct_split_upd (lh2 := shF) (ln2 := snF) (e2 := teB) (ic2 :=
                        0#64) (ng2 := ngF) (ni2 := 0#64)
                        (lv2 := lvls) (rl2 := rlB) (rn2 := rnm) (nz2 := nzB) (np2 :=
                          npF) rfl hTcC.2.2.2.2.2.2.2.2.2.1
                      have hFrC1 : LkExtFramed extB (v2IndTcSliceMem st rt pool envRaw stRaw shF snF
                        teB HC extB envData tdB
                          (v2IndPosExtraMem st pool npF indName 0#64 ngPfx ngF 0#64 parF ta
                            (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F))) :=
                        fun q c hq mx hmx => v2ExtFramed_of_split (H := HC) (rt := rt) (pool :=
                          pool) hSpC1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
                      have hInvC1 : v2HeapInv HC (bagAdd tdB.bag (bagAdd envData.bag (bagAdd
                        (v2BagOfOptPtr shF)
                          (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64
                            lvls ngPfx) rest))))) := by
                        have hEq : bagAdd tdB.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lhF)
                            (bagAdd (v2BagOfOptPtr shF) (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64
                              lvls ngPfx) rest)))) = bagAdd tdB.bag (bagAdd envData.bag (bagAdd
                              (v2BagOfOptPtr shF) (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2CtOwnedBag
                              parF npF rnm rlB 0#64 lvls ngPfx) rest)))) := by
                          funext q; simp only [bagAdd]; omega
                        exact hEq ▸ hTcC.2.2.2.2.2.2.2.2.1
                      have hTcC1 : v2IndTcPre st rt pool envRaw stRaw shF snF teB HC extB envData
                        tdB savedNF
                          (bagAdd (v2BagOfOptPtr lhF) (bagAdd (v2CtOwnedBag parF npF rnm rlB 0#64
                            lvls ngPfx) rest))
                          (v2IndPosExtraMem st pool npF indName 0#64 ngPfx ngF 0#64 parF ta
                            (v2CtExtraMem st lparams origTy lvls rlB rnm nzB npF F)) mC1 :=
                        ⟨hTcC.1, hTcC.2.1, hTcC.2.2.1, hTcC.2.2.2.1, hTcC.2.2.2.2.1,
                          hTcC.2.2.2.2.2.1, hTcC.2.2.2.2.2.2.1,
                         hSavedC, hInvC1, hSpC1, hFrC1, by
                           unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem;
                             simp only [BitVec.add_assoc]; fperm hmC1⟩
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_pos_dec_extra_step hDec hLhFNe hTcC1 fun _ HD mD hleCD hTcD => ?_
                      have hleCD_k : LkHeapLeOn (HeapReach HC (rcSupp Rkeep)) HC HD :=
                        hleCD.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp
                      sym => fsteps; ftactic =>
                        exact ⟨shF, snF, HD, savedNF,
                          fun h => have ⟨rfl, hrlNe, uR, huR⟩ := hrc2C h; ⟨rfl, hrlNe,
                            ⟨uR, liveLevelIn_mono_on hleCD v2Step
                              (TwoZoneReach.root (by
                                simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                                rw [ite_eq_right hrlNe]; simp only [bagSingle, ↓reduceIte];
                                omega)) huR⟩,
                            v2_ct2_params_mono hleCD hSavedC (fun q => by
                              simp only [bagAdd]; omega)
                              (fun q => by simp only [v2CtOwnedBag, bagAdd]; omega) hPar1⟩,
                          liveNameIn_mono_on hleCD v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                              rw [ite_eq_right hrnm0]; simp only [bagSingle, ↓reduceIte];
                              omega)) hrnmC,
                          liveLevelsIn_mono_on hleCD v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                              rw [ite_eq_right hLv0]; simp only [bagSingle, ↓reduceIte];
                              omega)) hlvlsC,
                          v2_pos_pres_trans (v2_ct_pres_upd (lh2 := shF) (ln2 := snF) (e2 :=
                            teB) (ic2 := 0#64) (ng2 := ngF)
                            (ni2 := 0#64) (lv2 := lvls) (rl2 := rlB) (rn2 := rnm) (nz2 :=
                              nzB) (np2 := npF) rfl hPres0C)
                            ⟨lkDecodePreservesOn_of_heapLeOn hleCD_k (fun _ _ _ h => h), hleCD_k⟩,
                          hTcD⟩)
            fun Jc hJc => by
              by_cases hcur0 : curF = 0#64
              · subst hcur0; sym => fsteps; ftactic =>
                  exact ⟨HB, hrc2Ok, hParB, hrnmB, hlvlsB, hPres0B,
                    v2_pos_tcPre_rebag (fun q => by
                      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcB⟩
              · sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hcur0 hTcB fun _ HC mC hleBC hTcC => ?_
                  have hleBC_k : LkHeapLeOn (HeapReach HB (rcSupp Rkeep)) HB HC :=
                    hleBC.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp
                  sym => fsteps; ftactic =>
                    exact ⟨HC, fun h => have ⟨hi, hrlNe, uR, huR⟩ := hrc2Ok h; ⟨hi, hrlNe,
                      uR, liveLevelIn_mono_on hleBC v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                          rw [ite_eq_right hrlNe]; simp only [bagSingle, ↓reduceIte]; omega)) huR⟩,
                      hParMono hleBC hTcB.2.2.2.2.2.2.2.1 (fun q => by simp only [bagAdd]; omega)
                        (fun q => by simp only [bagAdd]; omega)
                        (fun q => by simp only [v2CtOwnedBag, bagAdd]; omega) hParB,
                      liveNameIn_mono_on hleBC v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                          rw [ite_eq_right hrnm0]; simp only [bagSingle, ↓reduceIte]; omega)) hrnmB,
                      liveLevelsIn_mono_on hleBC v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                          rw [ite_eq_right hLv0]; simp only [bagSingle, ↓reduceIte]; omega)) hlvlsB,
                      v2_pos_pres_trans hPres0B ⟨lkDecodePreservesOn_of_heapLeOn hleBC_k (fun _ _ _
                        h => h), hleBC_k⟩, hTcC⟩)
        fun Jb hJb => by
          by_cases hrc1 : rc1 = 0#32
          · subst hrc1
            obtain ⟨rfl, rfl⟩ := hrc1Ok rfl
            obtain ⟨rfl, hcurNe, curFE, hcurFE⟩ := hcurFLive rfl
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_st_tc_ensure_sort_step hSort hTcF hcurFE
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
                  simp only [bagSingle, ↓reduceIte]; omega))
                fun se teS HS extS tdS mS hPresFS hse0 hseOk hTcS => ?_
              have hleFS_full : LkHeapLeOn (HeapReach HF (rcSupp (bagAdd envData.bag (bagAdd
                (v2BagOfOptPtr lhF)
                  (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr shF) (bagAdd (v2CtOwnedBag
                    parF npF rnm 0#64 0#64 lvls ngPfx) rest))))))) HF HS := hPresFS.2
              have hPres0S : Pres0 lhF lnF 0#64 teS isNz0 HS extS :=
                v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhF) (ln2 := lnF) (e2 := teS) (ic2 :=
                  0#64) (ng2 := ngF) (ni2 := 0#64)
                  (lv2 := lvls) (rl2 := 0#64) (rn2 := rnm) (nz2 := isNz0) (np2 := npF) rfl hPres0F)
                  ⟨hPresFS.1.mono (fun q hq => by
                    simp only [Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) (fun _ h => h),
                   hleFS_full.anti fun p hp => heapReach_mono_roots (fun q hq => by
                     simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp⟩
              have hParS : ParInv HS :=
                hParMono hleFS_full hTcF.2.2.2.2.2.2.2.1 (fun q => by simp only [bagAdd]; omega)
                  (fun q => by simp only [bagAdd]; omega)
                  (fun q => by simp only [v2CtOwnedBag, bagAdd]; omega) hParInvF
              have hrnmS := liveNameIn_mono_on hleFS_full v2Step
                (TwoZoneReach.root (by
                  simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0];
                  simp only [bagSingle, ↓reduceIte]; omega)) hrnmF
              have hlvlsS := liveLevelsIn_mono_on hleFS_full v2Step
                (TwoZoneReach.root (by
                  simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
                  simp only [bagSingle, ↓reduceIte]; omega)) hlvlsF
              by_cases hseZ : se = 0#64
              · subst hseZ
                obtain ⟨_, hmS_te⟩ := (v2_ct2_frame_cells hTcS).1
                sym => fsteps; ftactic =>
                  exact ⟨0#64, teS, isNz0, HS, extS, tdS, fun h => absurd h (hse0 rfl), hParS,
                    hrnmS, hlvlsS, hPres0S,
                    v2_pos_tcPre_rebag (fun q => by
                      simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcS⟩
              · obtain ⟨_, uR, hseSort⟩ := hseOk hseZ
                obtain ⟨rl, hrlL, _, hedRl, hGetRl⟩ := v2_sort_level_get (rt := rt) hseSort
                obtain ⟨hrlNe, hrlObj⟩ := v2_liveLevel_liveObj hrlL
                have hLhS : LkLiveHeapInv rt HS mS :=
                  lkTwoZoneExt_to_liveHeapInv (by have hm := hTcS.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                    (LkTwoZoneExtInv rt HS LkPersistMap.empty extS ⋆
                      _) mS) hTcS.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine hGetRl mS hLhS _ _ ?_
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_inc_step hInc hrlNe hTcS hrlObj
                      (Or.inr (Or.inr (TwoZoneReach.step (TwoZoneReach.root (by
                        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hseZ];
                          simp only [bagSingle, ↓reduceIte]; omega)) hedRl)))
                      fun mS1 hleS1 hTcS1 => ?_
                    let HS1 := LkHeapMap.incAtN HS rl 1
                    have hTcS1_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr se) (bagAdd
                      (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr shF)
                      (bagAdd (v2CtOwnedBag parF npF rnm rl 0#64 lvls ngPfx) rest))))
                      (fun q => by
                        simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty];
                        omega) hTcS1
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine v2_pos_dec_extra_step hDec hseZ hTcS1_s fun _ HS2 mS2 hleS12 hTcS2 =>
                        ?_
                      have hleSS2 : LkHeapLeOn (HeapReach HS (rcSupp (bagAdd envData.bag (bagAdd
                        (v2BagOfOptPtr lhF)
                          (bagAdd (v2BagOfOptPtr curF) (bagAdd (v2BagOfOptPtr shF) (bagAdd
                            (v2CtOwnedBag parF npF rnm 0#64 0#64 lvls ngPfx) rest))))))) HS HS2 :=
                        lkHeapLeOn_reach_trans
                          (hleS1.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte,
                            bagEmpty] at hq ⊢; omega) hp)
                          (hleS12.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte,
                            bagEmpty] at hq ⊢; omega) hp)
                      have hrlL2 : LiveLevelIn HS2 rl uR :=
                        liveLevelIn_mono_on hleS12 v2Step
                          (TwoZoneReach.root (by
                            simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                            rw [ite_eq_right hrlNe]; simp only [bagSingle, ↓reduceIte]; omega))
                          (liveLevelIn_mono_on hleS1 v2Step
                            (TwoZoneReach.step (TwoZoneReach.root (by
                              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hseZ];
                              simp only [bagSingle, ↓reduceIte]; omega)) hedRl) hrlL)
                      have hmS2_rl : (cell64 (st + 112#64) 0#64 ⋆
                          (LkTwoZoneExtInv rt HS2 LkPersistMap.empty extS ⋆ cell64 st rt ⋆
                            cell64 (st + 8#64) pool ⋆
                           cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teS ⋆
                           sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
                             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                           cell64 (st + 48#64) npF ⋆ cell64 (st + 64#64) indName ⋆
                             cell64 (st + 104#64) 0#64 ⋆
                           sfNameGenMem (st + 192#64) ngPfx ngF ⋆ cell64 (st + 216#64) 0#64 ⋆
                           array64 (st + 272#64) parF ⋆ array64 (st + 2096#64) ta ⋆
                             cell64 (st + 40#64) lparams ⋆
                           cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆
                             cell64 (st + 128#64) rnm ⋆
                           cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) npF ⋆ F ⋆
                           tdS.mem (HS2, extS) stRaw rt pool envRaw ⋆ envData.mem (HS2,
                             extS) envRaw)) mS2 := by
                        have hm := hTcS2.2.2.2.2.2.2.2.2.2.2.2;
                          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                          v2CtExtraMem at hm; fperm hm
                      sym => fsteps; ftactic =>
                        rename_i mS3 hmS3
                        have hTcS3 := v2_ct_tcPre_upd (ic2 := 0#64) (ng2 := ngF) (ni2 :=
                          0#64) (lv2 := lvls) (rl2 := rl) (rn2 := rnm) (e2 := teS) (nz2 :=
                          isNz0) (np2 := npF) rfl hTcS2
                          (by
                            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem;
                            fperm hmS3)
                        clear hmS3
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_ct2_level_unary_step hNz hTcS3 hrlL2
                          (TwoZoneReach.root (by
                            simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                            rw [ite_eq_right hrlNe]; simp only [bagSingle, ↓reduceIte]; omega))
                          fun nz mS4 hnz hTcS4 => ?_
                        have hleSS2_k : LkHeapLeOn (HeapReach HS (rcSupp Rkeep)) HS HS2 :=
                          hleSS2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp
                        have hParS2 : ParInv HS2 :=
                          hParMono hleSS2 hTcS.2.2.2.2.2.2.2.1
                            (fun q => by simp only [bagAdd]; omega)
                            (fun q => by simp only [bagAdd]; omega)
                            (fun q => by simp only [v2CtOwnedBag, bagAdd]; omega) hParS
                        have hrnmS2 := liveNameIn_mono_on hleSS2 v2Step
                          (TwoZoneReach.root (by
                            simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                            rw [ite_eq_right hrnm0]; simp only [bagSingle, ↓reduceIte];
                            omega)) hrnmS
                        have hlvlsS2 := liveLevelsIn_mono_on hleSS2 v2Step
                          (TwoZoneReach.root (by
                            simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                            rw [ite_eq_right hLv0]; simp only [bagSingle, ↓reduceIte];
                            omega)) hlvlsS
                        by_cases hnz2 : nz = 2#32
                        · subst hnz2; sym => fsteps; ftactic =>
                            exact ⟨rl, teS, isNz0, HS2, extS, tdS, (fun h => by
                              cases h), hParS2, hrnmS2, hlvlsS2,
                              v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhF) (ln2 := lnF) (e2 :=
                                teS) (ic2 := 0#64) (ng2 := ngF) (ni2 := 0#64)
                                (lv2 := lvls) (rl2 := rl) (rn2 := rnm) (nz2 := isNz0) (np2 :=
                                  npF) rfl hPres0S)
                                ⟨lkDecodePreservesOn_of_heapLeOn hleSS2_k (fun _ _ _ h => h),
                                  hleSS2_k⟩, hTcS4⟩
                        · have hmS4_nz : (cell (t := i32) (st + 136#64) isNz0 ⋆
                              (LkTwoZoneExtInv rt HS2 LkPersistMap.empty extS ⋆ cell64 st rt ⋆
                                cell64 (st + 8#64) pool ⋆
                               cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teS ⋆
                               sfLocalCtxMem (st + 168#64) lhF lnF pool ⋆
                                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                               cell64 (st + 48#64) npF ⋆ cell64 (st + 64#64) indName ⋆
                                 cell64 (st + 104#64) 0#64 ⋆
                               sfNameGenMem (st + 192#64) ngPfx ngF ⋆ cell64 (st + 216#64) 0#64 ⋆
                               array64 (st + 272#64) parF ⋆ array64 (st + 2096#64) ta ⋆
                                 cell64 (st + 40#64) lparams ⋆
                               cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆
                                 cell64 (st + 112#64) rl ⋆
                               cell64 (st + 128#64) rnm ⋆ cell64 (st + 208#64) npF ⋆ F ⋆
                               tdS.mem (HS2, extS) stRaw rt pool envRaw ⋆ envData.mem (HS2,
                                 extS) envRaw)) mS4 := by
                            have hm := hTcS4.2.2.2.2.2.2.2.2.2.2.2;
                              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                              v2CtExtraMem at hm; fperm hm
                          sym => fsteps; ftactic =>
                            rename_i mS5 hmS5
                            exact ⟨rl, teS, nz, HS2, extS, tdS, fun _ => ⟨rfl, hrlNe, uR, hrlL2⟩,
                              hParS2, hrnmS2, hlvlsS2,
                              v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhF) (ln2 := lnF) (e2 :=
                                teS) (ic2 := 0#64) (ng2 := ngF) (ni2 := 0#64)
                                (lv2 := lvls) (rl2 := rl) (rn2 := rnm) (nz2 := nz) (np2 :=
                                  npF) rfl hPres0S)
                                ⟨lkDecodePreservesOn_of_heapLeOn hleSS2_k (fun _ _ _ h => h),
                                  hleSS2_k⟩,
                              v2_ct_tcPre_upd (ic2 := 0#64) (ng2 := ngF) (ni2 := 0#64) (lv2 :=
                                lvls) (rl2 := rl) (rn2 := rnm) (e2 := teS) (nz2 := nz) (np2 :=
                                npF) rfl hTcS4
                                (by
                                  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                    v2CtExtraMem; fperm hmS5)⟩
          · sym => fsteps; ftactic =>
              exact ⟨0#64, teF, isNz0, HF, extF, tdF, fun h => absurd h hrc1, hParInvF, hrnmF,
                hlvlsF, hPres0F, hTcF⟩)
    fun Ja hJa => by
      obtain ⟨_, hmF_np⟩ := (v2_ct2_frame_cells hTcF).2.1
      by_cases hrc0 : rcF = 0#32
      · subst hrc0
        by_cases hieq : iF = nparams
        · subst hieq; sym => fsteps; ftactic => exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
        · sym => fsteps; ftactic => exact ⟨rfl, fun h => by cases h⟩
      · sym => fsteps; ftactic => exact ⟨rfl, fun h => absurd h hrc0⟩


private theorem v2_ct_loop_param_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 rnm lvls
      cur0 cur i nidx sh sn lhI lnI ngI : BitVec 64}
    {isNz0 hs teI : BitVec 32} {parI ta : List (BitVec 64)}
    {H0 HI : LkHeapMap} {ext0 extI : AllocMap}
    {envData : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
    {lctxNI savedNI : List (BitVec 64)}
    {lps : List LkName} {rnmV pfxNm : LkName} {unI : LkName} {domI bodyI : LkExpr}
    {biI : LkBinderInfo} {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i64, i32, i32]}
    {L : Cont [i64, i64, i64, i64, i64, i32]} {Js : Cont [i64, i64, i64, i64, i64, i32,
      i32]} {mI : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hNgBud : ngIdx0.toNat + 32 ≤
      0xFFFFFFFF)
    (hPfxNe0 : ngPfx ≠ 0#64) (hrnm0 : rnm ≠ 0#64) (hLv0 : lvls ≠ 0#64)
    (hpfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hpLI : parI.length = 16) (hiLe : i.toNat ≤ nparams.toNat) (hniLe : nidx.toNat ≤ 16)
    (hngLe : ngI.toNat ≤ ngIdx0.toNat + i.toNat + nidx.toNat)
    (hilt : i.toNat < nparams.toNat)
    (hcurNe : cur ≠ 0#64) (hcurE : LiveExprIn HI cur (.forallE unI domI bodyI biI))
    (hParI : (hs = 0#32 ∧ sh = 0#64 ∧
      ∀ k (_hk : k < i.toNat) (hkl : k < parI.length),
        ∃ fid, LiveExprIn HI (parI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI lctxNI fid) ∨
     (hs = 1#32 ∧ i = nparams ∧ LiveLctxChainMemSafe HI savedNI sh ∧
      ∀ k (_hk : k < nparams.toNat) (hkl : k < parI.length),
        ∃ fid, LiveExprIn HI (parI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI savedNI fid))
    (hrnmI : LiveNameIn HI rnm rnmV) (hlvlsI : LiveLevelsIn HI lvls (lps.map LkLevel.param))
    (hPres0I : LkDecodePreservesReach (H0, ext0) (HI, extI)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhI lnI teI
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) mX → q ∈ mX))
    (hTcI : v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI envData tdI lctxNI
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2CtOwnedBag parI i rnm 0#64 0#64 lvls ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F)) mI)
    (hJ1 : ∀ v m, v2CtLoopExitPost st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
      ngIdx0 rnm lvls isNz0 ta H0 ext0 envData lps rnmV rest F v m → J1 v m)
    (hJs : ∀ v m, (∃ curNE lhN lnN ngN teN parN HN extN tdN lctxNN savedNN,
      v.2.1.toNat + v.2.2.1.toNat > i.toNat + nidx.toNat ∧
      v2CtLoopInv st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 rnm lvls
        isNz0 ta H0 ext0 envData lps rnmV rest F
        (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1,
         curNE, lhN, lnN, ngN, teN, parN, HN, extN, tdN, lctxNN, savedNN) m) → Js v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CtLoopParamExpr st rt cur0 cur i nidx sh sn hs J1 L Js) mI := by
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  rcases hParI.resolve_right (fun ⟨_, hEq, _⟩ => by rw [hEq] at hilt; omega) with ⟨rfl, rfl, hPar0⟩
  have hpfxI := liveNameIn_mono_on hPres0I.2 v2Step
    (TwoZoneReach.root (by
      simp only [bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hPfxNe0];
      simp only [bagSingle, ↓reduceIte]; omega)) hpfx0
  have hTcI_mk := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix i.toNat parI) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      rest)))))
    (fun q => by simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcI
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_st_mk_local_step hMkLoc hNgNe (by omega) hpfxI hcurE
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
      simp only [bagSingle, ↓reduceIte]; omega))
    hTcI_mk fun pfv HM lhM lnM ngM lctxNM mM hleIM hngM hpfv0 hpfvOk hTcM => ?_
  have hleIM_full : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd tdI.bag (bagAdd envData.bag (bagAdd
    (v2BagOfOptPtr lhI)
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2CtOwnedBag parI i rnm 0#64
        0#64 lvls ngPfx) rest)))))))) HI HM :=
    hleIM.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte,
      bagEmpty] at hq ⊢; omega) hp
  have hleIM_k : LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI HM := hleIM_full.anti fun p hp =>
    heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp
  have hngMLe : ngM.toNat ≤ ngIdx0.toNat + (i.toNat + 1) + nidx.toNat := by
    rcases hngM with rfl | rfl
    · omega
    · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
        omega)]; omega
  have hrnmM := liveNameIn_mono_on hleIM_full v2Step
    (TwoZoneReach.root (by
      simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0];
      simp only [bagSingle, ↓reduceIte]; omega)) hrnmI
  have hlvlsM := liveLevelsIn_mono_on hleIM_full v2Step
    (TwoZoneReach.root (by
      simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
      simp only [bagSingle, ↓reduceIte]; omega)) hlvlsI
  by_cases hPfv0 : pfv = 0#64
  · subst hPfv0
    obtain ⟨rfl, rfl⟩ := hpfv0 rfl
    sym => fsteps; ftactic =>
      exact ⟨lhM, lnM, ngM, i, teI, parI, HM, extI, tdI, lctxNM, savedNI, hpLI, hiLe, hiLe,
        hniLe, by omega,
        (fun h => by cases h), Or.inl ⟨rfl, rfl, v2_ct2_params_mono hleIM_full
          hTcI.2.2.2.2.2.2.2.1 (fun q => by simp only [bagAdd]; omega) (fun q => by
          simp only [v2CtOwnedBag, bagAdd]; omega) hPar0⟩,
        hrnmM, hlvlsM,
        v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhM) (ln2 := lnM) (e2 := teI) (ic2 :=
          0#64) (ng2 := ngM) (ni2 := 0#64)
          (lv2 := lvls) (rl2 := 0#64) (rn2 := rnm) (nz2 := isNz0) (np2 := i) rfl hPres0I)
          ⟨lkDecodePreservesOn_of_heapLeOn hleIM_k (fun _ _ _ h => h), hleIM_k⟩,
        v2_pos_tcPre_rebag (fun q => by
          simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcM⟩
  · obtain ⟨fidP, hpfvE, hEqN, hfidMem⟩ := hpfvOk hPfv0
    have hParM_old := v2_ct2_params_mono hleIM_full hTcI.2.2.2.2.2.2.2.1 (fun q => by
      simp only [bagAdd]; omega) (fun q => by simp only [v2CtOwnedBag, bagAdd]; omega) hPar0
    have hIdxDiv : (i * 8#64).toNat / 8 = i.toNat := by
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by
        omega)]; omega
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmM_st : (array64 (st + 272#64) parI ⋆ cell64 (st + 208#64) i ⋆
        (LkTwoZoneExtInv rt HM LkPersistMap.empty extI ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
         cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teI ⋆
         sfLocalCtxMem (st + 168#64) lhM lnM pool ⋆ sfCtxMem (st +
           4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
         sfNameGenMem (st + 192#64) ngPfx ngM ⋆ cell64 (st + 216#64) 0#64 ⋆
         array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
         cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
         cell (t := i32) (st + 136#64) isNz0 ⋆ F ⋆
         tdI.mem (HM, extI) stRaw rt pool envRaw ⋆ envData.mem (HM, extI) envRaw)) mM := by
      have hm := hTcM.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
        v2CtExtraMem at hm; fperm hm
    have hcurEM : LiveExprIn HM cur (.forallE unI domI bodyI biI) :=
      liveExprIn_mono_on hleIM_full v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
          simp only [bagSingle, ↓reduceIte]; omega)) hcurE
    obtain ⟨bPM, hbLM, hedBM, hGetBM⟩ := v2_pos_forall_body_get (rt := rt) hcurEM
    sym => fsteps; ftactic =>
      rename_i _ pk hpk _ _ mM1 hmM1
      rw [hIdxDiv] at hpk; subst hpk
      let parM := parI.set i.toNat pfv
      have hpLM : parM.length = 16 := by simp [parM, hpLI]
      have hParM : ∀ k (_hk : k < (i + 1#64).toNat) (hkl : k < parM.length),
          ∃ fid, LiveExprIn HM (parM[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HM lctxNM fid := by
        intro k hk hkl
        by_cases hke : k = i.toNat
        · subst hke; simp only [parM, List.getElem_set_self]; exact ⟨fidP, hpfvE, hfidMem⟩
        · rw [List.getElem_set_ne (by omega)]
          obtain ⟨fid, hf, p, dp, np, hpIn, hc, hent⟩ := hParM_old k (by omega) (by omega)
          exact ⟨fid, hf, p, dp, np, by rw [hEqN]; exact List.mem_cons_of_mem _ hpIn, hc, hent⟩
      have hTcM1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr
        0#64)
        (bagAdd (v2CtOwnedBag parM (i + 1#64) rnm 0#64 0#64 lvls ngPfx) rest)))
        (fun q => by
          have hSet := v2_bagOfArrPrefix_set_append (n := i.toNat) (arr := parI) (x := pfv) (by
            omega) q
          simp only [parM, hi1, v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte,
            bagEmpty] at hSet ⊢; omega)
        (v2_ct_tcPre_upd (par2 := parM) (ic2 := 0#64) (ng2 := ngM) (ni2 := 0#64) (lv2 :=
          lvls) (rl2 := 0#64) (rn2 := rnm) (e2 := teI) (nz2 := isNz0) (np2 := i + 1#64) (by
          omega) hTcM
          (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmM1))
      have hLhM1 : LkLiveHeapInv rt HM mM1 :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTcM1.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt HM LkPersistMap.empty extI ⋆ _) mM1)
            hTcM1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetBM mM1 hLhM1 _ _ ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_pos_inst1_step hInst hbLM
          (TwoZoneReach.step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
            simp only [bagSingle, ↓reduceIte]; omega)) hedBM)
          hpfvE (TwoZoneReach.root (by
            have h1 := v2_ct2_par_in_bag (n := (i + 1#64).toNat) (xs := parM) (j := i.toNat) (by
              omega) (by omega) (by simp [parM, hPfv0])
            rw [show parM[i.toNat]'(by omega) = pfv from by simp [parM]] at h1
            simp only [rcSupp, v2CtOwnedBag, bagAdd]; omega))
          hTcM1 fun inst HN mN hleMN hinstE hTcN => ?_
        have hTcN_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr
          inst) (bagAdd (v2BagOfOptPtr 0#64)
          (bagAdd (v2CtOwnedBag parM (i + 1#64) rnm 0#64 0#64 lvls ngPfx) rest))))
          (fun q => by simp only [bagAdd]; omega) hTcN
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hcurNe hTcN_s fun _ HN1 mN1 hleNN1 hTcN1 => ?_
          have hleMN1 : LkHeapLeOn (HeapReach HM (rcSupp (bagAdd tdI.bag (bagAdd envData.bag (bagAdd
            (v2BagOfOptPtr lhM)
              (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2CtOwnedBag parM (i +
                1#64) rnm 0#64 0#64 lvls ngPfx) rest))))))) HM HN1 :=
            lkHeapLeOn_reach_trans (hleMN.anti fun _ _ => trivial)
              (hleNN1.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          have hleIN1_k : LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI HN1 :=
            lkHeapLeOn_reach_trans hleIM_k (hleMN1.anti fun p hp =>
              heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp)
          have hPres0N1 : LkDecodePreservesReach (H0, ext0) (HN1, extI) Rkeep
              (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
                ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhM lnM teI
                  (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngM 0#64 parM ta
                    (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 (i + 1#64) F)) mX →
                      q ∈ mX) :=
            v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhM) (ln2 := lnM) (e2 := teI) (ic2 :=
              0#64) (ng2 := ngM) (ni2 := 0#64)
              (par2 := parM) (lv2 := lvls) (rl2 := 0#64) (rn2 := rnm) (nz2 := isNz0) (np2 :=
                i + 1#64) (by omega) hPres0I)
              ⟨lkDecodePreservesOn_of_heapLeOn hleIN1_k (fun _ _ _ h => h), hleIN1_k⟩
          have hParN1 := v2_ct2_params_mono hleMN1 hTcM1.2.2.2.2.2.2.2.1 (fun q => by
            simp only [bagAdd]; omega) (fun q => by simp only [v2CtOwnedBag, bagAdd]; omega) hParM
          have hrnmN1 := liveNameIn_mono_on hleMN1 v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0];
              simp only [bagSingle, ↓reduceIte]; omega)) hrnmM
          have hlvlsN1 := liveLevelsIn_mono_on hleMN1 v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
              simp only [bagSingle, ↓reduceIte]; omega)) hlvlsM
          by_cases hInst0 : inst = 0#64
          · subst hInst0; sym => fsteps; ftactic =>
              exact ⟨lhM, lnM, ngM, i + 1#64, teI, parM, HN1, extI, tdI, lctxNM, savedNI, hpLM,
                hiLe, by omega, hniLe, by omega,
                (fun h => by cases h), Or.inl ⟨rfl, rfl, hParN1⟩, hrnmN1, hlvlsN1, hPres0N1, hTcN1⟩
          · have hinstE1 : LiveExprIn HN1 inst (bodyI.instantiatePure 0 [.fvar fidP] false) :=
              liveExprIn_mono_on hleNN1 v2Step
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hInst0];
                  simp only [bagSingle, ↓reduceIte]; omega)) (hinstE hInst0)
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_pos_whnf_step hWhnf hTcN1 hinstE1
                (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hInst0];
                  simp only [bagSingle, ↓reduceIte]; omega))
                fun curN teW HW extW tdW mW hPresNW hcurN0 hcurNOk hTcW => ?_
              have hTcW_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst) (bagAdd
                (v2BagOfOptPtr curN) (bagAdd (v2BagOfOptPtr 0#64)
                (bagAdd (v2CtOwnedBag parM (i + 1#64) rnm 0#64 0#64 lvls ngPfx) rest))))
                (fun q => by simp only [bagAdd]; omega) hTcW
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_dec_extra_step hDec hInst0 hTcW_s fun _ HD2 mD2 hleWD2 hTcD2 => ?_
                have hleN1D2 : LkHeapLeOn (HeapReach HN1 (rcSupp (bagAdd envData.bag (bagAdd
                  (v2BagOfOptPtr lhM)
                    (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2CtOwnedBag parM (i +
                      1#64) rnm 0#64 0#64 lvls ngPfx) rest)))))) HN1 HD2 :=
                  lkHeapLeOn_reach_trans
                    (hPresNW.2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    (hleWD2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                have hPres0D2 : LkDecodePreservesReach (H0, ext0) (HD2, extW) Rkeep
                    (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
                      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhM lnM teW
                        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngM 0#64 parM ta
                          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 (i + 1#64) F)) mX →
                            q ∈ mX) :=
                  v2_pos_pres_trans
                    (v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhM) (ln2 := lnM) (e2 := teW) (ic2 :=
                      0#64) (ng2 := ngM) (ni2 := 0#64)
                      (par2 := parM) (lv2 := lvls) (rl2 := 0#64) (rn2 := rnm) (nz2 := isNz0) (np2 :=
                        i + 1#64) (by omega) hPres0N1)
                      ⟨hPresNW.1.mono (fun q hq => by
                        simp only [Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) (fun _ h => h),
                       hPresNW.2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                         simp only [Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp⟩)
                    ⟨lkDecodePreservesOn_of_heapLeOn (hleWD2.anti fun p hp =>
                      heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢;
                        omega) hp) (fun _ _ _ h => h),
                     hleWD2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                       simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp⟩
                have hParD2 := v2_ct2_params_mono hleN1D2 hTcN1.2.2.2.2.2.2.2.1 (fun
                  q => by simp only [bagAdd]; omega) (fun q => by
                  simp only [v2CtOwnedBag, bagAdd]; omega) hParN1
                have hrnmD2 := liveNameIn_mono_on hleN1D2 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                    rw [ite_eq_right hrnm0]; simp only [bagSingle, ↓reduceIte]; omega)) hrnmN1
                have hlvlsD2 := liveLevelsIn_mono_on hleN1D2 v2Step
                  (TwoZoneReach.root (by
                    simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
                    simp only [bagSingle, ↓reduceIte]; omega)) hlvlsN1
                by_cases hCN0 : curN = 0#64
                · subst hCN0
                  have hmD2_te : (cell (t := i32) (st + 164#64) teW ⋆
                    (LkTwoZoneExtInv rt HD2 LkPersistMap.empty extW ⋆
                      cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                        sfLocalCtxMem (st + 168#64) lhM lnM pool ⋆
                      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                      v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngM 0#64 parM ta
                        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 (i + 1#64) F) ⋆
                      tdW.mem (HD2, extW) stRaw rt pool envRaw ⋆ envData.mem (HD2,
                        extW) envRaw)) mD2 := by
                    have hm := hTcD2.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem
                      v2IndTcOuterMem at hm; fperm hm
                  sym => fsteps; ftactic =>
                    exact ⟨lhM, lnM, ngM, i + 1#64, teW, parM, HD2, extW, tdW, lctxNM, savedNI,
                      hpLM, hiLe, by omega, hniLe, by omega,
                      fun h => absurd h (hcurN0 rfl), Or.inl ⟨rfl, rfl, hParD2⟩, hrnmD2, hlvlsD2,
                        hPres0D2, hTcD2⟩
                · obtain ⟨_, curNE, hcurNEW⟩ := hcurNOk hCN0
                  have hcurNED2 := liveExprIn_mono_on hleWD2 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCN0];
                      simp only [bagSingle, ↓reduceIte]; omega)) hcurNEW
                  sym => fsteps; ftactic =>
                    exact ⟨curNE, lhM, lnM, ngM, teW, parM, HD2, extW, tdW, lctxNM, savedNI,
                      by have hi1' : (i + 1).toNat = i.toNat + 1 := hi1; rw [hi1']; omega,
                      hpLM, by have hi1' : (i + 1).toNat = i.toNat + 1 := hi1; rw [hi1']; omega,
                        hniLe,
                      by have hi1' : (i + 1).toNat = i.toNat + 1 := hi1; rw [hi1']; omega,
                      hCN0, hcurNED2, Or.inl ⟨rfl, rfl, hParD2⟩, hrnmD2, hlvlsD2, hPres0D2, hTcD2⟩


private theorem v2_ct_loop_idx_wp {Γ : Env} {Q : Post [i32]}
  {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 rnm lvls
    cur0 cur nidx sh sn lhI lnI ngI : BitVec 64}
  {isNz0 hs teI : BitVec 32} {parI ta : List (BitVec 64)}
  {H0 HI : LkHeapMap} {ext0 extI : AllocMap}
  {envData : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
  {lctxNI savedNI : List (BitVec 64)}
  {lps : List LkName} {rnmV pfxNm : LkName} {unI : LkName} {domI bodyI : LkExpr}
  {biI : LkBinderInfo} {rest : Bag} {F : Mem 64 → Prop}
  {J1 : Cont [i64, i64, i64, i64, i64, i32, i32]}
    {L : Cont [i64, i64, i64, i64, i64, i32]} {Js : Cont [i64, i64, i64, i64, i64, i32,
      i32]} {mI : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hNgBud : ngIdx0.toNat + 32 ≤
      0xFFFFFFFF)
    (hPfxNe0 : ngPfx ≠ 0#64) (hrnm0 : rnm ≠ 0#64) (hLv0 : lvls ≠ 0#64)
    (hpfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hpLI : parI.length = 16) (hniLe : nidx.toNat ≤ 16)
    (hngLe : ngI.toNat ≤ ngIdx0.toNat + nparams.toNat + nidx.toNat)
    (hcurNe : cur ≠ 0#64) (hcurE : LiveExprIn HI cur (.forallE unI domI bodyI biI))
    (hParI : (hs = 0#32 ∧ sh = 0#64 ∧
      ∀ k (_hk : k < nparams.toNat) (hkl : k < parI.length),
        ∃ fid, LiveExprIn HI (parI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI lctxNI fid) ∨
     (hs = 1#32 ∧ nparams = nparams ∧ LiveLctxChainMemSafe HI savedNI sh ∧
      ∀ k (_hk : k < nparams.toNat) (hkl : k < parI.length),
        ∃ fid, LiveExprIn HI (parI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HI savedNI fid))
    (hrnmI : LiveNameIn HI rnm rnmV) (hlvlsI : LiveLevelsIn HI lvls (lps.map LkLevel.param))
    (hPres0I : LkDecodePreservesReach (H0, ext0) (HI, extI)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhI lnI teI
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F)) mX → q ∈ mX))
    (hTcI : v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI envData tdI lctxNI
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh)
        (bagAdd (v2CtOwnedBag parI nparams rnm 0#64 0#64 lvls ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F)) mI)
    (hJ1 : ∀ v m, v2CtLoopExitPost st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
      ngIdx0 rnm lvls isNz0 ta H0 ext0 envData lps rnmV rest F v m → J1 v m)
    (hJs : ∀ v m, (∃ curNE lhN lnN ngN teN parN HN extN tdN lctxNN savedNN,
      v.2.1.toNat + v.2.2.1.toNat > nparams.toNat + nidx.toNat ∧
      v2CtLoopInv st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 rnm lvls
        isNz0 ta H0 ext0 envData lps rnmV rest F
        (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1,
         curNE, lhN, lnN, ngN, teN, parN, HN, extN, tdN, lctxNN, savedNN) m) → Js v m) :
    wp Γ Q (fun _ _ _ _ => False)
      (v2CtLoopIdxExpr st rt cur0 cur nparams nidx sh sn hs J1 L Js) mI := by
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)
  conv => arg 4; whnf
  refine wp_join_group (ts := [i64, i64, i32])
    (fun (shS, snS, hsS, _) mS =>
      ∃ (HS : LkHeapMap) (savedNS : List (BitVec 64)),
        hsS = 1#32 ∧ LiveExprIn HS cur (.forallE unI domI bodyI biI) ∧
        LiveLctxChainMemSafe HS savedNS shS ∧
        (∀ k (_hk : k < nparams.toNat) (hkl : k < parI.length), ∃ fid,
          LiveExprIn HS (parI[k]'hkl) (.fvar fid) ∧ v2FvarInLctx HS savedNS fid) ∧
        LiveNameIn HS rnm rnmV ∧ LiveLevelsIn HS lvls (lps.map LkLevel.param) ∧
        LkDecodePreservesReach (H0, ext0) (HS, extI) Rkeep
          (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
            ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhI lnI teI
              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
                (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F)) mX → q ∈ mX) ∧
        v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HS extI envData tdI lctxNI
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr shS)
            (bagAdd (v2CtOwnedBag parI nparams rnm 0#64 0#64 lvls ngPfx) rest)))
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F)) mS)
    (fun _Js (shS, snS, hsS, _) mS ⟨HS, savedNS, hhsS, hcurES, hSavedS, hParS, hrnmS, hlvlsS,
      hPres0S, hTcS⟩ => by
      subst hhsS
      by_cases hniLt : nidx.toNat < 16
      · have hniUlt : nidx.ult 16#64 = true := by simpa [BitVec.ult] using hniLt
        have hni1 : (nidx + 1#64).toNat = nidx.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
            omega)]
        have hpfxS := liveNameIn_mono_on hPres0S.2 v2Step
          (TwoZoneReach.root (by
            simp only [Rkeep, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hPfxNe0];
            simp only [bagSingle, ↓reduceIte]; omega)) hpfx0
        have hTcS_mk := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd
          (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr shS)
          (bagAdd (v2BagOfArrPrefix nparams.toNat parI) (bagAdd (v2BagOfOptPtr rnm) (bagAdd
            (v2BagOfOptPtr lvls) rest))))))
          (fun q => by
            simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcS
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_st_mk_local_step hMkLoc hNgNe (by omega) hpfxS hcurES
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
              simp only [bagSingle, ↓reduceIte]; omega))
            hTcS_mk fun lfv HM lhM lnM ngM lctxNM mM hleSM hngM _ hlfvOk hTcM => ?_
          have hleSM_full : LkHeapLeOn (HeapReach HS (rcSupp (bagAdd tdI.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lhI)
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr shS) (bagAdd (v2CtOwnedBag parI
                nparams rnm 0#64 0#64 lvls ngPfx) rest)))))))) HS HM :=
            hleSM.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte,
              bagEmpty] at hq ⊢; omega) hp
          have hleSM_k : LkHeapLeOn (HeapReach HS (rcSupp Rkeep)) HS HM :=
            hleSM_full.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp
          have hngMLe : ngM.toNat ≤ ngIdx0.toNat + nparams.toNat + (nidx.toNat + 1) := by
            rcases hngM with rfl | rfl
            · omega
            · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by
                omega)]; omega
          have hSavedM := v2_ct_lctx_mono_bag hleSM_full (fun q => by
            simp only [bagAdd]; omega) hSavedS
          have hParM := v2_ct2_params_mono hleSM_full hSavedS (fun q => by
            simp only [bagAdd]; omega) (fun q => by simp only [v2CtOwnedBag, bagAdd]; omega) hParS
          have hrnmM := liveNameIn_mono_on hleSM_full v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0];
              simp only [bagSingle, ↓reduceIte]; omega)) hrnmS
          have hlvlsM := liveLevelsIn_mono_on hleSM_full v2Step
            (TwoZoneReach.root (by
              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
              simp only [bagSingle, ↓reduceIte]; omega)) hlvlsS
          by_cases hLfv0 : lfv = 0#64
          · subst hLfv0; sym => fsteps; ftactic =>
              exact ⟨lhM, lnM, ngM, nparams, teI, parI, HM, extI, tdI, lctxNM, savedNS, hpLI,
                Nat.le_refl _, Nat.le_refl _, hniLe, by omega,
                (fun h => by cases h), Or.inr ⟨rfl, rfl, rfl, hSavedM, hParM⟩, hrnmM, hlvlsM,
                v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhM) (ln2 := lnM) (e2 := teI) (ic2 :=
                  0#64) (ng2 := ngM) (ni2 := 0#64)
                  (lv2 := lvls) (rl2 := 0#64) (rn2 := rnm) (nz2 := isNz0) (np2 :=
                    nparams) rfl hPres0S)
                  ⟨lkDecodePreservesOn_of_heapLeOn hleSM_k (fun _ _ _ h => h), hleSM_k⟩,
                v2_pos_tcPre_rebag (fun q => by
                  simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty];
                  omega) hTcM⟩
          · obtain ⟨fidL, hlfvE, _, _⟩ := hlfvOk hLfv0
            have hcurEM := liveExprIn_mono_on hleSM_full v2Step
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
                simp only [bagSingle, ↓reduceIte]; omega)) hcurES
            obtain ⟨bPM, hbLM, hedBM, hGetBM⟩ := v2_pos_forall_body_get (rt := rt) hcurEM
            have hLhM : LkLiveHeapInv rt HM mM :=
              lkTwoZoneExt_to_liveHeapInv (by have hm := hTcM.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                (LkTwoZoneExtInv rt HM LkPersistMap.empty extI ⋆
                  _) mM) hTcM.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine hGetBM mM hLhM _ _ ?_
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_pos_inst1_step hInst hbLM
                  (TwoZoneReach.step (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
                    simp only [bagSingle, ↓reduceIte]; omega)) hedBM)
                  hlfvE (TwoZoneReach.root (by
                    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLfv0];
                    simp only [bagSingle, ↓reduceIte]; omega))
                  hTcM fun inst HN mN hleMN hinstE hTcN => ?_
                have hTcN_s := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr lfv) (bagAdd
                  (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst)
                  (bagAdd (v2BagOfOptPtr shS) (bagAdd (v2CtOwnedBag parI nparams rnm 0#64 0#64 lvls
                    ngPfx) rest)))))
                  (fun q => by
                    simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty];
                    omega) hTcN
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine v2_pos_dec_extra_step hDec hLfv0 hTcN_s fun _ HN1 mN1 hleNN1 hTcN1 => ?_
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine v2_pos_dec_extra_step hDec hcurNe hTcN1 fun _ HN2 mN2 hleN12 hTcN2 => ?_
                    have hleMN2 : LkHeapLeOn (HeapReach HM (rcSupp (bagAdd tdI.bag (bagAdd
                      envData.bag (bagAdd (v2BagOfOptPtr lhM)
                        (bagAdd (v2BagOfOptPtr shS) (bagAdd (v2CtOwnedBag parI nparams rnm 0#64 0#64
                          lvls ngPfx) rest))))))) HM HN2 :=
                      lkHeapLeOn_reach_trans (hleMN.anti fun _ _ => trivial)
                        (lkHeapLeOn_reach_trans
                          (hleNN1.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                          (hleN12.anti fun p hp => heapReach_mono_roots (fun q hq => by
                            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                    have hleSN2_k : LkHeapLeOn (HeapReach HS (rcSupp Rkeep)) HS HN2 :=
                      lkHeapLeOn_reach_trans hleSM_k (hleMN2.anti fun p hp =>
                      heapReach_mono_roots (fun q hq => by
                        simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp)
                    have hPres0N2 : LkDecodePreservesReach (H0, ext0) (HN2, extI) Rkeep
                        (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
                          ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhM lnM teI
                            (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngM 0#64 parI ta
                              (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F)) mX →
                                q ∈ mX) :=
                      v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhM) (ln2 := lnM) (e2 :=
                        teI) (ic2 := 0#64) (ng2 := ngM) (ni2 := 0#64)
                        (lv2 := lvls) (rl2 := 0#64) (rn2 := rnm) (nz2 := isNz0) (np2 :=
                          nparams) rfl hPres0S)
                        ⟨lkDecodePreservesOn_of_heapLeOn hleSN2_k (fun _ _ _ h => h), hleSN2_k⟩
                    have hSavedN2 := v2_ct_lctx_mono_bag hleMN2 (fun q => by
                      simp only [bagAdd]; omega) hSavedM
                    have hParN2 := v2_ct2_params_mono hleMN2 hSavedM (fun q => by
                      simp only [bagAdd]; omega) (fun q => by
                        simp only [v2CtOwnedBag, bagAdd]; omega) hParM
                    have hrnmN2 := liveNameIn_mono_on hleMN2 v2Step
                      (TwoZoneReach.root (by
                        simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                        rw [ite_eq_right hrnm0]; simp only [bagSingle, ↓reduceIte]; omega)) hrnmM
                    have hlvlsN2 := liveLevelsIn_mono_on hleMN2 v2Step
                      (TwoZoneReach.root (by
                        simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                        rw [ite_eq_right hLv0]; simp only [bagSingle, ↓reduceIte]; omega)) hlvlsM
                    by_cases hInst0 : inst = 0#64
                    · subst hInst0; sym => fsteps; ftactic =>
                        exact ⟨lhM, lnM, ngM, nparams, teI, parI, HN2, extI, tdI, lctxNM, savedNS,
                          hpLI, Nat.le_refl _, Nat.le_refl _, hniLe, by omega,
                          (fun h => by cases h), Or.inr ⟨rfl, rfl, rfl, hSavedN2, hParN2⟩, hrnmN2,
                            hlvlsN2, hPres0N2, hTcN2⟩
                    · have hinstE2 : LiveExprIn HN2 inst (bodyI.instantiatePure 0 [.fvar fidL]
                        false) :=
                        liveExprIn_mono_on (lkHeapLeOn_reach_trans (hleNN1.anti fun p hp =>
                          heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hleN12)
                          v2Step
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hInst0];
                            simp only [bagSingle, ↓reduceIte]; omega)) (hinstE hInst0)
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine v2_pos_whnf_step hWhnf hTcN2 hinstE2
                          (TwoZoneReach.root (by
                            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hInst0];
                            simp only [bagSingle, ↓reduceIte]; omega))
                          fun curN teW HW extW tdW mW hPresNW hcurN0 hcurNOk hTcW => ?_
                        have hTcW_s := v2_pos_tcPre_rebag (R2 :=
                          bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr curN) (bagAdd
                          (v2BagOfOptPtr shS)
                          (bagAdd (v2CtOwnedBag parI nparams rnm 0#64 0#64 lvls ngPfx) rest))))
                          (fun q => by simp only [bagAdd]; omega) hTcW
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine v2_pos_dec_extra_step hDec hInst0 hTcW_s fun _ HD2 mD2 hleWD2
                            hTcD2 => ?_
                          have hleN2D2 : LkHeapLeOn (HeapReach HN2 (rcSupp (bagAdd envData.bag
                            (bagAdd (v2BagOfOptPtr lhM)
                              (bagAdd (v2BagOfOptPtr shS) (bagAdd (v2CtOwnedBag parI nparams rnm
                                0#64 0#64 lvls ngPfx) rest)))))) HN2 HD2 :=
                            lkHeapLeOn_reach_trans
                              (hPresNW.2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                              (hleWD2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                          have hPres0D2 : LkDecodePreservesReach (H0, ext0) (HD2, extW) Rkeep
                              (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧
                                q = envData.es) ∨
                                ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lhM lnM teW
                                  (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngM 0#64 parI
                                    ta
                                    (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F))
                                      mX → q ∈ mX) :=
                            v2_pos_pres_trans
                              (v2_pos_pres_trans (v2_ct_pres_upd (lh2 := lhM) (ln2 := lnM) (e2 :=
                                teW) (ic2 := 0#64) (ng2 := ngM) (ni2 := 0#64)
                                (lv2 := lvls) (rl2 := 0#64) (rn2 := rnm) (nz2 := isNz0) (np2 :=
                                  nparams) rfl hPres0N2)
                                ⟨hPresNW.1.mono (fun q hq => by
                                  simp only [Rkeep, v2CtOwnedBag,
                                  bagAdd] at hq ⊢; omega) (fun _ h => h),
                                 hPresNW.2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                   simp only [Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp⟩)
                              ⟨lkDecodePreservesOn_of_heapLeOn (hleWD2.anti fun p hp =>
                                heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rkeep, v2CtOwnedBag,
                                bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h),
                               hleWD2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                 simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp⟩
                          have hSavedD2 := v2_ct_lctx_mono_bag hleN2D2 (fun q => by
                            simp only [bagAdd]; omega) hSavedN2
                          have hParD2 := v2_ct2_params_mono hleN2D2 hSavedN2 (fun q => by
                            simp only [bagAdd]; omega) (fun q => by
                            simp only [v2CtOwnedBag, bagAdd]; omega) hParN2
                          have hrnmD2 := liveNameIn_mono_on hleN2D2 v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                              rw [ite_eq_right hrnm0]; simp only [bagSingle, ↓reduceIte];
                              omega)) hrnmN2
                          have hlvlsD2 := liveLevelsIn_mono_on hleN2D2 v2Step
                            (TwoZoneReach.root (by
                              simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr];
                              rw [ite_eq_right hLv0]; simp only [bagSingle, ↓reduceIte];
                              omega)) hlvlsN2
                          by_cases hCN0 : curN = 0#64
                          · subst hCN0
                            have hmD2_te : (cell (t := i32) (st + 164#64) teW ⋆
                              (LkTwoZoneExtInv rt HD2 LkPersistMap.empty extW ⋆
                                cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                                  sfLocalCtxMem (st + 168#64) lhM lnM pool ⋆
                                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                                v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngM 0#64 parI ta
                                  (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F) ⋆
                                tdW.mem (HD2, extW) stRaw rt pool envRaw ⋆ envData.mem (HD2,
                                  extW) envRaw)) mD2 := by
                              have hm := hTcD2.2.2.2.2.2.2.2.2.2.2.2;
                                unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
                            sym => fsteps; ftactic =>
                              exact ⟨lhM, lnM, ngM, nparams, teW, parI, HD2, extW, tdW, lctxNM,
                                savedNS, hpLI, Nat.le_refl _, Nat.le_refl _, hniLe, by omega,
                                fun h => absurd h (hcurN0 rfl), Or.inr ⟨rfl, rfl, rfl, hSavedD2,
                                  hParD2⟩, hrnmD2, hlvlsD2, hPres0D2, hTcD2⟩
                          · obtain ⟨_, curNE, hcurNEW⟩ := hcurNOk hCN0
                            have hcurNED2 := liveExprIn_mono_on hleWD2 v2Step
                              (TwoZoneReach.root (by
                                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCN0];
                                simp only [bagSingle, ↓reduceIte]; omega)) hcurNEW
                            sym => fsteps; ftactic =>
                              exact ⟨curNE, lhM, lnM, ngM, teW, parI, HD2, extW, tdW, lctxNM,
                                savedNS,
                                by
                                  have hni1' : (nidx + 1).toNat = nidx.toNat + 1 := hni1
                                  rw [hni1']; omega,
                                hpLI, Nat.le_refl _,
                                by
                                  have hni1' : (nidx + 1).toNat = nidx.toNat + 1 := hni1
                                  rw [hni1']; omega,
                                by
                                  have hni1' : (nidx + 1).toNat = nidx.toNat + 1 := hni1
                                  rw [hni1']; omega,
                                hCN0, hcurNED2, Or.inr ⟨rfl, rfl, hSavedD2, hParD2⟩, hrnmD2,
                                  hlvlsD2, hPres0D2, hTcD2⟩
      · have hniUltF : nidx.ult 16#64 = false := by simp [BitVec.ult]; omega
        sym => fsteps; ftactic =>
          exact hJ1 _ _ ⟨lhI, lnI, ngI, nparams, teI, parI, HS, extI, tdI, lctxNI, savedNS, hpLI,
            Nat.le_refl _, Nat.le_refl _, hniLe, by omega,
            (fun h => by cases h), Or.inr ⟨rfl, rfl, rfl, hSavedS, hParS⟩, hrnmS, hlvlsS, hPres0S,
              hTcS⟩)
    fun _JsSave _hJsSave => by
      rcases hParI with ⟨rfl, rfl, hP0⟩ | ⟨rfl, _, hSI, hP1⟩
      · obtain ⟨hLhNe, hLhObj, hLhR⟩ := v2_pos_lctx_live_info hTcI.2.2.2.2.2.2.2.1
        have hmI_l : (cell64 (st + 168#64) lhI ⋆ cell64 (st + 176#64) lnI ⋆
            (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ cell64 st rt ⋆
              cell64 (st + 16#64) envRaw ⋆
             cell (t := i32) (st + 164#64) teI ⋆ cell64 (st + 184#64) pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngI 0#64 parI ta
               (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 nparams F) ⋆
             tdI.mem (HI, extI) stRaw rt pool envRaw ⋆ envData.mem (HI, extI) envRaw)) mI := by
          have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; unfold v2IndTcSliceMem v2IndTcOuterMem
            sfLocalCtxMem at hm; simp only [BitVec.add_assoc] at hm; fperm hm
        sym => fsteps; ftactic =>
          clear hmI_l
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_inc_step hInc hLhNe hTcI hLhObj
            (hLhR.imp id (fun h => h.imp id (fun f => f _ (fun q => by simp only [bagAdd]; omega))))
            fun mS hleIS hTcS => ?_
          let HS := LkHeapMap.incAtN HI lhI 1
          have hleIS_k : LkHeapLeOn (HeapReach HI (rcSupp Rkeep)) HI HS := hleIS.anti fun p hp =>
            heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, Rkeep, v2CtOwnedBag, bagAdd] at hq ⊢; omega) hp
          sym => fsteps; ftactic =>
            exact ⟨HS, lctxNI, rfl,
              liveExprIn_mono_on hleIS v2Step (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcurNe];
                simp only [bagSingle, ↓reduceIte]; omega)) hcurE,
              hTcS.2.2.2.2.2.2.2.1,
              v2_ct2_params_mono hleIS hTcI.2.2.2.2.2.2.2.1 (fun q => by
                simp only [bagAdd]; omega) (fun q => by
                  simp only [v2CtOwnedBag, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hP0,
              liveNameIn_mono_on hleIS v2Step (TwoZoneReach.root (by
                simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0];
                simp only [bagSingle, ↓reduceIte]; omega)) hrnmI,
              liveLevelsIn_mono_on hleIS v2Step (TwoZoneReach.root (by
                simp only [rcSupp, v2CtOwnedBag, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLv0];
                simp only [bagSingle, ↓reduceIte]; omega)) hlvlsI,
              v2_pos_pres_trans hPres0I ⟨lkDecodePreservesOn_of_heapLeOn hleIS_k (fun _ _ _ h => h),
                hleIS_k⟩,
              v2_pos_tcPre_rebag (fun q => by
                simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTcS⟩
      · sym => fsteps; ftactic =>
          exact ⟨HI, savedNI, rfl, hcurE, hSI, hP1, hrnmI, hlvlsI, hPres0I, hTcI⟩


private theorem v2_ct_loop_wp {Γ : Env} {Q : Post [i32]}
  {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 rnm lvls
    cur0 : BitVec 64}
  {isNz0 te8 : BitVec 32} {params0 ta : List (BitVec 64)}
  {H0 H8 : LkHeapMap} {ext0 ext8 : AllocMap}
  {envData : LkDecodeEnvData} {td8 : LkDecodeTcStateData}
    {lps : List LkName} {rnmV pfxNm : LkName} {cur0E : LkExpr}
    {rest : Bag} {F : Mem 64 → Prop}
    {J1 : Cont [i64, i64, i64, i64, i64, i32, i32]} {m8 : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hpL0 : params0.length = 16) (hNgBud : ngIdx0.toNat + 32 ≤ 0xFFFFFFFF)
    (hPfxNe0 : ngPfx ≠ 0#64) (hrnm0 : rnm ≠ 0#64) (hLv0 : lvls ≠ 0#64) (hCur0 : cur0 ≠ 0#64)
    (hpfx0 : LiveNameIn H0 ngPfx pfxNm) (hcur0E : LiveExprIn H8 cur0 cur0E)
    (hrnmLive8 : LiveNameIn H8 rnm rnmV)
    (hlvlsLive8 : LiveLevelsIn H8 lvls (lps.map LkLevel.param))
    (hPres08 : LkDecodePreservesReach (H0, ext0) (H8, ext8)
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 te8
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 0#64 F)) mX → q ∈ mX))
    (hTc8_s : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H8 ext8 envData td8 []
      (bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr 0#64)
        (bagAdd (v2CtOwnedBag params0 0#64 rnm 0#64 0#64 lvls ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 0#64 F)) m8)
    (hJ1 : ∀ v m, v2CtLoopExitPost st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
      ngIdx0 rnm lvls isNz0 ta H0 ext0 envData lps rnmV rest F v m → J1 v m) :
    wp Γ Q (fun _ _ _ _ => False) (v2CtLoopBodyExpr st rt cur0 J1) m8 := by
  conv => arg 4; whnf
  let invL := v2CtLoopInv st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
    ngIdx0 rnm lvls isNz0 ta H0 ext0 envData lps rnmV rest F
  refine wp_while_record (ts := [i64, i64, i64, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
      LkExpr × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 64) ×
      LkHeapMap × AllocMap × LkDecodeTcStateData × List (BitVec 64) × List (BitVec 64))
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ()))
    (fun s => nparams.toNat + 16 - (s.2.1.toNat + s.2.2.1.toNat)) (fun _ => True) invL emp
    (fun _L hL => hL (cur0, 0#64, 0#64, 0#64, 0#64, 0#32, cur0E, 1#64, 0#64, ngIdx0, te8,
      params0, H8, ext8, td8, [], []) m8 trivial
      (by
        rw [sep_emp];
        exact ⟨hpL0, by simp, by simp, by simp, hCur0, hcur0E, Or.inl ⟨rfl, rfl,
          fun _ hk => by simp at hk⟩, hrnmLive8, hlvlsLive8, hPres08, hTc8_s⟩))
    fun L ⟨cur, i, nidx, sh, sn, hs, curE, lhI, lnI, ngI, teI, parI, HI, extI, tdI, lctxNI, savedNI⟩
      mI _ hmI ihL => ?_
  rw [sep_emp] at hmI
  rcases hmI with ⟨hpLI, hiLe, hniLe, hngLe, hcurNe, hcurE, hParI, hrnmI, hlvlsI, hPres0I, hTcI⟩
  dsimp only [Blocks.get]
  have hLhI : LkLiveHeapInv rt HI mI :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI) hTcI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  obtain ⟨_, _, tagI, _, hTagI, _, hFor7I⟩ := v2_pos_expr_info (rt := rt) hcurE
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine hTagI mI hLhI _ _ ?_
  by_cases h7 : tagI = 7
  · subst h7
    obtain ⟨unI, domI, bodyI, biI, _, _, _, rfl, _, _, _, _, _, _, _, _⟩ := hFor7I rfl
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (ts := [i64, i64, i64, i64, i64, i32, i32])
        (fun v mN => ∃ curNE lhN lnN ngN teN parN HN extN tdN lctxNN savedNN,
          v.2.1.toNat + v.2.2.1.toNat > i.toNat + nidx.toNat ∧
          invL (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1,
            curNE, lhN, lnN, ngN, teN, parN, HN, extN, tdN, lctxNN, savedNN) mN)
        (fun _Js (curN, iN, nidxN, shN, snN, hsN, _rcN, _) mN
          ⟨curNE, lhN, lnN, ngN, teN, parN, HN, extN, tdN, lctxNN, savedNN, hgt, hInvN⟩ => by
          sym => fsteps; ftactic =>
            exact ihL (curN, iN, nidxN, shN, snN, hsN, curNE, lhN, lnN, ngN, teN, parN, HN, extN,
              tdN, lctxNN, savedNN) mN (by
                dsimp only at hgt ⊢; dsimp only [invL, v2CtLoopInv] at hInvN; have := hInvN.2.1;
                have := hInvN.2.2.1; omega) trivial
              (by rw [sep_emp]; exact hInvN))
        (fun Js hJs => by
          have hmI_np : (cell64 (st + 48#64) nparams ⋆
              (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ cell64 st rt ⋆
               cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
               cell (t := i32) (st + 164#64) teI ⋆ sfLocalCtxMem (st + 168#64) lhI lnI pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
               sfNameGenMem (st + 192#64) ngPfx ngI ⋆ cell64 (st + 216#64) 0#64 ⋆
               array64 (st + 272#64) parI ⋆ array64 (st + 2096#64) ta ⋆
               v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i F ⋆
               tdI.mem (HI, extI) stRaw rt pool envRaw ⋆ envData.mem (HI, extI) envRaw)) mI := by
            have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm
          by_cases hilt : i.toNat < nparams.toNat
          · have hult : i.ult nparams = true := by simpa [BitVec.ult] using hilt
            sym => fsteps_nogrp; ftactic =>
              clear hmI_np
              exact v2_ct_loop_param_wp (cur0 := cur0) (L := L) (Js := Js) (J1 := J1)
                hDec hWhnf hMkLoc hGet hInst hNgNe hnpLe hNgBud hPfxNe0 hrnm0 hLv0 hpfx0
                hpLI hiLe hniLe hngLe hilt hcurNe hcurE hParI hrnmI hlvlsI hPres0I hTcI hJ1 hJs
          · have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by omega)
            have hultF : i.ult nparams = false := by simp [BitVec.ult]; omega
            subst hiEq
            sym => fsteps_nogrp; ftactic =>
              clear hmI_np
              exact v2_ct_loop_idx_wp (cur0 := cur0) (L := L) (Js := Js) (J1 := J1)
                hDec hWhnf hMkLoc hGet hInst hInc hNgNe hnpLe hNgBud hPfxNe0 hrnm0 hLv0 hpfx0
                hpLI hniLe hngLe hcurNe hcurE hParI hrnmI hlvlsI hPres0I hTcI hJ1 hJs)
  · have hne7 : BitVec.ofNat 32 tagI ≠ 7#32 := fun h => h7 (by
      have := congrArg BitVec.toNat h; simp at this; omega)
    sym => fsteps; ftactic =>
      exact ⟨lhI, lnI, ngI, i, teI, parI, HI, extI, tdI, lctxNI, savedNI, hpLI, hiLe, hiLe,
        hniLe, by omega,
        fun _ => ⟨rfl, hcurNe, curE, hcurE⟩,
        hParI.imp id (fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h2, h3, h4⟩), hrnmI, hlvlsI, hPres0I, hTcI⟩

/-- `lk_v2_ind_check_type` (`24/32`):
100% total memory safety (`0` leaks, `M = 0`, `fuel = 128`)! -/
theorem lk_v2_ind_check_type_wp (Γ : Env) {rt pool : BitVec 64}
    (hCont : Γ.Has "lk_env_contains" v2EnvContainsSpec)
    (hMkRec : Γ.Has "lk_mk_rec_name" v2MkRecNameSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" v2ExprCheckStructSpec)
    (hLoose : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hNoMv : Γ.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec)
    (hTcChk : Γ.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool))
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hLp2L : Γ.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hWhnf : Γ.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hMkLoc : Γ.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInst : Γ.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hSort : Γ.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool))
    (hNz : Γ.Has "lk_level_is_never_zero" v2LevelUnaryPredSpec)
    (hMkC : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec) :
    ∀ xs m Q, lkV2IndCheckTypeSpec rt pool xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_check_type.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_check_type]; rintro ⟨st, ⟨⟩⟩ m0 Q
    ⟨envRaw, stRaw, lparams, nparams, indName, origTy, ngPfx, ngIdx0, isNz0, tmpErr0,
      params0, ta, H0, ext0, envData, td0, lps, indNm, pfxNm, origTyE, rest, F,
      hNgNe, hnpLe, hpL0, htaL, hNgBud, hlps0, hlpsR0, hindNm0, hindNmR0, horig0, horigR0,
      hpfx0, hTc0, hQ⟩
  have hQ_box : Unit → _ := fun () => hQ; clear hQ
  unfold Func.wp lk_v2_ind_check_type_body
  let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hPfxNe0 : ngPfx ≠ 0#64 := v2_pos_liveName_ne_zero hpfx0
  have hIndNmNe0 : indName ≠ 0#64 := v2_pos_liveName_ne_zero hindNm0
  have hPres00 : LkDecodePreservesReach (H0, ext0) (H0, ext0) Rkeep
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
            (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64 F)) mF → q ∈ mF) :=
    ⟨lkDecodePreservesOn_of_heapLeOn (LkHeapLeOn.refl _ H0) (fun _ _ _ h => h),
      LkHeapLeOn.refl _ H0⟩
  have hOwned0 : ∀ q, bagAdd (v2BagOfOptPtr ngPfx) rest q =
      bagAdd (v2CtOwnedBag params0 0#64 0#64 0#64 0#64 0#64 ngPfx) rest q := fun q => by
    simp only [v2CtOwnedBag, show (0#64 : BitVec 64).toNat = 0 from rfl,
      v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte, bagEmpty]; omega
  -- 1. `lk_env_contains(st->pool, st->env, st->ind_name)`
  obtain ⟨_, hm0_1⟩ := (v2_ct2_frame_cells hTc0).2.2.1
  sym => fsteps; ftactic =>
    clear hm0_1
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine v2_st_env_contains_step hCont hTc0 hindNm0
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hindNmR0)
      fun c1 => ?_
    by_cases hc1 : c1 ≠ 0#32
    · sym => fsteps; ftactic =>
        exact hQ_box () 2#32 m0 (v2_ct2_err_post (by decide) hpL0 (by simp) (by decide) (by omega)
          hPres00 (v2_pos_tcPre_rebag hOwned0 hTc0))
    · have hc1' : c1 = 0#32 := Classical.not_not.mp hc1; subst hc1'
      -- 2. `rnm = lk_mk_rec_name(rt, st->ind_name)`
      obtain ⟨_, hm0_2⟩ := (v2_ct2_frame_cells hTc0).2.2.2.1
      sym => fsteps; ftactic =>
        clear hm0_2
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine v2_ct2_mk_rec_name_step hMkRec hTc0 hindNm0
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hindNmR0)
          fun rnm H1 m1 hle01 hrnmL hTc1 => ?_
        have hle01_k : LkHeapLeOn (HeapReach H0 (rcSupp Rkeep)) H0 H1 :=
          hle01.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
        have hPres01 : LkDecodePreservesReach (H0, ext0) (H1, ext0) Rkeep
            (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
              ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
                (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
                  (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 F)) mF → q ∈ mF) :=
          ⟨lkDecodePreservesOn_of_heapLeOn hle01_k (fun _ _ _ h => h), hle01_k⟩
        by_cases hrnm0 : rnm = 0#64
        · subst hrnm0
          sym => fsteps; ftactic =>
            exact hQ_box () 15#32 m1 (v2_ct2_err_post (by decide) hpL0 (by simp) (by decide) (by
              omega) hPres01
              (v2_pos_tcPre_rebag (fun q => by
                simp only [v2CtOwnedBag, show (0#64 : BitVec 64).toNat = 0 from rfl,
                  v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte, bagEmpty]; omega) hTc1))
        · obtain ⟨rnmV, hrnmV⟩ := hrnmL hrnm0
          -- `st->rec_name = rnm; if (lk_env_contains(st->pool, st->env, rnm) != 0) return 2;`
          have hm1_r : (cell64 (st + 128#64) 0#64 ⋆ cell64 (st + 8#64) pool ⋆
            cell64 (st + 16#64) envRaw ⋆
              (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆ cell64 st rt ⋆
               cell (t := i32) (st + 164#64) tmpErr0 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
               sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
               cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                 cell64 (st + 104#64) 0#64 ⋆
               sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
               array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
               cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) 0#64 ⋆
               cell64 (st + 112#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz0 ⋆
               cell64 (st + 208#64) 0#64 ⋆ F ⋆
               td0.mem (H1, ext0) stRaw rt pool envRaw ⋆ envData.mem (H1, ext0) envRaw)) m1 := by
            have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm; fperm hm
          sym => fsteps; ftactic =>
            rename_i m2 hm2
            have hTc2 := v2_ct_tcPre_upd (ic2 := 0#64) (ng2 := ngIdx0) (ni2 := 0#64) (lv2 := 0#64)
              (rl2 := 0#64) (rn2 := rnm) (e2 := tmpErr0) (nz2 := isNz0) (np2 := 0#64) rfl hTc1
              (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm2)
            clear hm2
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine v2_st_env_contains_step hCont hTc2 hrnmV
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hrnm0];
                simp only [bagSingle, ↓reduceIte]; omega))
              fun c2 => ?_
            by_cases hc2 : c2 ≠ 0#32
            · sym => fsteps; ftactic =>
                exact hQ_box () 2#32 m2 (v2_ct2_err_post (by decide) hpL0 (by simp) (by decide) (by
                  omega) hPres01
                  (v2_pos_tcPre_rebag (fun q => by
                    simp only [v2CtOwnedBag, show (0#64 : BitVec 64).toNat = 0 from rfl,
                      v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte, bagEmpty]; omega) hTc2))
            · have hc2' : c2 = 0#32 := Classical.not_not.mp hc2; subst hc2'
              -- 3. `check_structural`, `has_loose_bvars`, `check_no_mvar_fvar`, `tc_check`, `dec`,
              -- `lparams_to_levels`, `tc_whnf`
              have horig1 : LiveExprIn H1 origTy origTyE :=
                liveExprIn_mono_on hle01_k v2Step horigR0 horig0
              have horigR1 : HeapReach H1 (rcSupp Rkeep) origTy :=
                v2RMono hle01_k horigR0
              obtain ⟨_, hm2_o⟩ := (v2_ct2_frame_cells hTc2).2.2.2.2.1
              sym => fsteps; ftactic =>
                clear hm2_o
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine v2_ct2_check_struct_step hStruct hTc2 horig1
                  (heapReach_mono_roots (fun q hq => by
                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) horigR1)
                  fun sr m3 hTc3 => ?_
                by_cases hsr : sr ≠ 0#32
                · by_cases hsr15 : sr = 15#32
                  · subst hsr15; sym => fsteps; ftactic =>
                      exact hQ_box () 15#32 m3 (v2_ct2_err_post (by decide) hpL0 (by simp) (by
                        decide) (by omega) hPres01
                        (v2_pos_tcPre_rebag (fun q => by
                          simp only [v2CtOwnedBag, show (0#64 : BitVec 64).toNat = 0 from rfl,
                            v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte, bagEmpty];
                          omega) hTc3))
                  · sym => fsteps; ftactic =>
                      exact hQ_box () 13#32 m3 (v2_ct2_err_post (by decide) hpL0 (by simp) (by
                        decide) (by omega) hPres01
                        (v2_pos_tcPre_rebag (fun q => by
                          simp only [v2CtOwnedBag, show (0#64 : BitVec 64).toNat = 0 from rfl,
                            v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte, bagEmpty];
                          omega) hTc3))
                · have hsr' : sr = 0#32 := Classical.not_not.mp hsr; subst hsr'
                  have hLh3 : LkLiveHeapInv rt H1 m3 :=
                    lkTwoZoneExt_to_liveHeapInv (by
                      have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
                      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆
                        _) m3) hTc3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
                  obtain ⟨_, hm3_o⟩ := (v2_ct2_frame_cells hTc3).2.2.2.2.2.1
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hLoose; dsimp only [vals, Arg.val]
                    refine v2_expr_has_loose_bvars_spec hLh3 horig1 fun lb => ?_
                    by_cases hlb : lb ≠ 0#32
                    · sym => fsteps; ftactic =>
                        exact hQ_box () 13#32 m3 (v2_ct2_err_post (by decide) hpL0 (by simp) (by
                          decide) (by omega) hPres01
                          (v2_pos_tcPre_rebag (fun q => by
                            simp only [v2CtOwnedBag, show (0#64 : BitVec 64).toNat = 0 from rfl,
                              v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte, bagEmpty];
                            omega) hTc3))
                    · have hlb' : lb = 0#32 := Classical.not_not.mp hlb; subst hlb'
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hNoMv; dsimp only [vals, Arg.val]
                        refine ⟨rt, H1, origTyE, hLh3, horig1, fun nf hnf => ?_⟩
                        rcases hnf with rfl | rfl
                        · -- `chk = lk_v2_ind_tc_check(st, st->orig_ty, st->lparams)`
                          have hlps1 : LiveLpsIn H1 lparams lps :=
                            liveLpsIn_mono_on hle01_k v2Step hlpsR0 hlps0
                          have hlpsR1 : HeapReach H1 (rcSupp Rkeep) lparams :=
                            v2RMono hle01_k hlpsR0
                          sym => fsteps; ftactic =>
                            clear hm3_o
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]
                            refine v2_st_tc_check_step hTcChk hTc3 horig1
                              (heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) horigR1)
                              hlps1 (heapReach_mono_roots (fun q hq => by
                                simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hlpsR1)
                              fun chk te4 H4 ext4 td4 m4 hPres14 hchk0 _ hTc4 => ?_
                            have hPres04 : LkDecodePreservesReach (H0, ext0) (H4, ext4) Rkeep
                                (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧
                                  q = envData.es) ∨
                                  ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 te4
                                    (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64
                                      params0 ta
                                      (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64 F))
                                        mF → q ∈ mF) :=
                              v2_pos_pres_trans (v2_pos_pres_upd (lh2 := 1#64) (ln2 := 0#64) (e2 :=
                                te4) (ng2 := ngIdx0) (ta2 := ta) rfl hPres01)
                                ⟨hPres14.1.mono (fun q hq => by
                                  simp only [Rkeep, bagAdd] at hq ⊢; omega) (fun _ h => h),
                                 hPres14.2.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                   simp only [Rkeep, bagAdd] at hq ⊢; omega) hp⟩
                            by_cases hChk0 : chk = 0#64
                            · subst hChk0
                              obtain ⟨_, hm4_te⟩ := (v2_ct2_frame_cells hTc4).1
                              sym => fsteps; ftactic =>
                                exact hQ_box () te4 m4 (v2_ct2_err_post (hchk0 rfl) hpL0 (by
                                  simp) (by decide) (by omega) hPres04
                                  (v2_pos_tcPre_rebag (fun q => by
                                    simp only [v2CtOwnedBag, show (0#64 : BitVec 64).toNat =
                                    0 from rfl, v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte,
                                    bagEmpty]; omega) hTc4))
                            -- `lk_dec(rt, chk); lvls = lk_level_lparams_to_levels(rt, st->lparams)`
                            ·
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                refine v2_pos_dec_extra_step hDec hChk0 hTc4 fun _ H5 m5 hle45
                                  hTc5 => ?_
                                have hle45_k : LkHeapLeOn (HeapReach H4 (rcSupp Rkeep)) H4 H5 :=
                                  hle45.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                    simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                                have hPres05 := v2_pos_pres_trans hPres04
                                  ⟨lkDecodePreservesOn_of_heapLeOn hle45_k (fun _ _ _ h => h),
                                    hle45_k⟩
                                have hlps5 : LiveLpsIn H5 lparams lps :=
                                  liveLpsIn_mono_on hPres05.2 v2Step hlpsR0 hlps0
                                have hlpsR5 : HeapReach H5 (rcSupp Rkeep) lparams :=
                                  v2RMono hPres05.2 hlpsR0
                                obtain ⟨_, hm5_lp⟩ := (v2_ct2_frame_cells hTc5).2.2.2.2.2.2
                                sym => fsteps; ftactic =>
                                  clear hm5_lp
                                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                  refine v2_ct2_lparams_to_levels_step hLp2L hTc5 hlps5
                                    (heapReach_mono_roots (fun q hq => by
                                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hlpsR5)
                                    fun lvls H6 m6 hle56 hlvlsL hTc6 => ?_
                                  have hle56_k : LkHeapLeOn (HeapReach H5 (rcSupp Rkeep)) H5 H6 :=
                                    hle56.anti fun p hp => heapReach_mono_roots (fun q hq => by
                                      simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) hp
                                  have hPres06 := v2_pos_pres_trans hPres05
                                    ⟨lkDecodePreservesOn_of_heapLeOn hle56_k (fun _ _ _ h => h),
                                      hle56_k⟩
                                  by_cases hLv0 : lvls = 0#64
                                  · subst hLv0; sym => fsteps; ftactic =>
                                      exact hQ_box () 15#32 m6 (v2_ct2_err_post (by decide) hpL0 (by
                                        simp) (by decide) (by omega) hPres06
                                        (v2_pos_tcPre_rebag (fun q => by
                                          simp only [v2CtOwnedBag,
                                          show (0#64 : BitVec 64).toNat = 0 from rfl,
                                          v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte,
                                          bagEmpty]; omega) hTc6))
                                  · -- `st->levels = lvls; cur = lk_v2_ind_tc_whnf(st, st->orig_ty)`
                                    have hlvlsLive6 := hlvlsL hLv0
                                    have hrnmLive6 : LiveNameIn H6 rnm rnmV :=
                                      liveNameIn_mono_on
                                        (lkHeapLeOn_reach_trans
                                          (hPres14.2.anti fun p hp =>
                                            heapReach_mono_roots (fun q hq => by
                                            simp only [bagAdd] at hq ⊢; omega) hp)
                                          (lkHeapLeOn_reach_trans
                                            (hle45.anti fun p hp =>
                                              heapReach_mono_roots (fun q hq => by
                                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                                            (hle56.anti fun p hp =>
                                              heapReach_mono_roots (fun q hq => by
                                              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)))
                                        v2Step
                                        (TwoZoneReach.root (by
                                          simp only [v2BagOfOptPtr]; rw [ite_eq_right hrnm0];
                                          simp only [bagSingle, ↓reduceIte]; omega)) hrnmV
                                    have hm6_lv : (cell64 (st + 96#64) 0#64 ⋆
                                      cell64 (st + 72#64) origTy ⋆
                                        (LkTwoZoneExtInv rt H6 LkPersistMap.empty ext4 ⋆
                                          cell64 st rt ⋆
                                         cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                                         cell (t := i32) (st + 164#64) te4 ⋆
                                           sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
                                         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                                         cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
                                           cell64 (st + 104#64) 0#64 ⋆
                                         sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆
                                           cell64 (st + 216#64) 0#64 ⋆
                                         array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
                                         cell64 (st + 40#64) lparams ⋆ cell64 (st + 112#64) 0#64 ⋆
                                         cell64 (st + 128#64) rnm ⋆ cell (t :=
                                           i32) (st + 136#64) isNz0 ⋆
                                         cell64 (st + 208#64) 0#64 ⋆ F ⋆
                                         td4.mem (H6, ext4) stRaw rt pool envRaw ⋆ envData.mem (H6,
                                           ext4) envRaw)) m6 := by
                                      have hm := hTc6.2.2.2.2.2.2.2.2.2.2.2
                                      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                        v2CtExtraMem at hm; fperm hm
                                    sym => fsteps; ftactic =>
                                      rename_i m7 hm7
                                      have hTc7 := v2_ct_tcPre_upd (ic2 := 0#64) (ng2 :=
                                        ngIdx0) (ni2 := 0#64)
                                        (lv2 := lvls) (rl2 := 0#64) (rn2 := rnm) (e2 := te4) (nz2 :=
                                          isNz0) (np2 := 0#64) rfl hTc6
                                        (by
                                          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                            v2CtExtraMem; fperm hm7)
                                      clear hm7
                                      have horig6 : LiveExprIn H6 origTy origTyE :=
                                        liveExprIn_mono_on hPres06.2 v2Step horigR0 horig0
                                      have horigR6 : HeapReach H6 (rcSupp Rkeep) origTy :=
                                        v2RMono hPres06.2 horigR0
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                      refine v2_pos_whnf_step hWhnf hTc7 horig6
                                        (heapReach_mono_roots (fun q hq => by
                                          simp only [rcSupp, Rkeep, bagAdd] at hq ⊢; omega) horigR6)
                                        fun cur0 te8 H8 ext8 td8 m8 hPres68 hcur0_err hcur0_ok
                                          hTc8 => ?_
                                      have hPres08 : LkDecodePreservesReach (H0, ext0) (H8,
                                        ext8) Rkeep
                                          (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧
                                            q = envData.es) ∨
                                            ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64
                                              te8
                                              (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx
                                                ngIdx0 0#64 params0 ta
                                                (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0
                                                  0#64 F)) mF → q ∈ mF) :=
                                        v2_pos_pres_trans
                                          (v2_ct_pres_upd (lh2 := 1#64) (ln2 := 0#64) (e2 :=
                                            te8) (ic2 := 0#64) (ng2 := ngIdx0)
                                            (ni2 := 0#64) (lv2 := lvls) (rl2 := 0#64) (rn2 :=
                                              rnm) (nz2 := isNz0) (np2 := 0#64) rfl hPres06)
                                          ⟨hPres68.1.mono (fun q hq => by
                                            simp only [Rkeep, bagAdd] at hq ⊢; omega) (fun _ h =>
                                            h),
                                           hPres68.2.anti fun p hp =>
                                             heapReach_mono_roots (fun q hq => by
                                             simp only [Rkeep, bagAdd] at hq ⊢; omega) hp⟩
                                      by_cases hCur0 : cur0 = 0#64
                                      · subst hCur0
                                        obtain ⟨_, hm8_te⟩ := (v2_ct2_frame_cells hTc8).1
                                        sym => fsteps; ftactic =>
                                          exact hQ_box () te8 m8 (v2_ct2_err_post (hcur0_err rfl)
                                            hpL0 (by simp) (by decide) (by omega) hPres08
                                            (v2_pos_tcPre_rebag (fun q => by
                                              simp only [v2CtOwnedBag,
                                              show (0#64 : BitVec 64).toNat = 0 from rfl,
                                              v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte,
                                              bagEmpty]; omega) hTc8))
                                      · -- Main `while (lk_obj_tag(cur) == 7)` + post-loop epilogue!
                                        obtain ⟨_, cur0E, hcur0E⟩ := hcur0_ok hCur0
                                        have hrnmLive8 : LiveNameIn H8 rnm rnmV :=
                                          liveNameIn_mono_on (hPres68.2.anti fun p hp =>
                                            heapReach_mono_roots (fun q hq => by
                                            simp only [bagAdd] at hq ⊢; omega) hp)
                                            v2Step
                                            (TwoZoneReach.root (by
                                              simp only [v2BagOfOptPtr]; rw [ite_eq_right hrnm0];
                                              simp only [bagSingle, ↓reduceIte]; omega)) hrnmLive6
                                        have hlvlsLive8 : LiveLevelsIn H8 lvls (lps.map
                                          LkLevel.param) :=
                                          liveLevelsIn_mono_on (hPres68.2.anti fun p hp =>
                                            heapReach_mono_roots (fun q hq => by
                                            simp only [bagAdd] at hq ⊢; omega) hp)
                                            v2Step
                                            (TwoZoneReach.root (by
                                              simp only [v2BagOfOptPtr]; rw [ite_eq_right hLv0];
                                              simp only [bagSingle, ↓reduceIte]; omega)) hlvlsLive6
                                        have hTc8_s := v2_pos_tcPre_rebag (R2 :=
                                          bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr 0#64)
                                          (bagAdd (v2CtOwnedBag params0 0#64 rnm 0#64 0#64 lvls
                                            ngPfx) rest)))
                                          (fun q => by
                                            simp only [v2CtOwnedBag,
                                              show (0#64 : BitVec 64).toNat = 0 from rfl,
                                              v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte,
                                              bagEmpty]; omega) hTc8
                                        sym => fsteps_nogrp; ftactic =>
                                          refine wp_join_group (ts := [i64, i64, i64, i64, i64, i32,
                                            i32])
                                            (v2CtLoopExitPost st rt pool envRaw stRaw lparams
                                              nparams indName origTy ngPfx ngIdx0 rnm lvls isNz0 ta
                                              H0 ext0 envData lps rnmV rest F)
                                            (fun J1 (curF, iF, nidxF, shF, snF, hsF, rcF,
                                              _) mF hExit =>
                                              v2_ct_post_loop_wp (J1 :=
                                                J1) hDec hGet hInc hSort hNz hMkC
                                                hIndNmNe0 hrnm0 hLv0 hindNm0 hindNmR0 hExit (hQ_box
                                                  ()))
                                            (fun J1 hJ1 =>
                                              v2_ct_loop_wp (J1 :=
                                                J1) hDec hWhnf hTag hMkLoc hGet hInst hInc
                                                hNgNe hnpLe hpL0 hNgBud hPfxNe0 hrnm0 hLv0 hCur0
                                                  hpfx0 hcur0E
                                                hrnmLive8 hlvlsLive8 hPres08 hTc8_s hJ1)
                        · sym => fsteps; ftactic =>
                            exact hQ_box () 13#32 m3 (v2_ct2_err_post (by decide) hpL0 (by simp) (by
                              decide) (by omega) hPres01
                              (v2_pos_tcPre_rebag (fun q => by
                                simp only [v2CtOwnedBag, show (0#64 : BitVec 64).toNat = 0 from rfl,
                                v2BagOfArrPrefix, v2BagOfOptPtr, bagAdd, ↓reduceIte,
                                bagEmpty]; omega) hTc3))


end

#assert_std3 lk_v2_ind_check_type_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckType
