/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecks1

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
open UnivV2SimpleIndSafeChecksBase
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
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
    throwError "SingleFile.UnivV2SimpleIndSafeChecks1 leaked arch imports: {arch.toList}"

public section

/-! ## 1. `lk_v2_ind_check_type` (`24/32`) Local Footprint & Helpers -/

/-- Exact 7 extra cells read/written by `lk_v2_ind_check_type` beyond `v2IndPosExtraMem`. -/
@[expose] def v2CtExtraMem (st lparams origTy levels resLvl recNm : BitVec 64)
    (isNz : BitVec 32) (nPInit : BitVec 64) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) levels ⋆
  cell64 (st + 112#64) resLvl ⋆ cell64 (st + 128#64) recNm ⋆
  cell (t := i32) (st + 136#64) isNz ⋆ cell64 (st + 208#64) nPInit ⋆ F

/-- Owned handles tracked by `lk_v2_ind_check_type` (subset of `v2IndStNoLhBag`). -/
@[expose] def v2CtOwnedBag (params : List (BitVec 64))
    (nPInit recNm resLvl indConst levels ngPfx : BitVec 64) : Bag :=
  bagAdd (v2BagOfArrPrefix nPInit.toNat params)
    (bagAdd (v2BagOfOptPtr recNm)
      (bagAdd (v2BagOfOptPtr resLvl)
        (bagAdd (v2BagOfOptPtr indConst)
          (bagAdd (v2BagOfOptPtr levels) (v2BagOfOptPtr ngPfx)))))

private def v2C1DomEq (A B : Mem 64 → Prop) : Prop :=
  ∀ (q : BitVec 64) (P : Mem 64 → Prop), (∀ mx, (A ⋆ P) mx → q ∈ mx) → ∀ mx, (B ⋆ P) mx → q ∈ mx

private theorem v2C1DomEq_refl (A : Mem 64 → Prop) : v2C1DomEq A A := fun _ _ h => h

private theorem v2C1DomEq_cell64 (a v1 v2 : BitVec 64) : v2C1DomEq (cell64 a v1) (cell64 a v2) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell64 a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_cell64_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2C1DomEq_cell32 (a : BitVec 64) (v1 v2 : BitVec 32) :
    v2C1DomEq (cell (t := i32) a v1) (cell (t := i32) a v2) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell (t := i32) a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_cell32_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2C1DomEq_array64 {a : BitVec 64} {xs ys : List (BitVec 64)} (hl : xs.length =
  ys.length) :
    v2C1DomEq (array64 a xs) (array64 a ys) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (array64 a xs ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_array64_len hl hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2C1DomEq_sep {A1 A2 B1 B2 : Mem 64 → Prop}
    (hA : v2C1DomEq A1 A2) (hB : v2C1DomEq B1 B2) : v2C1DomEq (A1 ⋆ B1) (A2 ⋆ B2) := by
  intro q P h
  have h1 := hA q (B1 ⋆ P) (fun mx hmx => h mx (by fperm hmx))
  have h2 := hB q (A2 ⋆ P) (fun mx hmx => h1 mx (by fperm hmx))
  exact fun mx hmx => h2 mx (by fperm hmx)

theorem v2_ct_lctx_mono_bag {H H' : LkHeapMap} {R : Bag} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hLhIn : ∀ q, v2BagOfOptPtr lh q ≤ R q)
    (hLctx : LiveLctxChainMemSafe H lctxN lh) :
    LiveLctxChainMemSafe H' lctxN lh := by
  refine v2_pos_lctx_mono hle v2Step hLctx ?_
  cases hLctx with
  | nil => exact Or.inl rfl
  | cons _ hc _ _ =>
    right; refine TwoZoneReach.root ?_
    have h1 := hLhIn lh; simp only [v2BagOfOptPtr] at h1; rw [ite_eq_right hc.1] at h1
    simp only [bagSingle, ↓reduceIte] at h1; unfold rcSupp; omega

private theorem v2_ct_outer_domEq
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx : BitVec 64}
    {lh1 lh2 ln1 ln2 ic1 ic2 ng1 ng2 ni1 ni2 lv1 lv2 rl1 rl2 rn1 rn2 np1 np2 : BitVec 64}
    {e1 e2 nz1 nz2 : BitVec 32} {par1 par2 ta : List (BitVec 64)} {F : Mem 64 → Prop}
    (hp : par2.length = par1.length) :
    v2C1DomEq
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName ic1 ngPfx ng1 ni1 par1 ta
          (v2CtExtraMem st lparams origTy lv1 rl1 rn1 nz1 np1 F)))
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName ic2 ngPfx ng2 ni2 par2 ta
          (v2CtExtraMem st lparams origTy lv2 rl2 rn2 nz2 np2 F))) := by
  have hCt : v2C1DomEq (v2CtExtraMem st lparams origTy lv1 rl1 rn1 nz1 np1 F)
      (v2CtExtraMem st lparams origTy lv2 rl2 rn2 nz2 np2 F) := by
    unfold v2CtExtraMem
    refine v2C1DomEq_sep ?_ (v2C1DomEq_refl _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell64 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell32 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell64 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell64 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell64 _ _ _)
    exact v2C1DomEq_refl _
  have hPos : v2C1DomEq
      (v2IndPosExtraMem st pool nparams indName ic1 ngPfx ng1 ni1 par1 ta
        (v2CtExtraMem st lparams origTy lv1 rl1 rn1 nz1 np1 F))
      (v2IndPosExtraMem st pool nparams indName ic2 ngPfx ng2 ni2 par2 ta
        (v2CtExtraMem st lparams origTy lv2 rl2 rn2 nz2 np2 F)) := by
    unfold v2IndPosExtraMem sfNameGenMem
    refine v2C1DomEq_sep ?_ hCt
    refine v2C1DomEq_sep ?_ (v2C1DomEq_refl _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_array64 hp.symm)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell64 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_sep (v2C1DomEq_refl _) (v2C1DomEq_cell64 _ _ _))
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell64 _ _ _)
    exact v2C1DomEq_refl _
  unfold v2IndTcOuterMem sfLocalCtxMem
  refine v2C1DomEq_sep ?_ hPos
  refine v2C1DomEq_sep ?_ (v2C1DomEq_refl _)
  refine v2C1DomEq_sep ?_ (v2C1DomEq_sep (v2C1DomEq_sep (v2C1DomEq_cell64 _ _ _) (v2C1DomEq_cell64 _
    _ _)) (v2C1DomEq_refl _))
  refine v2C1DomEq_sep ?_ (v2C1DomEq_cell32 _ _ _)
  exact v2C1DomEq_refl _

theorem v2_ct_split_upd {ext : AllocMap}
    {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx : BitVec 64}
    {lh1 lh2 ln1 ln2 ic1 ic2 ng1 ng2 ni1 ni2 lv1 lv2 rl1 rl2 rn1 rn2 np1 np2 : BitVec 64}
    {e1 e2 nz1 nz2 : BitVec 32} {par1 par2 ta : List (BitVec 64)}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hp : par2.length = par1.length)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName ic1 ngPfx ng1 ni1 par1 ta
          (v2CtExtraMem st lparams origTy lv1 rl1 rn1 nz1 np1 F)))) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName ic2 ngPfx ng2 ni2 par2 ta
          (v2CtExtraMem st lparams origTy lv2 rl2 rn2 nz2 np2 F))) := by
  intro q c hq
  rcases hSp q c hq with h | h | h | h | h | hF
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right; right; right; right; right
    intro m hm
    exact v2_ct_outer_domEq hp q emp (fun mx hmx => hF mx (by rw [sep_emp] at hmx; exact hmx)) m
      (by rw [sep_emp]; exact hm)

theorem v2_ct_pres_upd {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx : BitVec 64}
    {lh1 lh2 ln1 ln2 ic1 ic2 ng1 ng2 ni1 ni2 lv1 lv2 rl1 rl2 rn1 rn2 np1 np2 : BitVec 64}
    {e1 e2 nz1 nz2 : BitVec 32} {par1 par2 ta : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {envData : LkDecodeEnvData}
    {R : Bag} {F : Mem 64 → Prop}
    (hp : par2.length = par1.length)
    (hP : LkDecodePreservesReach (H0, ext0) (H1, ext1) R
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
          (v2IndPosExtraMem st pool nparams indName ic1 ngPfx ng1 ni1 par1 ta
            (v2CtExtraMem st lparams origTy lv1 rl1 rn1 nz1 np1 F)) mF → q ∈ mF)) :
    LkDecodePreservesReach (H0, ext0) (H1, ext1) R
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName ic2 ngPfx ng2 ni2 par2 ta
            (v2CtExtraMem st lparams origTy lv2 rl2 rn2 nz2 np2 F)) mF → q ∈ mF) := by
  refine ⟨hP.1.mono (fun _ h => h) fun q hq => ?_, hP.2⟩
  rcases hq with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr fun mF hmF =>
      v2_ct_outer_domEq hp.symm q emp (fun mx hmx => h mx (by rw [sep_emp] at hmx; exact hmx)) mF
        (by rw [sep_emp]; exact hmF)))

theorem v2_ct_tcPre_upd {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx : BitVec 64}
    {lh ln ic1 ic2 ng1 ng2 ni1 ni2 lv1 lv2 rl1 rl2 rn1 rn2 np1 np2 : BitVec 64}
    {e1 e2 nz1 nz2 : BitVec 32} {par1 par2 ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hp : par2.length = par1.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln e1 H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName ic1 ngPfx ng1 ni1 par1 ta
        (v2CtExtraMem st lparams origTy lv1 rl1 rn1 nz1 np1 F)) m1)
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln e2 H ext envData td
        (v2IndPosExtraMem st pool nparams indName ic2 ngPfx ng2 ni2 par2 ta
          (v2CtExtraMem st lparams origTy lv2 rl2 rn2 nz2 np2 F))) m2) :
    v2IndTcPre st rt pool envRaw stRaw lh ln e2 H ext envData td lctxNodes rest
      (v2IndPosExtraMem st pool nparams indName ic2 ngPfx ng2 ni2 par2 ta
        (v2CtExtraMem st lparams origTy lv2 rl2 rn2 nz2 np2 F)) m2 := by
  have ⟨a, b, c, d, e, f, g, h, i, hSp, _, _⟩ := hPre
  have hSp2 := v2_ct_split_upd (lh2 := lh) (ln2 := ln) (e2 := e2) (ic2 := ic2) (ng2 := ng2)
    (ni2 := ni2) (lv2 := lv2) (rl2 := rl2) (rn2 := rn2) (nz2 := nz2) (np2 := np2) hp hSp
  have hFr2 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln e2 H ext envData td
      (v2IndPosExtraMem st pool nparams indName ic2 ngPfx ng2 ni2 par2 ta
        (v2CtExtraMem st lparams origTy lv2 rl2 rn2 nz2 np2 F))) :=
    fun q cc hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
      hSp2 q cc hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  exact ⟨a, b, c, d, e, f, g, h, i, hSp2, hFr2, hm2⟩

/-- Uniform post-heap update helper when an L1 call changes `H → H'` preserving `Rkeep` + `td.bag`
+ `envData.bag` + `lh` + `rest` (`ext' = ext`, `td' = td`). -/
theorem v2_ct_tcPre_of_heapStep {st rt pool envRaw stRaw lh ln : BitVec 64} {e : BitVec 32}
    {H H' : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxNodes : List (BitVec 64)} {rest rest' : Bag} {F : Mem 64 → Prop} {m m' : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln e H ext envData td lctxNodes rest F m)
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) rest))))) H H')
    (hInv' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) rest'))))
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln e H ext envData td F) m') :
    v2IndTcPre st rt pool envRaw stRaw lh ln e H' ext envData td lctxNodes rest' F m' := by
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, _, hSp, _, _⟩ := hPre
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv'.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv'.1.1
      (hle.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hLctx' : LiveLctxChainMemSafe H' lctxNodes lh :=
    v2_ct_lctx_mono_bag hle (fun q => by simp only [bagAdd]; omega) hLctx
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln e H' ext envData td
    F) :=
    fun q cc hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
      hSp q cc hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln e H' ext envData td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by unfold v2IndTcSliceMem at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv', hSp, hFr', hm''⟩

/-- Shared postcondition for `lk_v2_ind_check_type` (`rc = 0#32` or error `rc ≠ 0#32`, `0` leaks!).
-/
@[expose] def v2CheckTypePost (st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
    ngIdx0 : BitVec 64) (ta : List (BitVec 64)) (H0 : LkHeapMap) (ext0 : AllocMap)
    (envData : LkDecodeEnvData) (lps : List LkName) (rest : Bag) (F : Mem 64 → Prop)
    (rc : BitVec 32) (m' : Mem 64) : Prop :=
  ∃ (lh' ln' ic' ng' ni' lv' rl' rn' np' : BitVec 64) (te' nz' : BitVec 32)
    (par' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData)
    (lctxN' : List (BitVec 64)),
    par'.length = 16 ∧ np'.toNat ≤ nparams.toNat ∧ ni'.toNat ≤ 16 ∧
    ng'.toNat ≤ ngIdx0.toNat + 32 ∧
    LkDecodePreservesReach (H0, ext0) (H', ext')
      (bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te'
          (v2IndPosExtraMem st pool nparams indName ic' ngPfx ng' ni' par' ta
            (v2CtExtraMem st lparams origTy lv' rl' rn' nz' np' F)) mF → q ∈ mF) ∧
    (rc = 0#32 →
      rn' ≠ 0#64 ∧ (∃ rN, LiveNameIn H' rn' rN) ∧
      lv' ≠ 0#64 ∧ LiveLevelsIn H' lv' (lps.map LkLevel.param) ∧
      np' = nparams ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length),
        ∃ fid, LiveExprIn H' (par'[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H' lctxN' fid) ∧
      rl' ≠ 0#64 ∧ (∃ uR, LiveLevelIn H' rl' uR) ∧
      ic' ≠ 0#64 ∧ (∃ icE, LiveExprIn H' ic' icE)) ∧
    v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' envData td' lctxN'
      (bagAdd (v2CtOwnedBag par' np' rn' rl' ic' lv' ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName ic' ngPfx ng' ni' par' ta
        (v2CtExtraMem st lparams origTy lv' rl' rn' nz' np' F)) m'

/-- Exact WP spec of `lk_v2_ind_check_type(st)` (`24/32`, `0` leaks, `M = 0`, `fuel = 128`). -/
@[expose] def lkV2IndCheckTypeSpec (rt pool : BitVec 64) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0 : BitVec 64)
      (isNz0 tmpErr0 : BitVec 32) (params0 ta : List (BitVec 64))
      (H0 : LkHeapMap) (ext0 : AllocMap) (envData : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
      (lps : List LkName) (indNm pfxNm : LkName) (origTyE : LkExpr) (rest : Bag)
      (F : Mem 64 → Prop),
      let Rkeep := bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest)
      st + 192#64 ≠ 0#64 ∧ nparams.toNat ≤ 16 ∧ params0.length = 16 ∧ ta.length = 32 ∧
      ngIdx0.toNat + 32 ≤ 0xFFFFFFFF ∧
      LiveLpsIn H0 lparams lps ∧ HeapReach H0 (rcSupp Rkeep) lparams ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp rest) indName ∧
      LiveExprIn H0 origTy origTyE ∧ HeapReach H0 (rcSupp Rkeep) origTy ∧
      LiveNameIn H0 ngPfx pfxNm ∧
      v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H0 ext0 envData td0 []
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
          (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64 F)) m ∧
      ∀ (rc : BitVec 32) (m' : Mem 64),
        v2CheckTypePost st rt pool envRaw stRaw lparams nparams indName origTy ngPfx ngIdx0
          ta H0 ext0 envData lps rest F rc m' →
        Q (rc, ()) m'

/-- Helper closing `v2CheckTypePost` on any error code `rc ≠ 0#32` from a `v2IndTcPre` state. -/
private theorem v2_ct_err_post {st rt pool envRaw stRaw lparams nparams indName origTy ngPfx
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

/-- Small step helper for `lk_mk_rec_name` inside `lk_v2_ind_check_type`. -/
private theorem v2_ct_mk_rec_name_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm : BitVec 64}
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

/-- Small step helper for `lk_level_lparams_to_levels` inside `lk_v2_ind_check_type`. -/
private theorem v2_ct_lparams_to_levels_step {Γ : Env} {st rt pool envRaw stRaw lh ln lp : BitVec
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

/-- Small step helper for `lk_expr_mk_const` inside `lk_v2_ind_check_type`. -/
private theorem v2_ct_expr_mk_const_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm us : BitVec 64}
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
  have ⟨_, _, _, _, _, _, _, _, hInv, _, hFr, hm⟩ := hPre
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
  -- Lift `v2_ct_tcPre_of_heapStep` using a rebagged `hPre`? No, `hPre` has `nm` & `us` in rest,
  -- while `hle` only preserves `Rbase` (which contains `td.bag`, `envData.bag`, `lh`, `rest`)!
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, _, hSp, _, _⟩ := hPre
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
  have hLctx' : LiveLctxChainMemSafe H' lctxN lh :=
    v2_ct_lctx_mono_bag hle (fun q => by simp only [Rbase, bagAdd]; omega) hLctx
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext envData td
    F) :=
    fun q cc hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
      hSp q cc hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext envData td F) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by unfold v2IndTcSliceMem at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem; fperm h2
  exact hQ r H' m' hle hrE ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSp,
    hFr', hm''⟩

/-- Small step helper for `lk_expr_check_structural` over `v2IndTcPre`. -/
private theorem v2_ct_check_struct_step {Γ : Env} {st rt pool envRaw stRaw lh ln e : BitVec 64}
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

/-- Small step helper for `lk_level_is_never_zero` / `lk_level_normalizes_to_zero` over
`v2IndTcPre`. -/
private theorem v2_ct_level_unary_step {Γ : Env} {fn : Sym} {st rt pool envRaw stRaw lh ln u :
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

/-! ## 2. `lk_v2_ind_check_flags_and_elim` (`25/32`) -/

/-- Exact 18-cell footprint of `lk_v2_ind_check_flags_and_elim(st)` (`0` TC / `0` env touches!). -/
@[expose] def v2CfSliceMem (st rt pool lparams nparams indType indName ctors nctors resLvl
    elimLvl : BitVec 64) (isNz isImp isK hasPrj hasEta hasLE isRec : BitVec 32)
    (nindices : BitVec 64) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
  cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆
  cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
  cell64 (st + 120#64) elimLvl ⋆ cell (t := i32) (st + 136#64) isNz ⋆
  cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 144#64) isK ⋆
  cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
  cell (t := i32) (st + 156#64) hasLE ⋆ cell (t := i32) (st + 160#64) isRec ⋆
  cell64 (st + 216#64) nindices ⋆ F

theorem v2_cf_extFramed_upd {st rt pool lparams nparams indType indName ctors nctors resLvl
    el1 el2 : BitVec 64} {isNz i1 i2 k1 k2 p1 p2 e1 e2 l1 l2 r1 r2 : BitVec 32}
    {nindices : BitVec 64} {ext : AllocMap} {F : Mem 64 → Prop}
    (hFr : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvl el1 isNz i1 k1 p1 e1 l1 r1 nindices F)) :
    LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvl el2 isNz i2 k2 p2 e2 l2 r2 nindices F) := by
  have hDom : v2C1DomEq
      (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvl el1 isNz i1 k1 p1 e1 l1 r1 nindices F)
      (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvl el2 isNz i2 k2 p2 e2 l2 r2 nindices F) := by
    unfold v2CfSliceMem
    refine v2C1DomEq_sep ?_ (v2C1DomEq_refl _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_refl _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell32 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell32 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell32 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell32 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell32 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell32 _ _ _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_refl _)
    refine v2C1DomEq_sep ?_ (v2C1DomEq_cell64 _ _ _)
    exact v2C1DomEq_refl _
  intro q c hq m hm
  exact hDom q emp (fun mx hmx => hFr q c hq mx (by rw [sep_emp] at hmx; exact hmx)) m
    (by rw [sep_emp]; exact hm)

/-- Exact WP spec of `lk_v2_ind_check_flags_and_elim(st)` (`25/32`, `0` leaks, pigeonhole-bounded
`elim_level` search returning `.zero` or `.param nm`). -/
@[expose] def lkV2IndCheckFlagsSpec : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (rt pool lparams nparams indType indName ctors nctors resLvl : BitVec 64)
      (isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32) (nindices : BitVec 64)
      (H0 : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lps : List LkName) (indT : LkInductiveType) (indNm : LkName) (uRes : LkLevel)
      (F : Mem 64 → Prop),
      lps.Nodup ∧ nctors.toNat = indT.ctors.length ∧
      LiveLpsIn H0 lparams lps ∧ HeapReach H0 (rcSupp R) lparams ∧
      LkInductiveType.Realizes H0 LkPersistMap.empty indT indType ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp R) indName ∧
      LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
        indT.ctors ctors ∧ HeapReach H0 (rcSupp R) ctors ∧
      LiveLevelIn H0 resLvl uRes ∧ HeapReach H0 (rcSupp R) resLvl ∧
      v2HeapInv H0 R ∧
      LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvl 0#64 isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 nindices F) ∧
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
        v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
          resLvl 0#64 isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 nindices F) m ∧
      ∀ (rc : BitVec 32) (elimLvl' : BitVec 64) (isImp' isK' hasPrj' hasEta' hasLE' isRec' : BitVec
        32)
        (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr elimLvl') R) →
        (rc = 0#32 → elimLvl' ≠ 0#64 ∧
          ((elimLvl' = 1#64 ∧ LiveLevelIn H' elimLvl' .zero) ∨
            ∃ uNm, LiveLevelIn H' elimLvl' (.param uNm))) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
          v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
            resLvl elimLvl' isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' nindices F) m' →
        Q (rc, ()) m'

/-- Small step helper for `lk_level_normalizes_to_zero` on `v2CfSliceMem`. -/
private theorem v2_cf_norm_zero_step {Γ : Env}
    {st rt pool lparams nparams indType indName ctors nctors resLvl nindices : BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec : BitVec 32}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {uRes : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hInv0 : v2HeapInv H0 R) (hresL0 : LiveLevelIn H0 resLvl uRes)
    (hresLR0 : HeapReach H0 (rcSupp R) resLvl)
    (hFr : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvl 0#64 isNz isImp isK hasPrj hasEta hasLE isRec nindices F))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
        resLvl 0#64 isNz isImp isK hasPrj hasEta hasLE isRec nindices F) m)
    (hQ : ∀ (z : BitVec 32) (m' : Mem 64), (z = 0#32 ∨ z = 1#32 ∨ z = 2#32) →
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
        v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
          resLvl 0#64 isNz isImp isK hasPrj hasEta hasLE isRec nindices F) m' → Q (z, ()) m') :
    Γ "lk_level_normalizes_to_zero" [i64, i64] [i32] (rt, resLvl, ()) m Q (fun _ _ _ _ =>
      False) := by
  apply hNormZ
  exact ⟨H0, ext, R, uRes, v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
    resLvl 0#64 isNz isImp isK hasPrj hasEta hasLE isRec nindices F,
    hInv0, hFr, hresL0, hresLR0, hm, hQ⟩


/-! ### Stage Projectors for `lk_v2_ind_check_flags_and_elim` -/

private def v2CfSkipFlag (J : Cont [i32]) (e : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  e |> v2KGrpB0 (ts := [i32]) J (0#32, ()) |> v2KLet (ts := [i64]) (0#64, ()) |> v2KStore

private def v2CfAfterFlagsExpr (st rt : BitVec 64)
    (Jf1 Jf2 Jf3 Jf4 Jf5 : Cont [i32]) : Expr Val Cont [i32] :=
  lk_v2_ind_check_flags_and_elim_body Val Cont (st, ())
    |> v2KLoad (t := i64) rt
    |> v2CfSkipFlag Jf1 |> v2CfSkipFlag Jf2 |> v2CfSkipFlag Jf3
    |> v2CfSkipFlag Jf4 |> v2CfSkipFlag Jf5

private def v2CfStageBExpr (st rt ctors : BitVec 64)
    (Jf1 Jf2 Jf3 Jf4 Jf5 : Cont [i32]) (J1 : Cont []) : Expr Val Cont [i32] :=
  v2CfAfterFlagsExpr st rt Jf1 Jf2 Jf3 Jf4 Jf5
    |> v2KGrpB0 (ts := []) J1 ()
    |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) ctors

private def v2CfStageCExpr (st rt : BitVec 64)
    (Jf1 Jf2 Jf3 Jf4 Jf5 : Cont [i32]) (J1 : Cont []) (J2 : Cont [i64])
    (cs0 : BitVec 64) : Expr Val Cont [i32] :=
  v2CfStageBExpr st rt cs0 Jf1 Jf2 Jf3 Jf4 Jf5 J1
    |> v2KGrpB0 (ts := [i64]) J2 (cs0, ())

private def v2CfStageDExpr (st rt : BitVec 64)
    (Jf1 Jf2 Jf3 Jf4 Jf5 : Cont [i32]) (J1 : Cont []) (J2 : Cont [i64])
    (J3 J4 : Cont []) (cs0 : BitVec 64) : Expr Val Cont [i32] :=
  v2CfStageCExpr st rt Jf1 Jf2 Jf3 Jf4 Jf5 J1 J2 cs0
    |> v2KGrpB0 (ts := []) J3 () |> v2KGrpB0 (ts := []) J4 ()

/-- Stage D (`has_large_elim != 0` vs `lk_level_zero()`) of `lk_v2_ind_check_flags_and_elim`. -/
private theorem v2_cf_stageD_elim_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool lparams nparams indType indName ctors nctors resLvl cs0 : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRec1 : BitVec 32} {nindices : BitVec 64}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName} {F : Mem 64 → Prop}
    {Jf1 Jf2 Jf3 Jf4 Jf5 : Cont [i32]} {J1 : Cont []} {J2 : Cont [i64]} {J3 J4 : Cont []}
    {m9 : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hInL : Γ.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec)
    (hAppIdx : Γ.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hMkPar : Γ.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLvlZ : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hlpsNd : lps.Nodup) (hlps0 : LiveLpsIn H0 lparams lps)
    (hlpsR0 : HeapReach H0 (rcSupp R) lparams)
    (hInv0 : v2HeapInv H0 R)
    (hInv0_nil : v2HeapInv H0 (bagAdd (v2BagOfOptPtr 0#64) R))
    (hFr7 : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvl 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F))
    (hm9 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl 0#64
        isNz bImp bK bPrj bEta bLE isRec1 nindices F) m9)
    (hQ : ∀ (rc : BitVec 32) (elimLvl' : BitVec 64) (isImp' isK' hasPrj' hasEta' hasLE'
      isRec' : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr elimLvl') R) →
      (rc = 0#32 → elimLvl' ≠ 0#64 ∧
        ((elimLvl' = 1#64 ∧ LiveLevelIn H' elimLvl' .zero) ∨
          ∃ uNm, LiveLevelIn H' elimLvl' (.param uNm))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl elimLvl'
          isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' nindices F) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2CfStageDExpr st rt Jf1 Jf2 Jf3 Jf4 Jf5 J1 J2 J3 J4 cs0)
      m9 := by
  dsimp only [v2CfStageDExpr, v2CfStageCExpr, v2CfStageBExpr, v2CfAfterFlagsExpr, v2CfSkipFlag,
    v2KLet, v2KLoad, v2KStore, v2KGrpB0, lk_v2_ind_check_flags_and_elim_body, Blocks.get]
  -- Outer `if (st->has_large_elim != 0u) { ... } else { st->elim_level = lk_level_zero(); }`
  refine wp_join_group (ts := [])
    (fun _ m10 => ∃ (el : BitVec 64) (H1 : LkHeapMap),
      el ≠ 0#64 ∧ ((el = 1#64 ∧ LiveLevelIn H1 el .zero) ∨ ∃ uNm, LiveLevelIn H1 el (.param uNm)) ∧
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 ∧
      v2HeapInv H1 (bagAdd (v2BagOfOptPtr el) R) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
        v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl el
          isNz bImp bK bPrj bEta bLE isRec1 nindices F) m10)
    (fun _J6 _ m10 ⟨el, H1, helNe, helInfo, hle01, hInv1, hm10⟩ => by
      sym => fsteps; ftactic =>
        exact hQ 0#32 el bImp bK bPrj bEta bLE isRec1 H1 m10 hle01 hInv1
          (fun _ => ⟨helNe, helInfo⟩) hm10)
    (fun J6 hJ6 => by
      have hm9_le : (cell (t := i32) (st + 156#64) bLE ⋆
          (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
           cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
           cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 144#64) bK ⋆
           cell (t := i32) (st + 148#64) bPrj ⋆ cell (t := i32) (st + 152#64) bEta ⋆
           cell (t := i32) (st + 160#64) isRec1 ⋆ cell64 (st + 216#64) nindices ⋆ F)) m9 := by
        unfold v2CfSliceMem at hm9; fperm hm9
      by_cases hle0 : bLE = 0#32
      · subst hle0
        have hm9_k : (cell (t := i32) (st + 156#64) 0#32 ⋆ cell (t := i32) (st + 144#64) bK ⋆
            (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
             cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
             cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
             cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
             cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
             cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
             cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
             cell64 (st + 216#64) nindices ⋆ F)) m9 := by
          unfold v2CfSliceMem at hm9; fperm hm9
        have hm9_box : Unit → _ := fun () => hm9; clear hm9 hm9_le
        by_cases hk0 : bK = 0#32
        · subst hk0
          sym => fsteps; ftactic =>
            clear hm9_k
            have hm9 := hm9_box ()
            apply wp_call_of_spec; apply hLvlZ; dsimp only [vals, Arg.val, lkLevelZeroSpec]
            have hm9_el : (cell64 (st + 120#64) 0#64 ⋆
                (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                 cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                 cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
                 cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
                 cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
                 cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) bImp ⋆
                 cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
                 cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
                 cell (t := i32) (st + 160#64) isRec1 ⋆ cell64 (st + 216#64) nindices ⋆ F)) m9 := by
              unfold v2CfSliceMem at hm9; fperm hm9
            sym => fsteps; ftactic =>
              rename_i m10 hm10
              have hInv1 : v2HeapInv H0 (bagAdd (v2BagOfOptPtr 1#64) R) := by
                have hS := v2HeapInv_add_scalar (s := 1#64) hInv0 (Or.inr (by decide))
                have hEq : rcAdd1 R 1#64 = bagAdd (v2BagOfOptPtr 1#64) R := by
                  funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
                  rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
                  simp only [bagSingle]; split <;> omega
                exact hEq ▸ hS
              exact ⟨1#64, H0, by decide, Or.inl ⟨rfl, rfl⟩,
                LkHeapLeOn.refl _ H0, hInv1, by unfold v2CfSliceMem; fperm hm10⟩
        · sym => fsteps; ftactic =>
            exact hQ 13#32 0#64 bImp bK bPrj bEta 0#32 isRec1 H0 m9
              (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm9_box ())
      · have hm9_f : (cell (t := i32) (st + 156#64) bLE ⋆ cell (t := i32) (st + 140#64) bImp ⋆
            cell (t := i32) (st + 136#64) isNz ⋆ cell64 (st + 88#64) nctors ⋆
            cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 144#64) bK ⋆
            (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
             cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
             cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
             cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 112#64) resLvl ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 160#64) isRec1 ⋆
             cell (t := i32) (st + 148#64) bPrj ⋆ cell64 (st + 216#64) nindices ⋆ F)) m9 := by
          unfold v2CfSliceMem at hm9; fperm hm9
        have hm9_box : Unit → _ := fun () => hm9; clear hm9 hm9_le
        by_cases hI0 : bImp ≠ 0#32
        · sym => fsteps; ftactic =>
            exact hQ 13#32 0#64 bImp bK bPrj bEta bLE isRec1 H0 m9
              (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm9_box ())
        · have hI0' : bImp = 0#32 := Classical.not_not.mp hI0; subst hI0'
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := [])
              (fun _ mA => mA = m9)
              (fun _Jle _ mA hmA => by
                dsimp only [Blocks.get]; cases hmA; clear hm9_f
                have hm9 := hm9_box ()
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hMkNm; dsimp only [vals, Arg.val]
                  refine ⟨H0, ext, R, v2CfSliceMem st rt pool lparams nparams indType indName
                    ctors nctors resLvl 0#64 isNz 0#32 bK bPrj bEta bLE isRec1 nindices F,
                    by decide, hInv0, hFr7, hm9,
                    fun H1 m1 hle01 hInv1 hm1 => by
                      sym => fsteps; ftactic =>
                        have hInv1' : v2HeapInv H1 (bagAdd (v2BagOfOptPtr 0#64) R) := by
                          have hEq : R = bagAdd (v2BagOfOptPtr 0#64) R := by
                            funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
                          exact hEq ▸ hInv1
                        exact hQ 15#32 0#64 0#32 bK bPrj bEta bLE isRec1 H1 m1
                          hle01 hInv1' (fun h => by cases h) hm1,
                    fun uBase H1 m1 huNe hsub01 hInv1 huNm hm1 => ?_⟩
                  have huCand0 : LiveNameIn H1 uBase (v2ElimCandName 0) := huNm
                  have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 :=
                    hsub01.anti fun _ _ => trivial
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                    refine v2HeapInv_inc hInv1 (v2_liveName_liveObj huCand0)
                      (Or.inr (Or.inr (TwoZoneReach.root (by
                        simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)))) hm1
                      fun m2 hle12 hInv2 hm2 => ?_
                    let H2 := LkHeapMap.incAtN H1 uBase 1
                    have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
                      lkHeapLeOn_reach_trans hle01 (hle12.anti fun _ _ => trivial)
                    have huBase2 : LiveNameIn H2 uBase (v2ElimCandName 0) :=
                      liveNameIn_mono_on (hle12.anti fun _ _ => trivial)
                        v2Step
                        (TwoZoneReach.root (R := fun _ => True) trivial) huCand0
                    have hLh2 : LkLiveHeapInv rt H2 m2 :=
                      lkTwoZoneExt_to_liveHeapInv (by fperm hm2 :
                        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m2) hInv2.1.2.2.2.2.2.1
                    have hlps2 : LiveLpsIn H2 lparams lps :=
                      liveLpsIn_mono_on hle02 v2Step hlpsR0 hlps0
                    obtain ⟨target, hTgtLe, hTgtNotIn⟩ := v2_elimCand_exists_fresh lps
                    have hlpsLenLe := v2_liveLps_nodup_len_le hLh2 hlps2 hlpsNd
                    let invU : (BitVec 64 × BitVec 64 × LkHeapMap) → Mem 64 → Prop :=
                      fun ⟨uCur, idx, HI⟩ mI =>
                        1 ≤ idx.toNat ∧ idx.toNat ≤ target + 1 ∧
                        uCur ≠ 0#64 ∧ LiveNameIn HI uBase (v2ElimCandName 0) ∧
                        LiveNameIn HI uCur (v2ElimCandName (idx.toNat - 1)) ∧
                        LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HI ∧
                        v2HeapInv HI (bagAdd (v2BagOfOptPtr uCur) (bagAdd (v2BagOfOptPtr uBase) R))
                          ∧
                        (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆
                          v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
                            resLvl 0#64 isNz 0#32 bK bPrj bEta bLE isRec1 nindices F) mI
                    refine wp_while_record (ts := [i64, i64])
                      (α := BitVec 64 × BitVec 64 × LkHeapMap) (fun s => (s.1, s.2.1, ()))
                      (fun s => target + 1 - s.2.1.toNat) (fun _ => True) invU emp
                      (fun _L hL => hL (uBase, 1#64, H2) m2 trivial (by
                        rw [sep_emp]
                        have hInv2' : v2HeapInv H2 (bagAdd (v2BagOfOptPtr uBase) (bagAdd
                          (v2BagOfOptPtr uBase) R)) := by
                          have hEq : rcAdd1 (rcAdd1 R uBase) uBase =
                              bagAdd (v2BagOfOptPtr uBase) (bagAdd (v2BagOfOptPtr uBase) R) := by
                            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
                            rw [ite_eq_right huNe]; simp only [bagSingle]; split <;> omega
                          exact hEq ▸ hInv2
                        exact ⟨by decide, by simp, huNe, huBase2, huBase2, hle02, hInv2', hm2⟩))
                      fun _L ⟨uCur, idx, HI⟩ mI _ hmI ihU => ?_
                    rw [sep_emp] at hmI
                    rcases hmI with ⟨hidx1, hidxLe, huCNe, huBI, huCI, hle0I, hInvI, hmI⟩
                    dsimp only [Blocks.get]
                    have hlpsI : LiveLpsIn HI lparams lps :=
                      liveLpsIn_mono_on hle0I v2Step hlpsR0 hlps0
                    have hmI_p : (cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                        (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                         cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
                         cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
                         cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
                         cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
                         cell (t := i32) (st + 140#64) 0#32 ⋆ cell (t := i32) (st + 144#64) bK ⋆
                         cell (t := i32) (st + 148#64) bPrj ⋆ cell (t := i32) (st + 152#64) bEta ⋆
                         cell (t := i32) (st + 156#64) bLE ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
                         cell64 (st + 216#64) nindices ⋆ F)) mI := by
                      unfold v2CfSliceMem at hmI; fperm hmI
                    sym => fsteps; ftactic =>
                      clear hmI_p
                      have hLhI : LkLiveHeapInv rt HI mI :=
                        lkTwoZoneExt_to_liveHeapInv (by fperm hmI :
                          (LkTwoZoneExtInv rt HI LkPersistMap.empty ext ⋆ _) mI) hInvI.1.2.2.2.2.2.1
                      apply wp_call_of_spec; apply hInL; dsimp only [vals, Arg.val]
                      let RI := bagAdd (v2BagOfOptPtr uCur) (bagAdd (v2BagOfOptPtr uBase) R)
                      let HI_sub := UnivMpzBoundLeBase.lkHeapReachPart HI (rcSupp RI)
                      have hSub := v2HeapInv_strictSub hInvI
                      have hLePart : LkHeapLeOn (HeapReach HI (rcSupp RI)) HI HI_sub :=
                        fun p o hp hHI =>
                        ⟨o, by
                          unfold HI_sub UnivMpzBoundLeBase.lkHeapReachPart; rw [ite_eq_left hp]
                          exact hHI, rfl, rfl, rfl, rfl⟩
                      have hlpsR_I0 : HeapReach HI (rcSupp R) lparams :=
                        v2RMono hle0I hlpsR0
                      have hlpsR_I : HeapReach HI (rcSupp RI) lparams :=
                        heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, RI, bagAdd] at hq ⊢; omega) hlpsR_I0
                      have huCR_I : HeapReach HI (rcSupp RI) uCur := TwoZoneReach.root (by
                        simp only [rcSupp, RI, bagAdd, v2BagOfOptPtr]
                        rw [ite_eq_right huCNe]; simp only [bagSingle, ↓reduceIte]; omega)
                      refine ⟨HI_sub, rt, lps, v2ElimCandName (idx.toNat - 1),
                        UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLhI hSub.1,
                        UnivMpzBoundLeBase.lkNatPairCompat_of_liveHeapInv_sub hLhI hSub.1 hSub.2.1,
                        liveLpsIn_mono_on hLePart v2Step hlpsR_I hlpsI,
                        liveNameIn_mono_on hLePart v2Step huCR_I huCI, ?_⟩
                      clear hLhI
                      by_cases hMem : v2ElimCandName (idx.toNat - 1) ∈ lps
                      · rw [ite_eq_left hMem]
                        have hidxLt : idx.toNat ≤ target := Classical.byContradiction fun hge => by
                          have heq : idx.toNat - 1 = target := by omega
                          rw [heq] at hMem; exact hTgtNotIn hMem
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; apply hAppIdx; dsimp only [vals, Arg.val]
                          refine ⟨HI, ext, bagAdd (v2BagOfOptPtr uCur) (bagAdd (v2BagOfOptPtr uBase)
                            R),
                            v2ElimCandName 0, v2CfSliceMem st rt pool lparams nparams indType
                              indName
                              ctors nctors resLvl 0#64 isNz 0#32 bK bPrj bEta bLE isRec1 nindices F,
                            hInvI, hFr7, huBI, TwoZoneReach.root (by
                              simp only [rcSupp, bagAdd, v2BagOfOptPtr]
                              rw [ite_eq_right huNe]; simp only [bagSingle, ↓reduceIte]; omega),
                            hmI, fun nu HN mN hleIN hInvN hnuN hmN => ?_⟩
                          have hInvNs : v2HeapInv HN (rcAdd1 (bagAdd (v2BagOfOptPtr nu)
                              (bagAdd (v2BagOfOptPtr uBase) R)) uCur) := by
                            by_cases hnu0 : nu = 0#64
                            · subst hnu0; rw [ite_eq_left rfl] at hInvN
                              have hEq : bagAdd (v2BagOfOptPtr uCur) (bagAdd (v2BagOfOptPtr uBase)
                                R) =
                                  rcAdd1 (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr uBase)
                                    R)) uCur := by
                                funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ↓reduceIte,
                                  bagEmpty]
                                rw [ite_eq_right huCNe]; simp only [bagSingle]; split <;> omega
                              exact hEq ▸ hInvN
                            · rw [ite_eq_right hnu0] at hInvN
                              have hEq : rcAdd1 (bagAdd (v2BagOfOptPtr uCur) (bagAdd (v2BagOfOptPtr
                                uBase) R)) nu =
                                  rcAdd1 (bagAdd (v2BagOfOptPtr nu) (bagAdd (v2BagOfOptPtr uBase)
                                    R)) uCur := by
                                funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
                                rw [ite_eq_right hnu0, ite_eq_right huCNe]; simp only [bagSingle]
                                split <;> split <;> omega
                              exact hEq ▸ hInvN
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine v2HeapInv_dec hFr7 hInvNs hmN fun _ HD mD hleND _ hInvD hmD => ?_
                          have hle0D : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HD :=
                            lkHeapLeOn_reach_trans hle0I (lkHeapLeOn_reach_trans
                              (hleIN.anti fun p hp => heapReach_mono_roots
                                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                              (hleND.anti fun p hp => heapReach_mono_roots
                                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
                          by_cases hnu0 : nu = 0#64
                          · subst hnu0
                            have hInvDs : v2HeapInv HD (rcAdd1 R uBase) := by
                              have hEq : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr uBase)
                                R) = rcAdd1 R uBase := by
                                funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ↓reduceIte,
                                  bagEmpty]
                                rw [ite_eq_right huNe]; simp only [bagSingle]; split <;> omega
                              exact hEq ▸ hInvD
                            sym => fsteps; ftactic =>
                              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                              refine v2HeapInv_dec hFr7 hInvDs hmD fun _ HD2 mD2 hleDD2 _ hInvD2
                                hmD2 => ?_
                              sym => fsteps; ftactic =>
                                have hInvD2' : v2HeapInv HD2 (bagAdd (v2BagOfOptPtr 0#64) R) := by
                                  have hEq : R = bagAdd (v2BagOfOptPtr 0#64) R := by
                                    funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte,
                                      bagEmpty]; omega
                                  exact hEq ▸ hInvD2
                                exact hQ 15#32 0#64 0#32 bK bPrj bEta bLE isRec1 HD2 mD2
                                  (lkHeapLeOn_reach_trans hle0D hleDD2) hInvD2' (fun h => by
                                    cases h) hmD2
                          · have hleIN_b : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr
                              uBase) R))) HI HN :=
                              hleIN.anti fun p hp => heapReach_mono_roots
                                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                            have hleND_b : LkHeapLeOn (HeapReach HN (rcSupp (bagAdd (v2BagOfOptPtr
                              uBase) R))) HN HD :=
                              hleND.anti fun p hp => heapReach_mono_roots
                                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                            have huBD : LiveNameIn HD uBase (v2ElimCandName 0) :=
                              liveNameIn_mono_on (lkHeapLeOn_reach_trans hleIN_b hleND_b)
                                v2Step (TwoZoneReach.root (by
                                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]
                                  rw [ite_eq_right huNe]; simp only [bagSingle,
                                    ↓reduceIte]; omega)) huBI
                            have hnuD : LiveNameIn HD nu (v2ElimCandName idx.toNat) := by
                              have h1 := hnuN hnu0
                              have hEqC : (v2ElimCandName 0).appendAfter ((95 : UInt8) ::
                                lkNatDecBytes idx.toNat) =
                                  v2ElimCandName idx.toNat := by
                                cases h : idx.toNat with | zero => omega | succ k => rfl
                              rw [hEqC] at h1
                              exact liveNameIn_mono_on hleND v2Step
                                (TwoZoneReach.root (by
                                  simp only [rcSupp, bagAdd, v2BagOfOptPtr]
                                  rw [ite_eq_right hnu0]; simp only [bagSingle,
                                    ↓reduceIte]; omega)) h1
                            have hidxP1 : (idx + 1#64).toNat = idx.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            sym => fsteps; ftactic =>
                              exact ihU (nu, idx + 1#64, HD) mD (by
                                dsimp only; rw [hidxP1]; omega) trivial
                                (by rw [sep_emp]; exact ⟨by rw [hidxP1]; omega, by
                                  rw [hidxP1]; omega,
                                  hnu0, huBD, by rw [hidxP1]; simpa using hnuD, hle0D, hInvD, hmD⟩)
                      · rw [ite_eq_right hMem]
                        have hInvFs : v2HeapInv HI (rcAdd1 (bagAdd (v2BagOfOptPtr uCur) R)
                          uBase) := by
                          have hEq : bagAdd (v2BagOfOptPtr uCur) (bagAdd (v2BagOfOptPtr uBase) R) =
                              rcAdd1 (bagAdd (v2BagOfOptPtr uCur) R) uBase := by
                            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
                            rw [ite_eq_right huNe]; simp only [bagSingle]; split <;> omega
                          exact hEq ▸ hInvI
                        sym => fsteps; ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine v2HeapInv_dec hFr7 hInvFs hmI fun _ HD mD hleFD _ hInvD hmD => ?_
                          have hle0D : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HD :=
                            lkHeapLeOn_reach_trans hle0I (hleFD.anti fun p hp =>
                              heapReach_mono_roots
                              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                          have huFNmD : LiveNameIn HD uCur (v2ElimCandName (idx.toNat - 1)) :=
                            liveNameIn_mono_on hleFD v2Step
                              (TwoZoneReach.root (by
                                simp only [rcSupp, bagAdd, v2BagOfOptPtr]
                                rw [ite_eq_right huCNe]; simp only [bagSingle,
                                  ↓reduceIte]; omega)) huCI
                          have hInvDs : v2HeapInv HD (rcAdd1 R uCur) := by
                            have hEq : bagAdd (v2BagOfOptPtr uCur) R = rcAdd1 R uCur := by
                              funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
                              rw [ite_eq_right huCNe]; simp only [bagSingle]; split <;> omega
                            exact hEq ▸ hInvD
                          apply wp_call_of_spec; apply hMkPar; dsimp only [vals, Arg.val]
                          refine ⟨HD, ext, R, v2ElimCandName (idx.toNat - 1),
                            v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
                              resLvl 0#64 isNz 0#32 bK bPrj bEta bLE isRec1 nindices F,
                            hInvDs, hFr7, huFNmD, hmD, fun el HP mP hleDP hInvP helL hmP => ?_⟩
                          have hle0P := lkHeapLeOn_reach_trans hle0D hleDP
                          by_cases hel0 : el = 0#64
                          · subst hel0; rw [ite_eq_left rfl] at hInvP
                            have hInvP' : v2HeapInv HP (bagAdd (v2BagOfOptPtr 0#64) R) := by
                              have hEq : R = bagAdd (v2BagOfOptPtr 0#64) R := by
                                funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte,
                                  bagEmpty]; omega
                              exact hEq ▸ hInvP
                            sym => fsteps; ftactic =>
                              exact hQ 15#32 0#64 0#32 bK bPrj bEta bLE isRec1 HP mP
                                hle0P hInvP' (fun h => by cases h) hmP
                          · rw [ite_eq_right hel0] at hInvP
                            have hInvP' : v2HeapInv HP (bagAdd (v2BagOfOptPtr el) R) := by
                              have hEq : rcAdd1 R el = bagAdd (v2BagOfOptPtr el) R := by
                                funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
                                rw [ite_eq_right hel0]; simp only [bagSingle]; split <;> omega
                              exact hEq ▸ hInvP
                            have hmP_el : (cell64 (st + 120#64) 0#64 ⋆
                                (LkTwoZoneExtInv rt HP LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                                 cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                                 cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
                                 cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
                                 cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
                                 cell (t := i32) (st + 136#64) isNz ⋆ cell (t :=
                                   i32) (st + 140#64) 0#32 ⋆
                                 cell (t := i32) (st + 144#64) bK ⋆ cell (t :=
                                   i32) (st + 148#64) bPrj ⋆
                                 cell (t := i32) (st + 152#64) bEta ⋆ cell (t :=
                                   i32) (st + 156#64) bLE ⋆
                                 cell (t := i32) (st + 160#64) isRec1 ⋆
                                   cell64 (st + 216#64) nindices ⋆ F)) mP := by
                              unfold v2CfSliceMem at hmP; fperm hmP
                            sym => fsteps; ftactic =>
                              rename_i mP2 hmP2
                              exact ⟨el, HP, hel0, Or.inr ⟨_, helL hel0⟩,
                                hle0P, hInvP', by unfold v2CfSliceMem; fperm hmP2⟩)
              (fun Jle hJle => by
                by_cases hnz0 : isNz = 0#32
                · subst hnz0
                  by_cases hgt1 : (1#64 : BitVec 64).ult nctors = true
                  · sym => fsteps; ftactic =>
                      exact hQ 13#32 0#64 0#32 bK bPrj bEta bLE isRec1 H0 m9
                        (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm9_box ())
                  · have hgt1F : (1#64 : BitVec 64).ult nctors = false := Bool.eq_false_iff.mpr hgt1
                    by_cases hnc1 : nctors = 1#64 ∧ bEta = 0#32 ∧ bK = 0#32
                    · rcases hnc1 with ⟨rfl, rfl, rfl⟩
                      sym => fsteps; ftactic =>
                        exact hQ 13#32 0#64 0#32 0#32 bPrj 0#32 bLE isRec1 H0 m9
                          (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm9_box ())
                    · by_cases h1 : nctors = 1#64
                      · subst h1
                        by_cases he0 : bEta = 0#32
                        · subst he0
                          have hkNe : bK ≠ 0#32 := fun h => hnc1 ⟨rfl, rfl, h⟩
                          sym => fsteps; ftactic => rfl
                        · sym => fsteps; ftactic => rfl
                      · sym => fsteps; ftactic => rfl
                · sym => fsteps; ftactic => rfl))

/-- Stage C (`has_projs` / `has_eta` + `is_k`) of `lk_v2_ind_check_flags_and_elim`. -/
private theorem v2_cf_stageC_projs_k_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool lparams nparams indType indName ctors nctors resLvl cs0 : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRec1 : BitVec 32} {nindices : BitVec 64}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName}
    {ctorList : List LkConstructor} {uRes : LkLevel} {F : Mem 64 → Prop}
    {Jf1 Jf2 Jf3 Jf4 Jf5 : Cont [i32]} {J1 : Cont []} {J2 : Cont [i64]} {m7 : Mem 64}
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hInL : Γ.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec)
    (hAppIdx : Γ.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hMkPar : Γ.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLvlZ : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hlpsNd : lps.Nodup) (hnctors : nctors.toNat = ctorList.length)
    (hlps0 : LiveLpsIn H0 lparams lps) (hlpsR0 : HeapReach H0 (rcSupp R) lparams)
    (hctors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hresL0 : LiveLevelIn H0 resLvl uRes) (hresLR0 : HeapReach H0 (rcSupp R) resLvl)
    (hInv0 : v2HeapInv H0 R) (hInv0_nil : v2HeapInv H0 (bagAdd (v2BagOfOptPtr 0#64) R))
    (hFr7 : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvl 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F))
    (hm7 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl 0#64
        isNz bImp bK bPrj bEta bLE isRec1 nindices F) m7)
    (hQ : ∀ (rc : BitVec 32) (elimLvl' : BitVec 64) (isImp' isK' hasPrj' hasEta' hasLE'
      isRec' : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr elimLvl') R) →
      (rc = 0#32 → elimLvl' ≠ 0#64 ∧
        ((elimLvl' = 1#64 ∧ LiveLevelIn H' elimLvl' .zero) ∨
          ∃ uNm, LiveLevelIn H' elimLvl' (.param uNm))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl elimLvl'
          isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' nindices F) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2CfStageCExpr st rt Jf1 Jf2 Jf3 Jf4 Jf5 J1 J2 cs0) m7 := by
  dsimp only [v2CfStageCExpr, v2CfStageBExpr, v2CfAfterFlagsExpr, v2CfSkipFlag,
    v2KLet, v2KLoad, v2KStore, v2KGrpB0, lk_v2_ind_check_flags_and_elim_body, Blocks.get]
  refine wp_join_group (ts := [])
    (fun _ m8 => (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl 0#64
        isNz bImp bK bPrj bEta bLE isRec1 nindices F) m8)
    (fun J3 _ m8 hm8 => by
      refine wp_join_group (ts := [])
        (fun _ m9 => (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
          v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl 0#64
            isNz bImp bK bPrj bEta bLE isRec1 nindices F) m9)
        (fun J4 _ m9 hm9 =>
          v2_cf_stageD_elim_wp (Jf1 := Jf1) (Jf2 := Jf2) (Jf3 := Jf3) (Jf4 := Jf4) (Jf5 := Jf5)
            (J1 := J1) (J2 := J2) (J3 := J3) (J4 := J4) (cs0 := cs0)
            hInc hDec hMkNm hInL hAppIdx hMkPar hLvlZ hlpsNd hlps0 hlpsR0 hInv0 hInv0_nil hFr7 hm9
              hQ)
        (fun J4 hJ4 => by
          have hm8_k : (cell (t := i32) (st + 144#64) bK ⋆ cell64 (st + 112#64) resLvl ⋆
              cell64 (st + 88#64) nctors ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 48#64) nparams ⋆
              (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
               cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
               cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆
               cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
               cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 148#64) bPrj ⋆
               cell (t := i32) (st + 152#64) bEta ⋆ cell (t := i32) (st + 156#64) bLE ⋆
               cell (t := i32) (st + 160#64) isRec1 ⋆ cell64 (st + 216#64) nindices ⋆ F)) m8 := by
            unfold v2CfSliceMem at hm8; fperm hm8
          have hm8_box : Unit → _ := fun () => hm8; clear hm8
          by_cases hk0 : bK = 0#32
          · subst hk0; sym => fsteps; ftactic => exact hm8_box ()
          · sym => fsteps; ftactic =>
              clear hm8_k
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine v2_cf_norm_zero_step hNormZ hInv0 hresL0 hresLR0 hFr7 (hm8_box ()) fun nz m8a
                hnz hm8a => ?_
              rcases hnz with rfl | rfl | rfl
              · sym => fsteps; ftactic =>
                  exact hQ 13#32 0#64 bImp bK bPrj bEta bLE isRec1 H0 m8a
                    (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) hm8a
              · have hm8a_c : (cell64 (st + 88#64) nctors ⋆ cell64 (st + 80#64) ctors ⋆
                    (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                     cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                     cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
                     cell64 (st + 64#64) indName ⋆ cell64 (st + 112#64) resLvl ⋆
                     cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
                     cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 144#64) bK ⋆
                     cell (t := i32) (st + 148#64) bPrj ⋆ cell (t := i32) (st + 152#64) bEta ⋆
                     cell (t := i32) (st + 156#64) bLE ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
                     cell64 (st + 216#64) nindices ⋆ F)) m8a := by
                  unfold v2CfSliceMem at hm8a; fperm hm8a
                have hm8a_box : Unit → _ := fun () => hm8a; clear hm8a
                by_cases hnc1 : nctors = 1#64
                · subst hnc1
                  cases ctorList with
                  | nil => simp at hnctors
                  | cons c0 restC =>
                    rcases hctors0 with ⟨c0P, _, hcCons, ⟨_, ct0P, hcCtor0, _, hct0Live⟩, _⟩
                    have hLh8a : LkLiveHeapInv rt H0 m8a :=
                      lkTwoZoneExt_to_liveHeapInv (by have hm := hm8a_box (); fperm hm :
                        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ _) m8a) hInv0.1.2.2.2.2.2.1
                    have ⟨_, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by
                      simp) (by simp)
                    have ⟨_, _, hGetTy0, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor0 (k := 1) (by
                      simp) (by simp)
                    sym => fsteps; ftactic =>
                      clear hm8a_c
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine hGetC0 (by decide) m8a hLh8a _ _ ?_
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hCty; dsimp only [vals, Arg.val]
                        refine hGetTy0 m8a hLh8a _ _ ?_
                        let invK : (BitVec 64 × BitVec 64 × LkExpr) → Mem 64 → Prop :=
                          fun ⟨ct, k, ctE⟩ mK => mK = m8a ∧ LiveExprIn H0 ct ctE
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_while_record (ts := [i64, i64])
                            (α := BitVec 64 × BitVec 64 × LkExpr) (fun s => (s.1, s.2.1, ()))
                            (fun s => v2ForallArity s.2.2) (fun _ => True) invK emp
                            (fun _L hL => hL (ct0P, 0#64, c0.type) m8a trivial (by
                              rw [sep_emp]; exact ⟨rfl, hct0Live⟩))
                            fun _L ⟨ct, k, ctE⟩ mK _ hmK ihK => ?_
                          rw [sep_emp] at hmK; rcases hmK with ⟨hmKe, hctL⟩; cases hmKe
                          dsimp only [Blocks.get]
                          obtain ⟨_, hctNs, tagC, _, hTagC, _, hFor7C⟩ := v2_pos_expr_info (rt :=
                            rt) hctL
                          apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val,
                            lkIsScalarSpec]
                          rw [ite_eq_right (by rw [hctNs]; decide)]
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine hTagC m8a hLh8a _ _ ?_
                            by_cases h7 : tagC = 7
                            · subst h7
                              obtain ⟨unC, domC, bodyC, biC, _, _, bPC, rfl, _, _, hbLC, _, _, _, _,
                                hGetBC⟩ := hFor7C rfl
                              have hmK_np : (cell64 (st + 48#64) nparams ⋆
                                  (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                                   cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                                   cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆
                                   cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) 1#64 ⋆
                                   cell64 (st + 112#64) resLvl ⋆ cell64 (st + 120#64) 0#64 ⋆
                                   cell (t := i32) (st + 136#64) isNz ⋆ cell (t :=
                                     i32) (st + 140#64) bImp ⋆
                                   cell (t := i32) (st + 144#64) bK ⋆ cell (t :=
                                     i32) (st + 148#64) bPrj ⋆
                                   cell (t := i32) (st + 152#64) bEta ⋆ cell (t :=
                                     i32) (st + 156#64) bLE ⋆
                                   cell (t := i32) (st + 160#64) isRec1 ⋆
                                     cell64 (st + 216#64) nindices ⋆ F)) m8a := by
                                have hm := hm8a_box (); unfold v2CfSliceMem at hm; fperm hm
                              by_cases hlt : k.ult nparams = true
                              · sym => fsteps; ftactic =>
                                  clear hmK_np
                                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                  refine hGetBC m8a hLh8a _ _ ?_
                                  sym => fsteps; ftactic =>
                                    exact ihK (bPC, k + 1#64, bodyC) m8a
                                      (by dsimp only [v2ForallArity]; omega) trivial
                                      (by rw [sep_emp]; exact ⟨rfl, hbLC⟩)
                              · have hltF : k.ult nparams = false := Bool.eq_false_iff.mpr hlt
                                sym => fsteps; ftactic =>
                                  exact hQ 13#32 0#64 bImp bK bPrj bEta bLE isRec1 H0 m8a
                                    (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by
                                      cases h) (hm8a_box ())
                            · have hne7 : BitVec.ofNat 32 tagC ≠ 7#32 := fun h => h7 (by
                                have := congrArg BitVec.toNat h; simp at this; omega)
                              sym => fsteps; ftactic => exact hm8a_box ()
                · sym => fsteps; ftactic =>
                    exact hQ 13#32 0#64 bImp bK bPrj bEta bLE isRec1 H0 m8a
                      (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm8a_box ())
              · sym => fsteps; ftactic =>
                  exact hQ 15#32 0#64 bImp bK bPrj bEta bLE isRec1 H0 m8a
                    (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) hm8a))
    (fun J3 hJ3 => by
      have hm7_p : (cell (t := i32) (st + 148#64) bPrj ⋆ cell (t := i32) (st + 152#64) bEta ⋆
          cell64 (st + 88#64) nctors ⋆ cell64 (st + 216#64) nindices ⋆
          cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 160#64) isRec1 ⋆
          (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
           cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 112#64) resLvl ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 144#64) bK ⋆
           cell (t := i32) (st + 156#64) bLE ⋆ F)) m7 := by
        unfold v2CfSliceMem at hm7; fperm hm7
      have hm7_box : Unit → _ := fun () => hm7; clear hm7
      by_cases hp0 : bPrj = 0#32
      · subst hp0
        by_cases he0 : bEta = 0#32
        · subst he0; sym => fsteps; ftactic => exact hm7_box ()
        · sym => fsteps; ftactic =>
            exact hQ 13#32 0#64 bImp bK 0#32 bEta bLE isRec1 H0 m7
              (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm7_box ())
      · by_cases hok1 : nctors = 1#64 ∧ nindices = 0#64 ∧ bImp = 0#32
        · rcases hok1 with ⟨rfl, rfl, rfl⟩
          by_cases hbad2 : bEta ≠ 0#32 ∧ isRec1 ≠ 0#32
          · rcases hbad2 with ⟨heNe, hrNe⟩
            sym => fsteps; ftactic =>
              exact hQ 13#32 0#64 0#32 bK bPrj bEta bLE isRec1 H0 m7
                (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm7_box ())
          · by_cases he0 : bEta = 0#32
            · subst he0; sym => fsteps; ftactic => exact hm7_box ()
            · have hr0 : isRec1 = 0#32 := Classical.byContradiction fun h => hbad2 ⟨he0, h⟩
              subst hr0; sym => fsteps; ftactic => exact hm7_box ()
        · by_cases hnc : nctors = 1#64
          · subst hnc
            by_cases hni : nindices = 0#64
            · subst hni
              have hiNe : bImp ≠ 0#32 := fun h => hok1 ⟨rfl, rfl, h⟩
              sym => fsteps; ftactic =>
                exact hQ 13#32 0#64 bImp bK bPrj bEta bLE isRec1 H0 m7
                  (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm7_box ())
            · sym => fsteps; ftactic =>
                exact hQ 13#32 0#64 bImp bK bPrj bEta bLE isRec1 H0 m7
                  (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm7_box ())
          · sym => fsteps; ftactic =>
              exact hQ 13#32 0#64 bImp bK bPrj bEta bLE isRec1 H0 m7
                (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) (hm7_box ()))

/-- Stage B (`is_rec` outer/inner ctor loops) of `lk_v2_ind_check_flags_and_elim`. -/
private theorem v2_cf_stageB_isrec_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool lparams nparams indType indName ctors nctors resLvl : BitVec 64}
    {isNz bImp bK bPrj bEta bLE isRec0 : BitVec 32} {nindices : BitVec 64}
    {H0 : LkHeapMap} {ext : AllocMap} {R : Bag} {lps : List LkName}
    {ctorList : List LkConstructor} {indNm : LkName} {uRes : LkLevel} {F : Mem 64 → Prop}
    {Jf1 Jf2 Jf3 Jf4 Jf5 : Cont [i32]} {J1 : Cont []} {m6 : Mem 64}
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hOcc : Γ.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hInL : Γ.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec)
    (hAppIdx : Γ.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hMkPar : Γ.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLvlZ : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hlpsNd : lps.Nodup) (hnctors : nctors.toNat = ctorList.length)
    (hlps0 : LiveLpsIn H0 lparams lps) (hlpsR0 : HeapReach H0 (rcSupp R) lparams)
    (hindNm0 : LiveNameIn H0 indName indNm) (hindNmR0 : HeapReach H0 (rcSupp R) indName)
    (hctors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hctorsR0 : HeapReach H0 (rcSupp R) ctors)
    (hresL0 : LiveLevelIn H0 resLvl uRes) (hresLR0 : HeapReach H0 (rcSupp R) resLvl)
    (hInv0 : v2HeapInv H0 R) (hInv0_nil : v2HeapInv H0 (bagAdd (v2BagOfOptPtr 0#64) R))
    (hFr0 : LkExtFramed ext (v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
      resLvl 0#64 isNz bImp bK bPrj bEta bLE isRec0 nindices F))
    (hm6 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl 0#64
        isNz bImp bK bPrj bEta bLE isRec0 nindices F) m6)
    (hQ : ∀ (rc : BitVec 32) (elimLvl' : BitVec 64) (isImp' isK' hasPrj' hasEta' hasLE'
      isRec' : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      v2HeapInv H' (bagAdd (v2BagOfOptPtr elimLvl') R) →
      (rc = 0#32 → elimLvl' ≠ 0#64 ∧
        ((elimLvl' = 1#64 ∧ LiveLevelIn H' elimLvl' .zero) ∨
          ∃ uNm, LiveLevelIn H' elimLvl' (.param uNm))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors resLvl elimLvl'
          isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' nindices F) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2CfStageBExpr st rt ctors Jf1 Jf2 Jf3 Jf4 Jf5 J1) m6 := by
  dsimp only [v2CfStageBExpr, v2CfAfterFlagsExpr, v2CfSkipFlag,
    v2KLet, v2KLoad, v2KStore, v2KGrpB0, lk_v2_ind_check_flags_and_elim_body, Blocks.get]
  refine wp_join_group (ts := [i64])
      (fun _ m7 => ∃ isRec1 : BitVec 32,
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
          v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
            resLvl 0#64 isNz bImp bK bPrj bEta bLE isRec1 nindices F) m7)
      (fun J2 x m7 ⟨isRec1, hm7⟩ => by
        have hFr7 := v2_cf_extFramed_upd (el2 := 0#64) (i2 := bImp) (k2 := bK)
          (p2 := bPrj) (e2 := bEta) (l2 := bLE) (r2 := isRec1) hFr0
        exact v2_cf_stageC_projs_k_wp (Jf1 := Jf1) (Jf2 := Jf2) (Jf3 := Jf3) (Jf4 := Jf4)
          (Jf5 := Jf5) (J1 := J1) (J2 := J2) (cs0 := x.1)
          hNormZ hScal hGet hCty hTag hInc hDec hMkNm hInL hAppIdx hMkPar hLvlZ
          hlpsNd hnctors hlps0 hlpsR0 hctors0 hresL0 hresLR0 hInv0 hInv0_nil hFr7 hm7 hQ)
      (fun J2 hJ2 => by
        let invO : (BitVec 64 × List LkConstructor × BitVec 32) → Mem 64 → Prop :=
          fun ⟨cs, remC, isRecI⟩ mI =>
            LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty) remC
              cs ∧
            HeapReach H0 (rcSupp R) cs ∧
            (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
              v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
                resLvl 0#64 isNz bImp bK bPrj bEta bLE isRecI nindices F) mI
        refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkConstructor × BitVec 32)
          (fun s => (s.1, ())) (fun s => s.2.1.length) (fun _ => True) invO emp
          (fun _L hL => hL (ctors, ctorList, isRec0) m6 trivial (by
            rw [sep_emp]; exact ⟨hctors0, hctorsR0, hm6⟩))
          fun _L ⟨cs, remC, isRecI⟩ mI _ hmI ihO => ?_
        rw [sep_emp] at hmI; rcases hmI with ⟨hcsL, hcsR, hmI⟩
        dsimp only [Blocks.get]
        apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
        cases remC with
        | nil =>
          have hcs1 : cs = 1#64 := hcsL; subst hcs1
          rw [ite_eq_left (by decide)]
          sym => fsteps; ftactic => exact ⟨isRecI, hmI⟩
        | cons c0 restC =>
          rcases hcsL with ⟨c0P, tlP, hcCons, ⟨_, ct0P, hcCtor0, _, hct0Live⟩, htlLive⟩
          rw [ite_eq_right (by rw [hcCons.2.1]; decide)]
          have hLhI : LkLiveHeapInv rt H0 mI :=
            lkTwoZoneExt_to_liveHeapInv (by fperm hmI : (LkTwoZoneExtInv rt H0 LkPersistMap.empty
              ext ⋆ _) mI)
              hInv0.1.2.2.2.2.2.1
          have ⟨hedC0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by
            simp)
          have ⟨hedTl, _, _, hGetTl⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by
            simp)
          have ⟨hedTy0, _, hGetTy0, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor0 (k := 1) (by
            simp) (by simp)
          have hct0R : HeapReach H0 (rcSupp R) ct0P := TwoZoneReach.step (TwoZoneReach.step hcsR
            hedC0) hedTy0
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine hGetC0 (by decide) mI hLhI _ _ ?_
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hCty; dsimp only [vals, Arg.val]
              refine hGetTy0 mI hLhI _ _ ?_
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (ts := [i64])
                  (fun _ mA => ∃ isRecA : BitVec 32,
                    (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                      v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
                        resLvl 0#64 isNz bImp bK bPrj bEta bLE isRecA nindices F) mA)
                  (fun _Jin _ mA ⟨isRecA, hmA⟩ => by
                    have hmA_r : (cell (t := i32) (st + 160#64) isRecA ⋆
                        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                         cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                         cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
                         cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
                         cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
                         cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
                         cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 144#64) bK ⋆
                         cell (t := i32) (st + 148#64) bPrj ⋆ cell (t := i32) (st + 152#64) bEta ⋆
                         cell (t := i32) (st + 156#64) bLE ⋆ cell64 (st + 216#64) nindices ⋆
                           F)) mA := by
                      unfold v2CfSliceMem at hmA; fperm hmA
                    have hmA_box : Unit → _ := fun () => hmA; clear hmA
                    by_cases hr0 : isRecA = 0#32
                    · subst hr0
                      have hLhA : LkLiveHeapInv rt H0 mA :=
                        lkTwoZoneExt_to_liveHeapInv (by have hm := hmA_box (); fperm hm :
                          (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ _) mA) hInv0.1.2.2.2.2.2.1
                      sym => fsteps; ftactic =>
                        clear hmA_r
                        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                        refine hGetTl (by decide) mA hLhA _ _ ?_
                        sym => fsteps; ftactic =>
                          exact ihO (tlP, restC, 0#32) mA (by simp) trivial
                            (by rw [sep_emp]; exact ⟨htlLive, TwoZoneReach.step hcsR hedTl,
                              hmA_box ()⟩)
                    · sym => fsteps; ftactic => exact ⟨isRecA, hmA_box ()⟩)
                  (fun Jin hJin => by
                    let invT : (BitVec 64 × LkExpr) → Mem 64 → Prop :=
                      fun ⟨t, tE⟩ mT =>
                        LiveExprIn H0 t tE ∧ HeapReach H0 (rcSupp R) t ∧
                        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                          v2CfSliceMem st rt pool lparams nparams indType indName ctors nctors
                            resLvl 0#64 isNz bImp bK bPrj bEta bLE isRecI nindices F) mT
                    refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkExpr)
                      (fun s => (s.1, ())) (fun s => v2ForallArity s.2) (fun _ => True) invT emp
                      (fun _L hL => hL (ct0P, c0.type) mI trivial (by
                        rw [sep_emp]; exact ⟨hct0Live, hct0R, hmI⟩))
                      fun _L ⟨t, tE⟩ mT _ hmT ihT => ?_
                    rw [sep_emp] at hmT; rcases hmT with ⟨htL, htR, hmT⟩
                    dsimp only [Blocks.get]
                    obtain ⟨_, htNs, tagT, _, hTagT, _, hFor7T⟩ := v2_pos_expr_info (rt := rt) htL
                    have hLhT : LkLiveHeapInv rt H0 mT :=
                      lkTwoZoneExt_to_liveHeapInv (by fperm hmT : (LkTwoZoneExtInv rt H0
                        LkPersistMap.empty ext ⋆ _) mT)
                        hInv0.1.2.2.2.2.2.1
                    apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
                    rw [ite_eq_right (by rw [htNs]; decide)]
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                      refine hTagT mT hLhT _ _ ?_
                      by_cases h7 : tagT = 7
                      · subst h7
                        obtain ⟨unT, domT, bodyT, biT, _, dPT, bPT, rfl, _, hdLT, hbLT, _, hedD,
                          hedB, hGetD, hGetB⟩ := hFor7T rfl
                        have hmT_o : (cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆
                            (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                             cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
                             cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
                             cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
                             cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
                             cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 144#64) bK ⋆
                             cell (t := i32) (st + 148#64) bPrj ⋆ cell (t :=
                               i32) (st + 152#64) bEta ⋆
                             cell (t := i32) (st + 156#64) bLE ⋆ cell (t :=
                               i32) (st + 160#64) isRecI ⋆
                             cell64 (st + 216#64) nindices ⋆ F)) mT := by
                          unfold v2CfSliceMem at hmT; fperm hmT
                        sym => fsteps; ftactic =>
                          clear hmT_o
                          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                          refine hGetD mT hLhT _ _ ?_
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hOcc; dsimp only [vals, Arg.val]
                            have hFrT := v2_cf_extFramed_upd (el2 := 0#64) (i2 := bImp) (k2 := bK)
                              (p2 := bPrj) (e2 := bEta) (l2 := bLE) (r2 := isRecI) hFr0
                            refine ⟨H0, ext, R, indNm, domT, v2CfSliceMem st rt pool lparams nparams
                              indType
                              indName ctors nctors resLvl 0#64 isNz bImp bK bPrj bEta bLE isRecI
                                nindices F,
                              hInv0, hFrT, hindNm0, hindNmR0, hdLT, TwoZoneReach.step htR hedD, hmT,
                              fun ho mO hho hmO => ?_⟩
                            rcases hho with rfl | rfl | rfl
                            · have hLhO : LkLiveHeapInv rt H0 mO :=
                                lkTwoZoneExt_to_liveHeapInv (by
                                  fperm hmO : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ _) mO)
                                  hInv0.1.2.2.2.2.2.1
                              sym => fsteps; ftactic =>
                                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                refine hGetB mO hLhO _ _ ?_
                                sym => fsteps; ftactic =>
                                  exact ihT (bPT, bodyT) mO (by
                                    dsimp only [v2ForallArity]; omega) trivial
                                    (by rw [sep_emp]; exact ⟨hbLT, TwoZoneReach.step htR hedB, hmO⟩)
                            · have hmO_r : (cell (t := i32) (st + 160#64) isRecI ⋆
                                  (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 st rt ⋆
                                   cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                                   cell64 (st + 48#64) nparams ⋆ cell64 (st + 56#64) indType ⋆
                                   cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
                                   cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
                                   cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
                                   cell (t := i32) (st + 140#64) bImp ⋆ cell (t :=
                                     i32) (st + 144#64) bK ⋆
                                   cell (t := i32) (st + 148#64) bPrj ⋆ cell (t :=
                                     i32) (st + 152#64) bEta ⋆
                                   cell (t := i32) (st + 156#64) bLE ⋆
                                     cell64 (st + 216#64) nindices ⋆ F)) mO := by
                                unfold v2CfSliceMem at hmO; fperm hmO
                              sym => fsteps; ftactic =>
                                rename_i mO2 hmO2
                                exact ⟨1#32, by unfold v2CfSliceMem; fperm hmO2⟩
                            · sym => fsteps; ftactic =>
                                exact hQ 15#32 0#64 bImp bK bPrj bEta bLE isRecI H0 mO
                                  (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by cases h) hmO
                      · have hne7 : BitVec.ofNat 32 tagT ≠ 7#32 := fun h => h7 (by
                          have := congrArg BitVec.toNat h; simp at this; omega)
                        sym => fsteps; ftactic => exact ⟨isRecI, hmT⟩))

/-- `lk_v2_ind_check_flags_and_elim` (`25/32`): 100% total memory safety with pigeonhole-bounded
`elim_level` search (`0` leaks, `0` TC calls)! -/
theorem lk_v2_ind_check_flags_and_elim_wp (Γ : Env)
    (hImp : Γ.Has "lk_indtype_is_impredicative" (lkScalarU8GetSpec 24))
    (hK : Γ.Has "lk_indtype_is_k" (lkScalarU8GetSpec 25))
    (hPrj : Γ.Has "lk_indtype_has_projections" (lkScalarU8GetSpec 26))
    (hEta : Γ.Has "lk_indtype_has_eta" (lkScalarU8GetSpec 27))
    (hLE : Γ.Has "lk_indtype_has_large_elim" (lkScalarU8GetSpec 28))
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" v2LevelUnaryPredSpec)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hOcc : Γ.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec)
    (hInL : Γ.Has "lk_v2_ind_name_in_list" lkV2IndNameInListSpec)
    (hAppIdx : Γ.Has "lk_name_append_index_after" v2NameAppendIdxAfterSpec)
    (hMkPar : Γ.Has "lk_level_mk_param" v2LevelMkParamSpec)
    (hLvlZ : Γ.Has "lk_level_zero" lkLevelZeroSpec) :
    ∀ xs m Q, lkV2IndCheckFlagsSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_check_flags_and_elim.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_check_flags_and_elim]; rintro ⟨st, ⟨⟩⟩ m0 Q
    ⟨rt, pool, lparams, nparams, indType, indName, ctors, nctors, resLvl,
      isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, nindices,
      H0, ext, R, lps, indT, indNm, uRes, F,
      hlpsNd, hnctors, hlps0, hlpsR0, hindT0, hindNm0, hindNmR0, hctors0, hctorsR0,
      hresL0, hresLR0, hInv0, hFr0, hm0, hQ⟩
  unfold Func.wp lk_v2_ind_check_flags_and_elim_body
  have hInv0_nil : v2HeapInv H0 (bagAdd (v2BagOfOptPtr 0#64) R) := by
    have hEq : R = bagAdd (v2BagOfOptPtr 0#64) R := by
      funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
    exact hEq ▸ hInv0
  rcases indT with ⟨indNmT, origTyT, ctorList, impB, ikB, hpB, heB, hleB⟩
  rcases hindT0 with ⟨_, _, _, hcInd, _, _, _⟩
  let bImp : BitVec 32 := if impB then 1#32 else 0#32
  let bK : BitVec 32 := if ikB then 1#32 else 0#32
  let bPrj : BitVec 32 := if hpB then 1#32 else 0#32
  let bEta : BitVec 32 := if heB then 1#32 else 0#32
  let bLE : BitVec 32 := if hleB then 1#32 else 0#32
  have hFl : ∀ {k : Nat} (hk : k < 5) (b : Bool),
      ([if impB then (1 : UInt8) else 0, if ikB then 1 else 0, if hpB then 1 else 0,
        if heB then 1 else 0, if hleB then 1 else 0][k]'(by simp; omega) = if b then 1 else 0) →
      ∀ m, LkLiveHeapInv rt H0 m → ∀ Q' X,
        Q' ((if b then 1#32 else 0#32), ()) m → lkScalarU8GetSpec (24 + k) (indType,
          ()) m Q' X := by
    intro k hk b hbk m hinv Q' X hq
    have hs := v2_ctor_scalar_u8 (rt := rt) hcInd (k := k) (by simp; omega) (by simp) m hinv Q' X
    simp only [List.length_cons, List.length_nil] at hs; apply hs; rw [hbk]; cases b <;> simpa
  let F_flRest := LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) resLvl ⋆
    cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    cell (t := i32) (st + 160#64) isRec0 ⋆ cell64 (st + 216#64) nindices ⋆ F
  have hm0_s : (cell64 st rt ⋆ cell64 (st + 56#64) indType ⋆
      cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
      cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
      cell (t := i32) (st + 156#64) hasLE0 ⋆ F_flRest) m0 := by
    dsimp only [F_flRest]; unfold v2CfSliceMem at hm0; fperm hm0
  clear hm0
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (ts := [i32]) (fun x mx => x.fst = bImp ∧ mx = m0)
      (fun Jf1 x mx0 ⟨hv, hmx⟩ => by
        rcases x with ⟨v, ⟨⟩⟩; dsimp only at hv; subst hv; cases hmx; simp only [Blocks.get]
        have hm0_w : (cell (t := i32) (st + 140#64) isImp0 ⋆ (cell64 st rt ⋆
          cell64 (st + 56#64) indType ⋆
            cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
            cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
              F_flRest)) m0 := by fperm hm0_s
        clear hm0_s
        sym => fsteps_nogrp; ftactic =>
          rename_i m1 hm1
          refine wp_join_group (ts := [i32]) (fun x mx => x.fst = bK ∧ mx = m1)
            (fun Jf2 x mx1 ⟨hv, hmx⟩ => by
              rcases x with ⟨v, ⟨⟩⟩; dsimp only at hv; subst hv; cases hmx; simp only [Blocks.get]
              have hm1_w : (cell (t := i32) (st + 144#64) isK0 ⋆ (cell64 st rt ⋆
                cell64 (st + 56#64) indType ⋆
                  cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
                  cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
                    F_flRest)) m1 := by fperm hm1
              clear hm1
              sym => fsteps_nogrp; ftactic =>
                rename_i m2 hm2
                refine wp_join_group (ts := [i32]) (fun x mx => x.fst = bPrj ∧ mx = m2)
                  (fun Jf3 x mx2 ⟨hv, hmx⟩ => by
                    rcases x with ⟨v, ⟨⟩⟩; dsimp only at hv; subst hv; cases hmx;
                      simp only [Blocks.get]
                    have hm2_w : (cell (t := i32) (st + 148#64) hasPrj0 ⋆ (cell64 st rt ⋆
                      cell64 (st + 56#64) indType ⋆
                        cell (t := i32) (st + 140#64) bImp ⋆ cell (t := i32) (st + 144#64) bK ⋆
                        cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t :=
                          i32) (st + 156#64) hasLE0 ⋆ F_flRest)) m2 := by fperm hm2
                    clear hm2
                    sym => fsteps_nogrp; ftactic =>
                      rename_i m3 hm3
                      refine wp_join_group (ts := [i32]) (fun x mx => x.fst = bEta ∧ mx = m3)
                        (fun Jf4 x mx3 ⟨hv, hmx⟩ => by
                          rcases x with ⟨v, ⟨⟩⟩; dsimp only at hv; subst hv; cases hmx;
                            simp only [Blocks.get]
                          have hm3_w : (cell (t := i32) (st + 152#64) hasEta0 ⋆ (cell64 st rt ⋆
                            cell64 (st + 56#64) indType ⋆
                              cell (t := i32) (st + 140#64) bImp ⋆ cell (t :=
                                i32) (st + 144#64) bK ⋆
                              cell (t := i32) (st + 148#64) bPrj ⋆ cell (t :=
                                i32) (st + 156#64) hasLE0 ⋆ F_flRest)) m3 := by fperm hm3
                          clear hm3
                          sym => fsteps_nogrp; ftactic =>
                            rename_i m4 hm4
                            refine wp_join_group (ts := [i32]) (fun x mx => x.fst = bLE ∧ mx = m4)
                              (fun Jf5 x mx4 ⟨hv, hmx⟩ => by
                                rcases x with ⟨v, ⟨⟩⟩; dsimp only at hv; subst hv; cases hmx;
                                  simp only [Blocks.get]
                                have hm4_w : (cell (t := i32) (st + 156#64) hasLE0 ⋆ (cell64 st rt ⋆
                                  cell64 (st + 56#64) indType ⋆
                                    cell (t := i32) (st + 140#64) bImp ⋆ cell (t :=
                                      i32) (st + 144#64) bK ⋆
                                    cell (t := i32) (st + 148#64) bPrj ⋆ cell (t :=
                                      i32) (st + 152#64) bEta ⋆ F_flRest)) m4 := by fperm hm4
                                clear hm4
                                sym => fsteps_nogrp; ftactic =>
                                  rename_i m5 hm5
                                  have hFr5 := v2_cf_extFramed_upd (el2 := 0#64) (i2 := bImp) (k2 :=
                                    bK)
                                    (p2 := bPrj) (e2 := bEta) (l2 := bLE) (r2 := isRec0) hFr0
                                  have hm5_sl : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                                      v2CfSliceMem st rt pool lparams nparams indType indName ctors
                                        nctors resLvl 0#64
                                        isNz bImp bK bPrj bEta bLE isRec0 nindices F) m5 := by
                                    dsimp only [F_flRest] at hm5; unfold v2CfSliceMem; fperm hm5
                                  clear hm5
                                  clear_value bImp bK bPrj bEta bLE
                                  refine wp_join_group (ts := [])
                                    (fun _ m6 => (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                                      v2CfSliceMem st rt pool lparams nparams indType indName ctors
                                        nctors resLvl 0#64
                                        isNz bImp bK bPrj bEta bLE isRec0 nindices F) m6)
                                    (fun J1 _ m6 hm6 => by
                                      have hm6_cs : (cell64 (st + 80#64) ctors ⋆
                                          (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                                            cell64 st rt ⋆
                                           cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                                           cell64 (st + 48#64) nparams ⋆
                                             cell64 (st + 56#64) indType ⋆
                                           cell64 (st + 64#64) indName ⋆
                                             cell64 (st + 88#64) nctors ⋆
                                           cell64 (st + 112#64) resLvl ⋆ cell64 (st + 120#64) 0#64 ⋆
                                           cell (t := i32) (st + 136#64) isNz ⋆ cell (t :=
                                             i32) (st + 140#64) bImp ⋆
                                           cell (t := i32) (st + 144#64) bK ⋆ cell (t :=
                                             i32) (st + 148#64) bPrj ⋆
                                           cell (t := i32) (st + 152#64) bEta ⋆ cell (t :=
                                             i32) (st + 156#64) bLE ⋆
                                           cell (t := i32) (st + 160#64) isRec0 ⋆
                                             cell64 (st + 216#64) nindices ⋆ F)) m6 := by
                                        unfold v2CfSliceMem at hm6; fperm hm6
                                      sym => fsteps_nogrp; ftactic =>
                                        clear hm6_cs
                                        exact v2_cf_stageB_isrec_wp (Jf1 := Jf1) (Jf2 :=
                                          Jf2) (Jf3 := Jf3)
                                          (Jf4 := Jf4) (Jf5 := Jf5) (J1 := J1)
                                          hNormZ hScal hGet hCty hTag hOcc hInc hDec hMkNm hInL
                                            hAppIdx hMkPar hLvlZ
                                          hlpsNd hnctors hlps0 hlpsR0 hindNm0 hindNmR0 hctors0
                                            hctorsR0
                                          hresL0 hresLR0 hInv0 hInv0_nil hFr5 hm6 hQ)
                                    (fun J1 hJ1 => by
                                      have hm5_i : (cell (t := i32) (st + 140#64) bImp ⋆
                                        cell64 (st + 112#64) resLvl ⋆
                                          (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                                            cell64 st rt ⋆
                                           cell64 (st + 8#64) pool ⋆ cell64 (st + 40#64) lparams ⋆
                                           cell64 (st + 48#64) nparams ⋆
                                             cell64 (st + 56#64) indType ⋆
                                           cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
                                           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
                                           cell (t := i32) (st + 136#64) isNz ⋆ cell (t :=
                                             i32) (st + 144#64) bK ⋆
                                           cell (t := i32) (st + 148#64) bPrj ⋆ cell (t :=
                                             i32) (st + 152#64) bEta ⋆
                                           cell (t := i32) (st + 156#64) bLE ⋆ cell (t :=
                                             i32) (st + 160#64) isRec0 ⋆
                                           cell64 (st + 216#64) nindices ⋆ F)) m5 := by
                                        unfold v2CfSliceMem at hm5_sl; fperm hm5_sl
                                      have hm5_box : Unit → _ := fun () => hm5_sl; clear hm5_sl
                                      by_cases hi0 : bImp = 0#32
                                      · subst hi0; sym => fsteps; ftactic => exact hm5_box ()
                                      · sym => fsteps; ftactic =>
                                          clear hm5_i
                                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                          refine v2_cf_norm_zero_step hNormZ hInv0 hresL0 hresLR0
                                            hFr5 (hm5_box ())
                                            fun z m5a hz hm5a => ?_
                                          rcases hz with rfl | rfl | rfl
                                          · sym => fsteps; ftactic =>
                                              exact hQ 13#32 0#64 bImp bK bPrj bEta bLE isRec0 H0
                                                m5a
                                                (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by
                                                  cases h) hm5a
                                          · sym => fsteps; ftactic => exact hm5a
                                          · sym => fsteps; ftactic =>
                                              exact hQ 15#32 0#64 bImp bK bPrj bEta bLE isRec0 H0
                                                m5a
                                                (LkHeapLeOn.refl _ H0) hInv0_nil (fun h => by
                                                  cases h) hm5a))
                              (fun _ _ => by
                                have hLh4 : LkLiveHeapInv rt H0 m4 :=
                                  lkTwoZoneExt_to_liveHeapInv (by
                                    dsimp only [F_flRest] at hm4; fperm hm4 :
                                    (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                                      _) m4) hInv0.1.2.2.2.2.2.1
                                sym => fsteps; ftactic =>
                                  apply wp_call_of_spec; apply hLE; dsimp only [vals, Arg.val]
                                  refine hFl (k := 4) (by decide) hleB rfl m4 hLh4 _ _ ?_
                                  dsimp only [bLE]; cases hleB <;> (sym => fsteps; ftactic =>
                                    exact ⟨rfl, rfl⟩)))
                        (fun _ _ => by
                          have hLh3 : LkLiveHeapInv rt H0 m3 :=
                            lkTwoZoneExt_to_liveHeapInv (by
                              dsimp only [F_flRest] at hm3; fperm hm3 :
                              (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆
                                _) m3) hInv0.1.2.2.2.2.2.1
                          sym => fsteps; ftactic =>
                            apply wp_call_of_spec; apply hEta; dsimp only [vals, Arg.val]
                            refine hFl (k := 3) (by decide) heB rfl m3 hLh3 _ _ ?_
                            dsimp only [bEta]; cases heB <;> (sym => fsteps; ftactic =>
                              exact ⟨rfl, rfl⟩)))
                  (fun _ _ => by
                    have hLh2 : LkLiveHeapInv rt H0 m2 :=
                      lkTwoZoneExt_to_liveHeapInv (by dsimp only [F_flRest] at hm2; fperm hm2 :
                        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ _) m2) hInv0.1.2.2.2.2.2.1
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hPrj; dsimp only [vals, Arg.val]
                      refine hFl (k := 2) (by decide) hpB rfl m2 hLh2 _ _ ?_
                      dsimp only [bPrj]; cases hpB <;> (sym => fsteps; ftactic =>
                        exact ⟨rfl, rfl⟩)))
            (fun _ _ => by
              have hLh1 : LkLiveHeapInv rt H0 m1 :=
                lkTwoZoneExt_to_liveHeapInv (by dsimp only [F_flRest] at hm1; fperm hm1 :
                  (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ _) m1) hInv0.1.2.2.2.2.2.1
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hK; dsimp only [vals, Arg.val]
                refine hFl (k := 1) (by decide) ikB rfl m1 hLh1 _ _ ?_
                dsimp only [bK]; cases ikB <;> (sym => fsteps; ftactic => exact ⟨rfl, rfl⟩)))
      (fun _ _ => by
        have hLh0 : LkLiveHeapInv rt H0 m0 :=
          lkTwoZoneExt_to_liveHeapInv (by dsimp only [F_flRest] at hm0_s; fperm hm0_s :
            (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ _) m0) hInv0.1.2.2.2.2.2.1
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hImp; dsimp only [vals, Arg.val]
          refine hFl (k := 0) (by decide) impB rfl m0 hLh0 _ _ ?_
          dsimp only [bImp]; cases impB <;> (sym => fsteps; ftactic => exact ⟨rfl, rfl⟩))

end

#assert_std3 v2CtExtraMem
#assert_std3 v2CtOwnedBag
#assert_std3 v2_ct_lctx_mono_bag
#assert_std3 v2_ct_split_upd
#assert_std3 v2_ct_pres_upd
#assert_std3 v2_ct_tcPre_upd
#assert_std3 v2_ct_tcPre_of_heapStep
#assert_std3 v2CheckTypePost
#assert_std3 lkV2IndCheckTypeSpec
#assert_std3 v2CfSliceMem
#assert_std3 v2_cf_extFramed_upd
#assert_std3 lkV2IndCheckFlagsSpec
#assert_std3 lk_v2_ind_check_flags_and_elim_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecks1
