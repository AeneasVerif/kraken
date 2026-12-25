/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtorsBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecArg
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclInd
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecBase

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
    throwError "SingleFile.UnivV2SimpleIndSafeRecBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Shared Recursor-Stage Memory Slices & Domain Preservation -/

/-- Extra `LkSimpleIndSt` footprint for `lk_v2_ind_build_minor` & `lk_v2_ind_build_rule`. -/
@[expose] def v2RecBuildExtraMem (st levels recNm mC nMin tmpFv : BitVec 64)
    (minors tmpIdxs uIdxs bU uVec vVec xs : List (BitVec 64)) (F : Mem 64 → Prop) :
    Mem 64 → Prop :=
  cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
  cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
  array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) tmpIdxs ⋆
  array64 (st + 2480#64) uIdxs ⋆ array64 (st + 2608#64) bU ⋆
  array64 (st + 3120#64) uVec ⋆ array64 (st + 3632#64) vVec ⋆
  array64 (st + 4144#64) xs ⋆ F

/-- Full extra `LkSimpleIndSt` footprint for `lk_v2_ind_declare_rec` & `lk_v2_ind_check_rec`. -/
@[expose] def v2RecFullExtraMem (st lparams origTy ctors elimLvl : BitVec 64)
    (isK hasLE : BitVec 32) (nIdxInit mMaj nAdd : BitVec 64)
    (indices added rulesArr : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
  cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
  cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
  cell64 (st + 224#64) nIdxInit ⋆ cell64 (st + 232#64) mMaj ⋆
  cell64 (st + 256#64) nAdd ⋆ array64 (st + 400#64) indices ⋆
  array64 (st + 1040#64) added ⋆ array64 (st + 4400#64) rulesArr ⋆ F

private def v2RecDomEq (A B : Mem 64 → Prop) : Prop :=
  ∀ (q : BitVec 64) (P : Mem 64 → Prop),
    (∀ mx, (A ⋆ P) mx → q ∈ mx) → ∀ mx, (B ⋆ P) mx → q ∈ mx

private theorem v2RecDomEq_refl (A : Mem 64 → Prop) : v2RecDomEq A A := fun _ _ h => h

private theorem v2RecDomEq_cell64 (a v1 v2 : BitVec 64) :
    v2RecDomEq (cell64 a v1) (cell64 a v2) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell64 a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_cell64_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2RecDomEq_cell32 (a : BitVec 64) (v1 v2 : BitVec 32) :
    v2RecDomEq (cell (t := i32) a v1) (cell (t := i32) a v2) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (cell (t := i32) a v1 ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_cell32_upd (v2 := v2) hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2RecDomEq_array64 {a : BitVec 64} {xs ys : List (BitVec 64)}
    (hl : xs.length = ys.length) : v2RecDomEq (array64 a xs) (array64 a ys) := by
  intro q P h mx hmx
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1) (array64 a xs ⋆ P) := by
    intro q' c hq' m1 hm1; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h m1 hm1
    · cases hq'
  exact v2_extFramed_array64_len hl hE q 1 (by simp [AllocMap.insert]) mx hmx

private theorem v2RecDomEq_sep {A1 A2 B1 B2 : Mem 64 → Prop}
    (hA : v2RecDomEq A1 A2) (hB : v2RecDomEq B1 B2) : v2RecDomEq (A1 ⋆ B1) (A2 ⋆ B2) := by
  intro q P h mx hmx
  have h1 : ∀ m1, (A1 ⋆ (B1 ⋆ P)) m1 → q ∈ m1 := fun m1 hm1 => h m1 (by fperm hm1)
  have h2 : ∀ m1, (B1 ⋆ (A2 ⋆ P)) m1 → q ∈ m1 := fun m1 hm1 =>
    hA q (B1 ⋆ P) h1 m1 (by fperm hm1)
  exact hB q (A2 ⋆ P) h2 mx (by fperm hmx)

private theorem v2_rec_build_outer_domEq {st rt pool envRaw stRaw nparams indName indConst ngPfx
    nindices levels recNm mC nMin : BitVec 64} {params minors : List (BitVec 64)}
    {lh1 lh2 ln1 ln2 ng1 ng2 tf1 tf2 : BitVec 64} {e1 e2 : BitVec 32}
    {ta1 ta2 ti1 ti2 ui1 ui2 bu1 bu2 uv1 uv2 vv1 vv2 xs1 xs2 : List (BitVec 64)}
    {F : Mem 64 → Prop}
    (hta : ta1.length = ta2.length) (hti : ti1.length = ti2.length)
    (hui : ui1.length = ui2.length) (hbu : bu1.length = bu2.length)
    (huv : uv1.length = uv2.length) (hvv : vv1.length = vv2.length)
    (hxs : xs1.length = xs2.length) :
    v2RecDomEq
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC nMin tf1 minors ti1 ui1 bu1 uv1 vv1 xs1 F)))
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tf2 minors ti2 ui2 bu2 uv2 vv2 xs2 F))) := by
  unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem sfLocalCtxMem sfNameGenMem
  repeat (first | apply v2RecDomEq_sep | apply v2RecDomEq_cell64 | apply v2RecDomEq_cell32 |
    apply v2RecDomEq_array64 (by assumption) | apply v2RecDomEq_refl)

theorem v2_rec_build_split_upd {ext : AllocMap}
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices levels recNm mC nMin : BitVec
      64}
    {params minors : List (BitVec 64)} {lh1 lh2 ln1 ln2 ng1 ng2 tf1 tf2 : BitVec 64}
    {e1 e2 : BitVec 32}
    {ta1 ta2 ti1 ti2 ui1 ui2 bu1 bu2 uv1 uv2 vv1 vv2 xs1 xs2 : List (BitVec 64)}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hta : ta1.length = ta2.length) (hti : ti1.length = ti2.length)
    (hui : ui1.length = ui2.length) (hbu : bu1.length = bu2.length)
    (huv : uv1.length = uv2.length) (hvv : vv1.length = vv2.length)
    (hxs : xs1.length = xs2.length)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC nMin tf1 minors ti1 ui1 bu1 uv1 vv1 xs1 F)))) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tf2 minors ti2 ui2 bu2 uv2 vv2 xs2 F))) := by
  intro q c hq
  rcases hSp q c hq with h | h | h | h | h | hF
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right; right; right; right; right; intro m hm
    exact v2_rec_build_outer_domEq hta hti hui hbu huv hvv hxs q emp
      (fun mx hmx => hF mx (by rw [sep_emp] at hmx; exact hmx)) m (by rw [sep_emp]; exact hm)

theorem v2_rec_build_tcPre_upd
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices levels recNm mC nMin : BitVec
      64}
    {params minors : List (BitVec 64)} {lh1 lh2 ln1 ln2 ng1 ng2 tf1 tf2 : BitVec 64}
    {e1 e2 : BitVec 32}
    {ta1 ta2 ti1 ti2 ui1 ui2 bu1 bu2 uv1 uv2 vv1 vv2 xs1 xs2 : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctx1 lctx2 : List (BitVec 64)} {rest1 rest2 : Bag} {F : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hta : ta1.length = ta2.length) (hti : ti1.length = ti2.length)
    (hui : ui1.length = ui2.length) (hbu : bu1.length = bu2.length)
    (huv : uv1.length = uv2.length) (hvv : vv1.length = vv2.length)
    (hxs : xs1.length = xs2.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 e1 H ext ed td lctx1 rest1
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC nMin tf1 minors ti1 ui1 bu1 uv1 vv1 xs1 F)) m1)
    (hLctx2 : LiveLctxChainMemSafe H lctx2 lh2)
    (hInv2 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh2) rest2))))
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh2 ln2 e2 H ext ed td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC nMin tf2 minors ti2 ui2 bu2 uv2 vv2 xs2 F))) m2) :
    v2IndTcPre st rt pool envRaw stRaw lh2 ln2 e2 H ext ed td lctx2 rest2
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC nMin tf2 minors ti2 ui2 bu2 uv2 vv2 xs2 F)) m2 := by
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, _, _, hSp, _, _⟩ := hPre
  have hSp2 := v2_rec_build_split_upd (lh2 := lh2) (ln2 := ln2) (e2 := e2) (ng2 := ng2)
    (tf2 := tf2) hta hti hui hbu huv hvv hxs hSp
  have hFr2 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh2 ln2 e2 H ext ed td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC nMin tf2 minors ti2 ui2 bu2 uv2 vv2 xs2 F))) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp2 q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx2, hInv2, hSp2, hFr2, hm2⟩

theorem v2_rec_build_pres_extKeep
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices levels recNm mC nMin : BitVec
      64}
    {params minors : List (BitVec 64)} {lh0 ln0 ng0 tf0 lh2 ln2 ng2 tf2 : BitVec 64}
    {e0 e2 : BitVec 32}
    {ta0 ta2 ti0 ti2 ui0 ui2 bu0 bu2 uv0 uv2 vv0 vv2 xs0 xs2 : List (BitVec 64)}
    {H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap} {ed : LkDecodeEnvData}
    {R : Bag} {F : Mem 64 → Prop}
    (hta : ta0.length = ta2.length) (hti : ti0.length = ti2.length)
    (hui : ui0.length = ui2.length) (hbu : bu0.length = bu2.length)
    (huv : uv0.length = uv2.length) (hvv : vv0.length = vv2.length)
    (hxs : xs0.length = xs2.length)
    (hKeep01 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 e0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tf0 minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hPres : LkDecodePreservesReach (H1, ext1) (H2, ext2) R
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
            (v2RecBuildExtraMem st levels recNm mC nMin tf2 minors ti2 ui2 bu2 uv2 vv2 xs2 F)) mX →
          q ∈ mX)) :
    ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 e0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tf0 minors ti0 ui0 bu0 uv0 vv0 xs0 F)) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext2 q = some c :=
  fun q c hq ⟨hq0, hc16, hfit⟩ h0 => by
    have hK : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
            (v2RecBuildExtraMem st levels recNm mC nMin tf2 minors ti2 ui2 bu2 uv2 vv2 xs2 F)) mX →
          q ∈ mX := by
      rcases hq with rfl | rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr fun mX hmX =>
          v2_rec_build_outer_domEq (lh1 := lh0) (lh2 := lh2) (ln1 := ln0) (ln2 := ln2)
            (e1 := e0) (e2 := e2) (ng1 := ng0) (ng2 := ng2) (tf1 := tf0) (tf2 := tf2)
            hta hti hui hbu huv hvv hxs q emp
            (fun mx hmx =>
              hq mx (by rw [sep_emp] at hmx; exact hmx)) mX (by rw [sep_emp]; exact hmX)))
    exact (hPres.1.2 q c c hK ⟨hKeep01 q c hq ⟨hq0, hc16, hfit⟩ h0, hq0, Nat.le_refl c, hc16,
      hfit⟩).1

/-! ## 2. Shared Step Helpers Over `v2IndTcPre` for Recursor Construction & Checking -/

theorem v2_rec_arr_in_bag {n : Nat} {xs : List (BitVec 64)} {j : Nat}
    (hj : j < n) (hjl : j < xs.length) (hne : xs[j]'hjl ≠ 0#64) :
    1 ≤ v2BagOfArrPrefix n xs (xs[j]'hjl) := by
  induction n generalizing xs j with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil => simp at hjl
    | cons x rest =>
      cases j with
      | zero =>
        simp only [v2BagOfArrPrefix, bagAdd, v2BagOfOptPtr, List.getElem_cons_zero] at hne ⊢
        rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega
      | succ j' =>
        have h1 := ih (xs := rest) (j := j') (by omega) (by simp at hjl; omega) (by simpa using hne)
        simp only [v2BagOfArrPrefix, bagAdd, List.getElem_cons_succ] at h1 ⊢; omega

theorem v2_rec_expr_mk_app_step {Γ : Env} {st rt pool envRaw stRaw lh ln fnP argP : BitVec 64}
    {te : BitVec 32} {fnE argE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hFnNe : fnP ≠ 0#64) (hArgNe : argP ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr fnP) (bagAdd (v2BagOfOptPtr argP) rest)) F m)
    (hFn : LiveExprIn H fnP fnE) (hArg : LiveExprIn H argP argE)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fnE argE)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_expr_mk_app" [i64, i64, i64] [i64] (rt, fnP, argP, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkApp
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 (rcAdd1 Rbase fnP) argP) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr fnP) (bagAdd (v2BagOfOptPtr argP) rest)))) =
        rcAdd1 (rcAdd1 Rbase fnP) argP := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hFnNe, ite_eq_right hArgNe]; simp only [bagSingle]; split <;> split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine v2HeapInv_expr_mk_app_step hPre.2.2.2.2.2.2.2.2.2.2.1 hInvS hFn hArg
    hPre.2.2.2.2.2.2.2.2.2.2.2 fun r H' m' hRes => ?_
  rcases hRes with ⟨rfl, hle, hInv', hm'⟩ | ⟨hne, hsub, _, hInv', hApp, hm'⟩
  · have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr 0#64) rest)))) := by
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    exact hQ 0#64 H' m' hle (fun h => absurd rfl h) (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')
  · have hle : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H' := hsub.anti fun _ _ => trivial
    have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
      have hEq : rcAdd1 Rbase r = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hne]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
    exact hQ r H' m' hle (fun _ => hApp) (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_expr_mk_const_step {Γ : Env} {st rt pool envRaw stRaw lh ln nm us : BitVec 64}
    {te : BitVec 32} {nmV : LkName} {usV : List LkLevel}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkC : Γ.Has "lk_expr_mk_const" v2ExprMkConstSpec) (hNmNe : nm ≠ 0#64) (hUsNe : us ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr nm) (bagAdd (v2BagOfOptPtr us) rest)) F m)
    (hNm : LiveNameIn H nm nmV) (hUs : LiveLevelsIn H us usV) (hDb : ∀ u ∈ usV, u.DepthBounded)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveExprIn H' r (.const nmV usV)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_expr_mk_const" [i64, i64, i64] [i64] (rt, nm, us, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkC
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 (rcAdd1 Rbase nm) us) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr nm) (bagAdd (v2BagOfOptPtr us) rest)))) =
        rcAdd1 (rcAdd1 Rbase nm) us := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hNmNe, ite_eq_right hUsNe]; simp only [bagSingle]; split <;> split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rbase, nmV, usV,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hNm, hUs, hDb, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrE hm' => ?_⟩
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
  exact hQ r H' m' hle hrE (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_expr_mk_sort_step {Γ : Env} {st rt pool envRaw stRaw lh ln uP : BitVec 64}
    {te : BitVec 32} {u : LkLevel}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkS : Γ.Has "lk_expr_mk_sort" v2ExprMkSortSpec) (hUNe : uP ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr uP) rest) F m)
    (hU : LiveLevelIn H uP u) (hDb : u.DepthBounded)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort u)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_expr_mk_sort" [i64, i64] [i64] (rt, uP, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkS
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 Rbase uP) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr uP) rest))) = rcAdd1 Rbase uP := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hUNe]; simp only [bagSingle]; split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rbase, u, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hU, hDb, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrE hm' => ?_⟩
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
  exact hQ r H' m' hle hrE (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_mk_app_n_step {Γ : Env} {st rt pool envRaw stRaw lh ln fnP n argsPtr : BitVec 64}
    {te : BitVec 32} {fnE : LkExpr} {argPtrs : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F Frest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkAppN : Γ.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec)
    (hFnNe : fnP ≠ 0#64) (hnLe : n.toNat ≤ argPtrs.length) (hFit : argPtrs.length * 8 < 2 ^ 64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr fnP) rest) F m)
    (hFn : LiveExprIn H fnP fnE)
    (hArgs : ∀ k (_hk : k < n.toNat) (hkl : k < argPtrs.length),
      ∃ aE, LiveExprIn H (argPtrs[k]'hkl) aE ∧
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) rest)))) (argPtrs[k]'hkl))
    (hArrSplit : ∀ mx, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F mx ↔
      (array64 argsPtr argPtrs ⋆ Frest) mx)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] [i64] (rt, fnP, n, argsPtr, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hMkAppN
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 Rbase fnP) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr fnP) rest))) = rcAdd1 Rbase fnP := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hFnNe]; simp only [bagSingle]; split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hFr' : LkExtFramed ext (array64 argsPtr argPtrs ⋆ Frest) :=
    fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx ((hArrSplit mx).mpr hmx)
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 argsPtr argPtrs ⋆ Frest) m :=
    by
      have h1 := sep_mono (fun mx hm => (hArrSplit mx).mp hm) (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
      fperm h1
  refine ⟨H, ext, Rbase, fnE, argPtrs, Frest, hnLe, hFit, hInvS, hFr', hFn, hArgs, hm', ?_, ?_⟩
  · intro H' m' hle hInv' hmO
    have hmO' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F) m' := by
      have h1 := sep_mono (fun mx hm => (hArrSplit mx).mpr hm) (by fperm hmO)
      fperm h1
    have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr 0#64) rest)))) := by
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    exact hQ 0#64 H' m' hle (fun h => absurd rfl h) (v2_cc_tcPre_of_baseStep hPre hle hInv'' hmO')
  · intro acc H' accE m' hne hsub hInv' haccE hmO
    have hmO' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F) m' := by
      have h1 := sep_mono (fun mx hm => (hArrSplit mx).mpr hm) (by fperm hmO)
      fperm h1
    have hle : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H' := hsub.anti fun _ _ => trivial
    have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr acc) rest)))) := by
      have hEq : rcAdd1 Rbase acc = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr acc) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hne]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
    exact hQ acc H' m' hle (fun _ => ⟨accE, haccE⟩) (v2_cc_tcPre_of_baseStep hPre hle hInv'' hmO')

theorem v2_rec_lctx_mk_bind_step {Γ : Env} {fn : Sym}
    {st rt pool envRaw stRaw lh ln n fvsPtr body : BitVec 64} {te bi : BitVec 32}
    {fvPtrs : List (BitVec 64)} {bodyE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F Frest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hBind : Γ.Has fn v2LctxMkBindSpec)
    (hnLe : n.toNat ≤ fvPtrs.length) (hFit : fvPtrs.length * 8 < 2 ^ 64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hBody : LiveExprIn H body bodyE)
    (hBodyR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) body)
    (hFvs : ∀ k (_hk : k < n.toNat) (hkl : k < fvPtrs.length),
      ∃ fid, LiveExprIn H (fvPtrs[k]'hkl) (.fvar fid) ∧
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) (fvPtrs[k]'hkl))
    (hSplit : ∀ mx, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F mx ↔
      (sfLocalCtxMem (st + 168#64) lh ln pool ⋆ array64 fvsPtr fvPtrs ⋆ Frest) mx)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ fn [i64, i64, i64, i64, i64, i32] [i64] (rt, st + 168#64, n, fvsPtr, body, bi, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hBind
  let Rnon := bagAdd td.bag (bagAdd ed.bag rest)
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) Rnon) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) =
        bagAdd (v2BagOfOptPtr lh) Rnon := by funext q; simp only [Rnon, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hFr' : LkExtFramed ext
      (sfLocalCtxMem (st + 168#64) lh ln pool ⋆ array64 fvsPtr fvPtrs ⋆ Frest) :=
    fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx ((hSplit mx).mpr hmx)
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ array64 fvsPtr fvPtrs ⋆ Frest) m := by
    have h1 := sep_mono (fun mx hm => (hSplit mx).mp hm) (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
    fperm h1
  refine ⟨lh, ln, pool, H, ext, Rnon, lctxN, fvPtrs, bodyE, Frest,
    hnLe, hFit, hPre.2.2.2.2.2.2.2.1, hBody, hBodyR, hFvs, hInvS, hFr', hm',
    fun r H' m' hle hInv' hrE hmO => ?_⟩
  have hle' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest))))) H H' :=
    hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Rnon, bagAdd] at hq ⊢; omega) hp
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest)))) := by
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hInv'
      have hEq : bagAdd (v2BagOfOptPtr lh) Rnon = bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rnon, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    · rw [ite_eq_right hr0] at hInv'
      have hEq : rcAdd1 (bagAdd (v2BagOfOptPtr lh) Rnon) r = bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr r) rest))) := by
        funext q; simp only [Rnon, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hr0]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
  have hmO' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F) m' := by
    have h1 := sep_mono (fun mx hm => (hSplit mx).mpr hm) (by fperm hmO)
    fperm h1
  exact hQ r H' m' hle' hrE (v2_cc_tcPre_of_baseStep hPre hle' hInv'' hmO')

theorem v2_rec_lctx_mk_cdecl_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices unP tyP : BitVec
      64}
    {te bi : BitVec 32} {params ta : List (BitVec 64)} {pfxNm un : LkName} {tyE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkCd : Γ.Has "lk_lctx_mk_cdecl_fresh" v2LctxMkCdeclFreshSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hNgLe : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hUn : LiveNameIn H unP un)
    (hUnR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) unP)
    (hTy : LiveExprIn H tyP tyE)
    (hTyR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag rest))) tyP)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta F) m)
    (hQ : ∀ fv H' lh' ln' ngIdx' lctxN' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' →
      (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) →
      (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) →
      (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
        v2FvarInLctx H' lctxN' fid) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext ed td lctxN'
        (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx' nindices params ta F) m' →
      Q (fv, ()) m') :
    Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (rt, st + 168#64, st + 192#64, unP, tyP, bi, ()) m Q (fun _ _ _ _ => False) := by
  apply hMkCd
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, hInv, hSp, hFr, hm⟩ := hPre
  let Rnon := bagAdd td.bag (bagAdd ed.bag rest)
  let Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  have hInvS : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rnon)) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
        bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rnon) := by
      funext q; simp only [Rnon, bagAdd]; omega
    exact hEq ▸ hInv
  refine ⟨lh, ln, pool, ngPfx, ngIdx, H, ext, Rnon, lctxN, pfxNm, un, tyE, Frest,
    hLctxNe, hNgNe, hNgLe, hLctx, hPfx, hUn, hUnR, hTy, hTyR, hInvS,
    fun q c hq mx hmx => hFr q c hq mx (by
      dsimp only [Frest] at hmx; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem;
        fperm hmx),
    by dsimp only [Frest]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm,
    fun fv H' lh' ln' ng' lctxN' m' hle hng hLctx' hInv' hFv hm' => ?_⟩
  have hle' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, Rnon, bagAdd] at hq ⊢; omega) hp
  have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) Rnon)) =
        bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
      funext q; simp only [Rnon, bagAdd]; omega
    exact hEq ▸ hInv'
  have hEnv' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
    (lkDecodePreservesOn_of_heapLeOn (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h)) hInv''.1.1
  have hTc' := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
    (lkDecodePreservesOn_of_heapLeOn (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h))
  have hAr' := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv''.1.1
    (hle'.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta F)) := by
    intro q c hq
    rcases hSp q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · right; right; right; right; right; intro mx hmx
      have hDom : v2RecDomEq
          (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta F))
          (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta
              F)) := by
        unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem
        repeat (first | apply v2RecDomEq_sep | apply v2RecDomEq_cell64 | apply v2RecDomEq_refl)
      exact hDom q emp (fun m1 hm1 => hF m1 (by rw [sep_emp] at hm1; exact hm1)) mx
        (by rw [sep_emp]; exact hmx)
  have hFr' : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext ed td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta F)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext ed td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta F)) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by dsimp only [Frest] at hm'; fperm hm')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm h1)
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
  exact hQ fv H' lh' ln' ng' lctxN' m' hle' hng hFv.1
    (fun hne => by
      obtain ⟨fid, dp, hfvE, heqN, hcNd, hent⟩ := hFv.2 hne
      exact ⟨fid, hfvE, heqN, lh', dp, lh, by rw [heqN]; exact List.mem_cons_self, hcNd, hent⟩)
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv'', hSp', hFr', hm''⟩

theorem v2_rec_is_rec_arg_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ngIdx nindices t : BitVec 64}
    {te : BitVec 32} {params ta : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {tE indConstE : LkExpr} {indNm pfxNm : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hRecArg : Γ.Has "lk_v2_ind_is_rec_arg" (lkV2IndIsRecArgSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (htaL : ta.length = 32) (hNgBud : ngIdx.toNat + 256 ≤ 0xFFFFFFFF)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx nindices params ta F) m)
    (htE : LiveExprIn H t tE)
    (htR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) t)
    (hIndC : LiveExprIn H indConst indConstE)
    (hIndCR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indConst)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) indName)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hParLive : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ pe, LiveExprIn H (params[k]'hkl) pe ∧
        HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))) (params[k]'hkl))
    (hQ : ∀ (ret te' : BitVec 32) (ng' : BitVec 64) (ta' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      ta'.length = 32 → ng'.toNat ≤ ngIdx.toNat + 256 →
      LkDecodePreservesReach (H, ext) (H', ext')
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
        (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te'
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta' F) mF →
            q ∈ mF) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H' ext' ed td' lctxN
        (bagAdd (v2BagOfOptPtr ngPfx) rest)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta' F) m' →
      Q (ret, ()) m') :
    Γ "lk_v2_ind_is_rec_arg" [i64, i64] [i32] (st, t, ()) m Q (fun _ _ _ _ => False) := by
  apply hRecArg
  exact ⟨envRaw, stRaw, lh, ln, te, nparams, indName, indConst, ngPfx, ngIdx, nindices,
    params, ta, H, ext, ed, td, lctxN, rest, pfxNm, indNm, indConstE, tE, F,
    ⟨hNgNe, hNgBud, hnpLe, hniLe, hpL, htaL, hPfx, hIndNm, hIndNmR, hIndC, hIndCR, hParLive, hPre⟩,
    htE, htR, fun ret te' ng' ta' H' ext' td' m' _ ⟨hta', hng', hPres, hTc'⟩ =>
      hQ ret te' ng' ta' H' ext' td' m' hta' hng' hPres hTc'⟩

theorem v2_rec_name_append_after_step {Γ : Env} {st rt pool envRaw stRaw lh ln nmP sufP : BitVec 64}
    {te : BitVec 32} {nm : LkName} {bs : List UInt8}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hApp : Γ.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hNm : LiveNameIn H nmP nm)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) nmP)
    (hSuf : LiveStrIn H sufP bs)
    (hSufR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) sufP)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveNameIn H' r (nm.appendAfter bs)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_name_append_after" [i64, i64, i64] [i64] (rt, nmP, sufP, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hApp
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rbase, nm, bs, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.1, hNm, hNmR, hSuf, hSufR,
    hPre.2.2.2.2.2.2.2.2.2.2.2, fun r H' m' hle hInv' hrN hm' => ?_⟩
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
  exact hQ r H' m' hle hrN (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_name_replace_pfx_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln nmP pfxP npfxP : BitVec 64} {te : BitVec 32}
    {nm pfxN npfxN : LkName}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hRep : Γ.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hNm : LiveNameIn H nmP nm)
    (hNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) nmP)
    (hPfx : LiveNameIn H pfxP pfxN)
    (hPfxR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) pfxP)
    (hNpfx : LiveNameIn H npfxP npfxN)
    (hNpfxR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) npfxP)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ rN, LiveNameIn H' r rN) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_name_replace_prefix" [i64, i64, i64, i64, i64] [i64] (rt, pool, nmP, pfxP, npfxP, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hRep
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rbase, nm, pfxN, npfxN,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.1,
    hNm, hNmR, hPfx, hPfxR, hNpfx, hNpfxR, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrN hm' => ?_⟩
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
  exact hQ r H' m' hle hrN (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_lctx_find_decl_step {Γ : Env} {st rt pool envRaw stRaw lh ln fidP : BitVec 64}
    {te : BitVec 32} {fid : LkName} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)}
    {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hFid : LiveNameIn H fidP fid)
    (hFidR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) fidP)
    (hMem : v2FvarInLctx H lctxN fid)
    (hQ : ∀ dp, dp ≠ 0#64 → LiveLctxEntryMemSafe H dp fid →
      HeapReach H (rcSupp (v2BagOfOptPtr lh)) dp → Q (dp, ()) m) :
    Γ "lk_lctx_find_decl" [i64, i64] [i64] (st + 168#64, fidP, ()) m Q (fun _ _ _ _ => False) := by
  let Rfull := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hPre.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hPre.2.2.2.2.2.2.2.2.1
  let Hsub := UnivMpzBoundLeBase.lkHeapReachPart H (rcSupp Rfull)
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp Rfull)) H Hsub := fun p o hp hH =>
    ⟨o, by unfold Hsub UnivMpzBoundLeBase.lkHeapReachPart; rw [ite_eq_left hp]; exact hH,
      rfl, rfl, rfl, rfl⟩
  have hLeBack : LkHeapLeOn (fun _ => True) Hsub H := fun p o _ hS =>
    ⟨o, hSub.1 p o hS, rfl, rfl, rfl, rfl⟩
  have hLhS := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh hSub.1
  have hPairS := UnivMpzBoundLeBase.lkNatPairCompat_of_liveHeapInv_sub hLh hSub.1 hSub.2.1
  have hFidS := liveNameIn_mono_on hLeP v2Step hFidR hFid
  have hLctxS := v2_ct_lctx_mono_bag hLeP (fun q => by simp only [Rfull, bagAdd]; omega)
    hPre.2.2.2.2.2.2.2.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rfull) lh := fun _ => TwoZoneReach.root (by
    have hne0 := (v2_pos_lctx_live_info hPre.2.2.2.2.2.2.2.1).1
    simp only [rcSupp, Rfull, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne0]
    simp only [bagSingle, ↓reduceIte]; omega)
  have hMemS := v2FvarInLctx_mono hLeP hPre.2.2.2.2.2.2.2.1 hLhR hMem
  have hmLctx : (sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
       cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw)) m := by
    have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem at hm; fperm hm
  apply hFind
  refine v2_lctx_find_decl_of_mem hPre.2.2.1 hLhS hPairS hLctxS hFidS hMemS hmLctx
    fun dp hdpNe hdpEntS hdpReach => ?_
  have hdpEnt : LiveLctxEntryMemSafe H dp fid := by
    rcases hdpEntS with ⟨ip, fp, up, tp, iN, uN, tE, bi, hcd, hi, hf, hu, ht⟩ |
                        ⟨ip, fp, up, tp, vp, iN, uN, tE, vE, hcd, hi, hf, hu, ht, hv⟩
    · exact Or.inl ⟨ip, fp, up, tp, iN, uN, tE, bi,
        lkTwoZoneCtor_monoOn hLeBack.to_lkHeapMonoOn trivial hcd,
        liveNatIn_mono_on hLeBack trivial hi,
        liveNameIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial hf,
        liveNameIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial hu,
        liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial ht⟩
    · exact Or.inr ⟨ip, fp, up, tp, vp, iN, uN, tE, vE,
        lkTwoZoneCtor_monoOn hLeBack.to_lkHeapMonoOn trivial hcd,
        liveNatIn_mono_on hLeBack trivial hi,
        liveNameIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial hf,
        liveNameIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial hu,
        liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial ht,
        liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial hv⟩
  exact hQ dp hdpNe hdpEnt
    (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (fun _ _ _ _ => trivial) hLeBack
      (fun _ _ => trivial) _ hdpReach)

theorem v2_rec_rule_mk_step {Γ : Env} {st rt pool envRaw stRaw lh ln cnmP nfP rhsP : BitVec 64}
    {te : BitVec 32} {ctorN : LkName} {nf : Nat} {rhsE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMkR : Γ.Has "lk_rec_rule_mk" v2RecRuleMkSpec) (hCnmNe : cnmP ≠ 0#64) (hRhsNe : rhsP ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cnmP) (bagAdd (v2BagOfOptPtr rhsP) rest)) F m)
    (hCnm : LiveNameIn H cnmP ctorN) (hNf : LiveNatIn H nfP nf) (hNfSc : isTaggedScalar nfP = true)
    (hRhs : LiveExprIn H rhsP rhsE)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LkRecursorRule.Realizes H' LkPersistMap.empty ⟨ctorN, nf, rhsE⟩ r) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_rec_rule_mk" [i64, i64, i64, i64] [i64] (rt, cnmP, nfP, rhsP, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hMkR
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 Rbase cnmP) nfP) rhsP) := by
    have h1 := v2HeapInv_add_scalar (s := nfP) hPre.2.2.2.2.2.2.2.2.1 (Or.inr hNfSc)
    have hEq : rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cnmP) (bagAdd (v2BagOfOptPtr rhsP) rest))))) nfP =
        rcAdd1 (rcAdd1 (rcAdd1 Rbase cnmP) nfP) rhsP := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hCnmNe, ite_eq_right hRhsNe]
      simp only [bagSingle]; split <;> split <;> split <;> omega
    exact hEq ▸ h1
  refine ⟨H, ext, Rbase, ctorN, nf, rhsE,
    v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hCnm, hNf, hRhs, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrR hm' => ?_⟩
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
  exact hQ r H' m' hle hrR (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_dec_arr_step {Γ : Env} {st rt pool envRaw stRaw lh ln arrPtr n : BitVec 64}
    {te : BitVec 32} {xs : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F F' Frest : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hnLe : n.toNat ≤ xs.length) (hFit : xs.length * 8 < 2 ^ 64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfArrPrefix n.toNat xs) rest) F m)
    (hSplit : ∀ mx, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F mx ↔
      (array64 arrPtr xs ⋆ Frest) mx)
    (hMerge : ∀ (H' : LkHeapMap) mx,
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        array64 arrPtr (List.replicate n.toNat 0#64 ++ xs.drop n.toNat) ⋆ Frest) mx →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext ed td F') mx)
    (hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F'))
    (hQ : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN rest F' m' → Q () m') :
    Γ "lk_v2_ind_dec_arr" [i64, i64, i64] [] (rt, arrPtr, n, ()) m Q (fun _ _ _ _ => False) := by
  apply hDecArr
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (bagAdd (v2BagOfArrPrefix n.toNat xs) Rbase) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfArrPrefix n.toNat xs) rest))) =
        bagAdd (v2BagOfArrPrefix n.toNat xs) Rbase := by funext q; simp only [Rbase, bagAdd]; omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  have hFr' : LkExtFramed ext (array64 arrPtr xs ⋆ Frest) :=
    fun q c hq mx hmx => hPre.2.2.2.2.2.2.2.2.2.2.1 q c hq mx ((hSplit mx).mpr hmx)
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 arrPtr xs ⋆ Frest) m := by
    have h1 := sep_mono (fun mx hm => (hSplit mx).mp hm) (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
    fperm h1
  refine ⟨H, ext, Rbase, xs, Frest, hnLe, hFit, hInvS, hFr', hm',
    fun H' m' hle _ hInv' hmO => ?_⟩
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx, _, _, _, _⟩ := hPre
  have hEnv' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
    (lkDecodePreservesOn_of_heapLeOn (hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h =>
        h)) hInv'.1.1
  have hTc' := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
    (lkDecodePreservesOn_of_heapLeOn (hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, Rbase, bagAdd] at hq ⊢; omega) hp) (fun _ _ _ h => h))
  have hAr' := v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv'.1.1
    (hle.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, Rbase, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hLctx' := v2_ct_lctx_mono_bag hle (fun q => by simp only [Rbase, bagAdd]; omega) hLctx
  have hFrO : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H' ext ed td F') :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  exact hQ H' m' hle
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctx', hInv', hSp', hFrO, hMerge H' m' hmO⟩

theorem v2_rec_valid_app_out_step {Γ : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices t outPtr : BitVec 64}
    {te : BitVec 32} {params ta outInit : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {tE indConstE : LkExpr} {indNm : LkName}
    {F Frest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hValApp : Γ.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec)
    (hOutNe : outPtr ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hpL : params.length = 16) (htaL : ta.length = 32)
    (hoL : nindices.toNat ≤ outInit.length) (hoFit : outInit.length * 8 < 2 ^ 64)
    (hTc : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params ta F) m)
    (htE : LiveExprIn H t tE)
    (htR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) t)
    (hIndC : LiveExprIn H indConst indConstE)
    (hIndCR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      indConst)
    (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      indName)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ pe, LiveExprIn H (params[k]'hkl) pe ∧
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
          (params[k]'hkl))
    (hOutSplit : ∀ mx, F mx ↔ (array64 outPtr outInit ⋆ Frest) mx)
    (hQ : ∀ (vid : BitVec 32) (taV out' : List (BitVec 64)) (mV : Mem 64),
      taV.length = 32 → out'.length = outInit.length →
      (vid = 1#32 → ∀ k (_hk : k < nindices.toNat) (hkl : k < out'.length),
        ∃ ie, LiveExprIn H (out'[k]'hkl) ie ∧
          HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
            (out'[k]'hkl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices params taV
            (array64 outPtr out' ⋆ Frest))) mV →
      Q (vid, ()) mV) :
    Γ "lk_v2_ind_is_valid_app" [i64, i64, i64] [i32] (st, t, outPtr, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hValApp
  let Rfull := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  let Fouter := cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32
      0#32 ⋆
    sfNameGenMem (st + 192#64) ngPfx ng ⋆ Frest ⋆
    td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw
  have hFr' : LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
      (if outPtr = 0#64 then emp else array64 outPtr outInit) ⋆ Fouter) := by
    rw [ite_eq_right hOutNe]
    intro q c hq mx hmx
    refine hTc.2.2.2.2.2.2.2.2.2.2.1 q c hq mx ?_
    have h1 : ((array64 outPtr outInit ⋆ Frest) ⋆ (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfCtxMem (st +
          4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        sfNameGenMem (st + 192#64) ngPfx ng ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw)) mx := by
      dsimp only [Fouter] at hmx; fperm hmx
    have h2 := sep_mono (fun my hmy => (hOutSplit my).mpr hmy) h1
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm h2
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
      (if outPtr = 0#64 then emp else array64 outPtr outInit) ⋆ Fouter) m := by
    rw [ite_eq_right hOutNe]
    have h0 := hTc.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at h0
    have h0' : (F ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfCtxMem (st +
          4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        sfNameGenMem (st + 192#64) ngPfx ng ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw)) m := by fperm h0
    have h1 := sep_mono (fun my hmy => (hOutSplit my).mp hmy) h0'
    dsimp only [Fouter]; fperm h1
  refine ⟨rt, pool, nparams, indName, indConst, nindices, params, ta, outInit,
    H, ext, Rfull, tE, indConstE, indNm, Fouter,
    hnpLe, hniLe, hpL, htaL, fun _ => ⟨hoL, hoFit⟩, hTc.2.2.2.2.2.2.2.2.1,
    htE, htR, hIndC, hIndCR, hIndNm, hIndNmR, hPar, hFr', hm',
    fun vid taV out' mV _ htaV hoV hOk hmV => ?_⟩
  rw [ite_eq_right hOutNe] at hmV
  exact hQ vid taV out' mV htaV hoV (fun hv => hOk hv hOutNe)
    (by
      dsimp only [Fouter] at hmV; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      fperm hmV)

theorem v2_rec_expr_infer_implicit_step {Γ : Env} {st rt pool envRaw stRaw lh ln e : BitVec 64}
    {te flag : BitVec 32} {eE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hInfImp : Γ.Has "lk_expr_infer_implicit" v2ExprInferImplicitSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_expr_infer_implicit" [i64, i64, i32] [i64] (rt, e, flag, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hInfImp
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rbase, eE, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.1, he, heR, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrE hm' => ?_⟩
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
  exact hQ r H' m' hle hrE (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_mk_short_str_step {Γ : Env} {st rt pool envRaw stRaw lh ln w len : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hStr : Γ.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec) (hlen : len.toNat ≤ 8)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveStrIn H' r (v2ShortStrBytes w len.toNat)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_v2_ind_mk_short_str" [i64, i64, i64] [i64] (rt, w, len, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hStr
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rbase, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hlen, hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro m' hm'
    have hInv' : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr 0#64) rest)))) := by
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
    exact hQ 0#64 H m' (LkHeapLeOn.refl _ H) (fun h => absurd rfl h)
      (v2_cc_tcPre_of_baseStep (restBase := rest) hPre (LkHeapLeOn.refl _ H) hInv' hm')
  · intro s H' m' hne hsub _ hInv' hsL hm'
    have hle : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H' := hsub.anti fun _ _ => trivial
    have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr s) rest)))) := by
      have hEq : rcAdd1 Rbase s = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr s) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hne]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
    exact hQ s H' m' hle (fun _ => hsL) (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_mk_short_name_step {Γ : Env} {st rt pool envRaw stRaw lh ln w len : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hNm : Γ.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec) (hlen : len.toNat ≤ 8)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveNameIn H' r (.str .anonymous (v2ShortStrBytes w len.toNat))) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64] (rt, w, len, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hNm
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rbase, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hlen, hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro H' m' hle hInv' hm'
    have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr 0#64) rest)))) := by
      have hEq : Rbase = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr 0#64) rest))) := by
        funext q; simp only [Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInv'
    exact hQ 0#64 H' m' hle (fun h => absurd rfl h) (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')
  · intro nm H' m' hne hsub hInv' hnmL hm'
    have hle : LkHeapLeOn (HeapReach H (rcSupp Rbase)) H H' := hsub.anti fun _ _ => trivial
    have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr nm) rest)))) := by
      have hEq : rcAdd1 Rbase nm = bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr nm) rest))) := by
        funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hne]; simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv'
    exact hQ nm H' m' hle (fun _ => hnmL) (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_lparams_to_levels_step {Γ : Env} {st rt pool envRaw stRaw lh ln lp : BitVec 64}
    {te : BitVec 32} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hLp2L : Γ.Has "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hLp : LiveLpsIn H lp lps)
    (hLpR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) rest)))) lp)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LiveLevelsIn H' r (lps.map LkLevel.param)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_level_lparams_to_levels" [i64, i64] [i64] (rt, lp, ()) m Q (fun _ _ _ _ => False) := by
  apply hLp2L
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  refine ⟨H, ext, Rbase, lps, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.1, hLp, hLpR, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrL hm' => ?_⟩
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
  exact hQ r H' m' hle hrL (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

theorem v2_rec_list_cons_step {α : Type} {ElemReal : LkHeapMap → BitVec 64 → α → Prop}
    {Γ : Env} {st rt pool envRaw stRaw lh ln hd tl : BitVec 64} {te : BitVec 32}
    {a : α} {as : List α}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hCons : Γ.Has "lk_list_cons" (v2ListConsSpec ElemReal))
    (hHdNe : hd ≠ 0#64) (hTlNe : tl ≠ 0#64)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr hd) (bagAdd (v2BagOfOptPtr tl) rest)) F m)
    (hHd : ElemReal H hd a)
    (hTl : LkListRealizes H LkPersistMap.empty (fun x y => ElemReal H y x) as tl)
    (hQ : ∀ r H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) rest))))) H H' →
      (r ≠ 0#64 → LkListRealizes H' LkPersistMap.empty (fun x y => ElemReal H' y x) (a :: as) r) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN
        (bagAdd (v2BagOfOptPtr r) rest) F m' → Q (r, ()) m') :
    Γ "lk_list_cons" [i64, i64, i64] [i64] (rt, hd, tl, ()) m Q (fun _ _ _ _ => False) := by
  apply hCons
  let Rbase := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hInvS : v2HeapInv H (rcAdd1 (rcAdd1 Rbase hd) tl) := by
    have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr hd) (bagAdd (v2BagOfOptPtr tl) rest)))) =
        rcAdd1 (rcAdd1 Rbase hd) tl := by
      funext q; simp only [Rbase, rcAdd1, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hHdNe, ite_eq_right hTlNe]; simp only [bagSingle]; split <;> split <;> omega
    exact hEq ▸ hPre.2.2.2.2.2.2.2.2.1
  refine ⟨H, ext, Rbase, a, as, v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext ed td F,
    hInvS, hPre.2.2.2.2.2.2.2.2.2.2.1, hHd, hTl, hPre.2.2.2.2.2.2.2.2.2.2.2,
    fun r H' m' hle hInv' hrL hm' => ?_⟩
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
  exact hQ r H' m' hle hrL (v2_cc_tcPre_of_baseStep hPre hle hInv'' hm')

private theorem v2_rec_full_outer_domEq {st rt pool envRaw stRaw nparams indName indConst ngPfx
    nindices levels recNm lparams origTy ctors elimLvl : BitVec 64} {isK hasLE : BitVec 32}
    {params : List (BitVec 64)}
    {lh1 lh2 ln1 ln2 ng1 ng2 mC1 mC2 nMin1 nMin2 tf1 tf2 nIdx1 nIdx2 mMaj1 mMaj2 nAdd1 nAdd2 :
      BitVec 64} {e1 e2 : BitVec 32}
    {ta1 ta2 min1 min2 ti1 ti2 ui1 ui2 bu1 bu2 uv1 uv2 vv1 vv2 xs1 xs2
      idx1 idx2 add1 add2 rul1 rul2 : List (BitVec 64)} {F : Mem 64 → Prop}
    (hta : ta1.length = ta2.length) (hmin : min1.length = min2.length)
    (hti : ti1.length = ti2.length) (hui : ui1.length = ui2.length)
    (hbu : bu1.length = bu2.length) (huv : uv1.length = uv2.length)
    (hvv : vv1.length = vv2.length) (hxs : xs1.length = xs2.length)
    (hidx : idx1.length = idx2.length) (hadd : add1.length = add2.length)
    (hrul : rul1.length = rul2.length) :
    v2RecDomEq
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC1 nMin1 tf1 min1 ti1 ui1 bu1 uv1 vv1 xs1
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx1 mMaj1 nAdd1
              idx1 add1 rul1 F))))
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
              idx2 add2 rul2 F)))) := by
  unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
    sfLocalCtxMem sfNameGenMem
  repeat (first | apply v2RecDomEq_sep | apply v2RecDomEq_cell64 | apply v2RecDomEq_cell32 |
    apply v2RecDomEq_array64 (by assumption) | apply v2RecDomEq_refl)

theorem v2_rec_full_split_upd {ext : AllocMap}
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices levels recNm lparams origTy
      ctors elimLvl : BitVec 64} {isK hasLE : BitVec 32} {params : List (BitVec 64)}
    {lh1 lh2 ln1 ln2 ng1 ng2 mC1 mC2 nMin1 nMin2 tf1 tf2 nIdx1 nIdx2 mMaj1 mMaj2 nAdd1 nAdd2 :
      BitVec 64} {e1 e2 : BitVec 32}
    {ta1 ta2 min1 min2 ti1 ti2 ui1 ui2 bu1 bu2 uv1 uv2 vv1 vv2 xs1 xs2
      idx1 idx2 add1 add2 rul1 rul2 : List (BitVec 64)}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hta : ta1.length = ta2.length) (hmin : min1.length = min2.length)
    (hti : ti1.length = ti2.length) (hui : ui1.length = ui2.length)
    (hbu : bu1.length = bu2.length) (huv : uv1.length = uv2.length)
    (hvv : vv1.length = vv2.length) (hxs : xs1.length = xs2.length)
    (hidx : idx1.length = idx2.length) (hadd : add1.length = add2.length)
    (hrul : rul1.length = rul2.length)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 e1
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
          (v2RecBuildExtraMem st levels recNm mC1 nMin1 tf1 min1 ti1 ui1 bu1 uv1 vv1 xs1
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx1 mMaj1 nAdd1
              idx1 add1 rul1 F))))) :
    v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
              idx2 add2 rul2 F)))) := by
  intro q c hq
  rcases hSp q c hq with h | h | h | h | h | hF
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right; right; right; right; right; intro m hm
    exact v2_rec_full_outer_domEq hta hmin hti hui hbu huv hvv hxs hidx hadd hrul q emp
      (fun mx hmx => hF mx (by rw [sep_emp] at hmx; exact hmx)) m (by rw [sep_emp]; exact hm)

theorem v2_rec_full_tcPre_upd
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices levels recNm lparams origTy
      ctors elimLvl : BitVec 64} {isK hasLE : BitVec 32} {params : List (BitVec 64)}
    {lh1 lh2 ln1 ln2 ng1 ng2 mC1 mC2 nMin1 nMin2 tf1 tf2 nIdx1 nIdx2 mMaj1 mMaj2 nAdd1 nAdd2 :
      BitVec 64} {e1 e2 : BitVec 32}
    {ta1 ta2 min1 min2 ti1 ti2 ui1 ui2 bu1 bu2 uv1 uv2 vv1 vv2 xs1 xs2
      idx1 idx2 add1 add2 rul1 rul2 : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctx1 lctx2 : List (BitVec 64)} {rest1 rest2 : Bag} {F : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hta : ta1.length = ta2.length) (hmin : min1.length = min2.length)
    (hti : ti1.length = ti2.length) (hui : ui1.length = ui2.length)
    (hbu : bu1.length = bu2.length) (huv : uv1.length = uv2.length)
    (hvv : vv1.length = vv2.length) (hxs : xs1.length = xs2.length)
    (hidx : idx1.length = idx2.length) (hadd : add1.length = add2.length)
    (hrul : rul1.length = rul2.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 e1 H ext ed td lctx1 rest1
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tf1 min1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx1 mMaj1 nAdd1
            idx1 add1 rul1 F))) m1)
    (hLctx2 : LiveLctxChainMemSafe H lctx2 lh2)
    (hInv2 : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh2) rest2))))
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh2 ln2 e2 H ext ed td
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
          (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
              idx2 add2 rul2 F)))) m2) :
    v2IndTcPre st rt pool envRaw stRaw lh2 ln2 e2 H ext ed td lctx2 rest2
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
            idx2 add2 rul2 F))) m2 := by
  have ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, _, _, hSp, _, _⟩ := hPre
  have hSp2 := v2_rec_full_split_upd (lh2 := lh2) (ln2 := ln2) (e2 := e2) (ng2 := ng2)
    (mC2 := mC2) (nMin2 := nMin2) (tf2 := tf2) (nIdx2 := nIdx2) (mMaj2 := mMaj2) (nAdd2 := nAdd2)
    hta hmin hti hui hbu huv hvv hxs hidx hadd hrul hSp
  have hFr2 : LkExtFramed ext (v2IndTcSliceMem st rt pool envRaw stRaw lh2 ln2 e2 H ext ed td
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
        (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
            idx2 add2 rul2 F)))) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp2 q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx)
  exact ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctx2, hInv2, hSp2, hFr2, hm2⟩

theorem v2_rec_full_pres_extKeep
    {st rt pool envRaw stRaw nparams indName indConst ngPfx nindices levels recNm lparams origTy
      ctors elimLvl : BitVec 64} {isK hasLE : BitVec 32} {params : List (BitVec 64)}
    {lh0 ln0 ng0 mC0 nMin0 tf0 nIdx0 mMaj0 nAdd0 lh2 ln2 ng2 mC2 nMin2 tf2 nIdx2 mMaj2 nAdd2 :
      BitVec 64} {e0 e2 : BitVec 32}
    {ta0 ta2 min0 min2 ti0 ti2 ui0 ui2 bu0 bu2 uv0 uv2 vv0 vv2 xs0 xs2
      idx0 idx2 add0 add2 rul0 rul2 : List (BitVec 64)}
    {H1 H2 : LkHeapMap} {ext0 ext1 ext2 : AllocMap} {ed : LkDecodeEnvData}
    {R : Bag} {F : Mem 64 → Prop}
    (hta : ta0.length = ta2.length) (hmin : min0.length = min2.length)
    (hti : ti0.length = ti2.length) (hui : ui0.length = ui2.length)
    (hbu : bu0.length = bu2.length) (huv : uv0.length = uv2.length)
    (hvv : vv0.length = vv2.length) (hxs : xs0.length = xs2.length)
    (hidx : idx0.length = idx2.length) (hadd : add0.length = add2.length)
    (hrul : rul0.length = rul2.length)
    (hKeep01 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 e0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC0 nMin0 tf0 min0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx0 mMaj0 nAdd0
              idx0 add0 rul0 F))) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hPres : LkDecodePreservesReach (H1, ext1) (H2, ext2) R
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
            (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
                idx2 add2 rul2 F))) mX →
          q ∈ mX)) :
    ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 e0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm mC0 nMin0 tf0 min0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx0 mMaj0 nAdd0
              idx0 add0 rul0 F))) mX →
        q ∈ mX) → q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext2 q = some c :=
  fun q c hq ⟨hq0, hc16, hfit⟩ h0 => by
    have hK : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh2 ln2 e2
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
            (v2RecBuildExtraMem st levels recNm mC2 nMin2 tf2 min2 ti2 ui2 bu2 uv2 vv2 xs2
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdx2 mMaj2 nAdd2
                idx2 add2 rul2 F))) mX →
          q ∈ mX := by
      rcases hq with rfl | rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr fun mX hmX =>
          v2_rec_full_outer_domEq (lh1 := lh0) (lh2 := lh2) (ln1 := ln0) (ln2 := ln2)
            (e1 := e0) (e2 := e2) (ng1 := ng0) (ng2 := ng2) (mC1 := mC0) (mC2 := mC2)
            (nMin1 := nMin0) (nMin2 := nMin2) (tf1 := tf0) (tf2 := tf2) (nIdx1 := nIdx0)
            (nIdx2 := nIdx2) (mMaj1 := mMaj0) (mMaj2 := mMaj2) (nAdd1 := nAdd0) (nAdd2 := nAdd2)
            hta hmin hti hui hbu huv hvv hxs hidx hadd hrul q emp
            (fun mx hmx => hq mx (by rw [sep_emp] at hmx; exact hmx)) mX
            (by rw [sep_emp]; exact hmX)))
    exact (hPres.1.2 q c c hK ⟨hKeep01 q c hq ⟨hq0, hc16, hfit⟩ h0, hq0, Nat.le_refl c,
      hc16, hfit⟩).1

end

#assert_std3 v2RecBuildExtraMem
#assert_std3 v2RecFullExtraMem
#assert_std3 v2_rec_build_split_upd
#assert_std3 v2_rec_build_tcPre_upd
#assert_std3 v2_rec_build_pres_extKeep
#assert_std3 v2_rec_full_split_upd
#assert_std3 v2_rec_full_tcPre_upd
#assert_std3 v2_rec_full_pres_extKeep
#assert_std3 v2_rec_arr_in_bag
#assert_std3 v2_rec_expr_mk_app_step
#assert_std3 v2_rec_expr_mk_const_step
#assert_std3 v2_rec_expr_mk_sort_step
#assert_std3 v2_rec_mk_app_n_step
#assert_std3 v2_rec_lctx_mk_bind_step
#assert_std3 v2_rec_lctx_mk_cdecl_step
#assert_std3 v2_rec_is_rec_arg_step
#assert_std3 v2_rec_name_append_after_step
#assert_std3 v2_rec_name_replace_pfx_step
#assert_std3 v2_rec_lctx_find_decl_step
#assert_std3 v2_rec_rule_mk_step
#assert_std3 v2_rec_dec_arr_step
#assert_std3 v2_rec_valid_app_out_step
#assert_std3 v2_rec_expr_infer_implicit_step
#assert_std3 v2_rec_mk_short_str_step
#assert_std3 v2_rec_mk_short_name_step
#assert_std3 v2_rec_lparams_to_levels_step
#assert_std3 v2_rec_list_cons_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecBase
