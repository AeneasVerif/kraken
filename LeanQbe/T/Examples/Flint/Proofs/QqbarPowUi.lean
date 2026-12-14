/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarScale
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRoot
public import LeanQbe.T.Examples.Flint.Proofs.QqbarUnary
public import LeanQbe.T.Examples.Flint.Proofs.QqbarPowRat
public import LeanQbe.T.Examples.Flint.Proofs.QqbarOps
public import LeanQbe.T.Examples.Flint.Proofs.QqbarBinop
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Composed Power (`60`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for function `60` (`qqbar_pow_ui`) of `Flint/Src/Qqbar.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 0. Shared Pure-Heap Helpers for `qqbar_pow_ui` & `qqbar_composed_op` -/

private theorem q_unary_smart_scale_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64} {c0 allocR allocX : Nat}
    {st : PoolState} {ar : ArenaState} {Px : FmpzPoly} {dPR dPX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hScale : Γ.Has "qqbar_poly_smart_scale" qqbarPolySmartScaleSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hGe2 : 2 ≤ Px.length)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m)
    (hK : ∀ (scH : BitVec 64) (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (scH = 0#64 ∨ ∃ sc : Int, sc ≠ 0 ∧ BigInt.Denotes st' scH sc ∧
        ∀ j : Nat, 1 ≤ j → j ≤ Px.length - 1 →
          Px.getD (Px.length - 1) 0 ∣ Px.getD (Px.length - 1 - j) 0 * polyIntPow sc j) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
        FmpzPolyUnaryCapPre st' resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m' →
      wp Γ Q X (k (scH, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_poly_smart_scale"
      (Arg.var polyPtr, Arg.var xPtr, ()) k) m := by
  unfold FmpzPolyUnaryCapPre at hm
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm
    refine q_smart_scale_step hScale hwf hwfAr hGe2 (fperm% hm)
      (fun scH st' m' hwf' hExt hsc hm' => hK scH st' m' hwf' hExt hsc
        (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm'))
  · simp only [heq, ↓reduceIte] at hm
    refine q_smart_scale_step hScale hwf hwfAr hGe2 (fperm% hm)
      (fun scH st' m' hwf' hExt hsc hm' => hK scH st' m' hwf' hExt hsc
        (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm'))

private theorem q_unary_make_monic_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 outPtr resPtr xPtr scH : BitVec 64}
    {c0 allocOut allocR allocX : Nat} {st : PoolState} {ar : ArenaState} {Px : FmpzPoly} {sc : Int}
    {dOut dPR dPX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMon : Γ.Has "qqbar_poly_make_monic_scaled" qqbarPolyMakeMonicScaledSpec)
    (hwf : st.Wf) (hwfAr : ar.Wf) (hGe2 : 2 ≤ Px.length) (hFit : Px.length ≤ allocOut)
    (hScNe : sc ≠ 0) (hScD : BigInt.Denotes st scH sc)
    (hDvd : ∀ j : Nat, 1 ≤ j → j ≤ Px.length - 1 →
      Px.getD (Px.length - 1) 0 ∣ Px.getD (Px.length - 1 - j) 0 * polyIntPow sc j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ Out : FmpzPoly, Out.length = Px.length → zPolyLead Out = 1 →
        (∀ z, evalZPolyC Out (CComplex.cMul (CReal.ofRat (sc : Rat), 0) z) = (0, 0) ↔
          evalZPolyC Px z = (0, 0)) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolyAtCap st' outPtr Out allocOut) dOut ⋆
         FmpzPolyUnaryCapPre st' resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar s0 c0 ⋆
         WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆
         FmpzPolyUnaryCapPre st' resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_make_monic_scaled"
      (Arg.var polyPtr, Arg.var outPtr, Arg.var xPtr, Arg.var scH, ()) k) m := by
  unfold FmpzPolyUnaryCapPre at hm
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm
    refine q_make_monic_scaled_step hMon hwf hwfAr hGe2 hFit hScNe hScD hDvd (fperm% hm)
      (fun rc st' m' _ hwf' hExt => ⟨fun h1 Out hL hLd hIff hm' =>
        (hK 1#64 st' m' (Or.inr rfl) hwf' hExt).1 rfl Out hL hLd hIff
          (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm'),
        fun h0 hm' => (hK 0#64 st' m' (Or.inl rfl) hwf' hExt).2 rfl
          (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm')⟩)
  · simp only [heq, ↓reduceIte] at hm
    refine q_make_monic_scaled_step hMon hwf hwfAr hGe2 hFit hScNe hScD hDvd (fperm% hm)
      (fun rc st' m' _ hwf' hExt => ⟨fun h1 Out hL hLd hIff hm' =>
        (hK 1#64 st' m' (Or.inr rfl) hwf' hExt).1 rfl Out hL hLd hIff
          (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm'),
        fun h0 hm' => (hK 0#64 st' m' (Or.inl rfl) hwf' hExt).2 rfl
          (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm')⟩)

private theorem q_unaryDomPre_mono {st1 st2 : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {dRes dX : BitVec 64 → Prop} {m : Mem 64} (hExt : st1.Extends st2)
    (h : QqbarUnaryDomPre st1 resPtr xPtr Px zx dRes dX m) :
    QqbarUnaryDomPre st2 resPtr xPtr Px zx dRes dX m := by
  unfold QqbarUnaryDomPre at h ⊢
  by_cases heq : resPtr = xPtr
  · simp only [heq, ↓reduceIte] at h ⊢; exact q_qqbarIsoAt_withDom_mono hExt h
  · simp only [heq, ↓reduceIte] at h ⊢
    have h' := sep_mono (P' := WithDom (QqbarIsoAt st2 xPtr Px zx) dX)
      (fun _ hx => q_qqbarIsoAt_withDom_mono hExt hx)
      (fperm% h : (WithDom (QqbarIsoAt st1 xPtr Px zx) dX ⋆ _) m)
    fperm h'

private theorem q_pow_ui_mono_acb {st1 st2 : PoolState} {resPtr xPtr : BitVec 64}
    {encX : AcbVal} {dER dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st1.Extends st2)
    (hm : ((if resPtr = xPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
            else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
                 WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    ((if resPtr = xPtr then WithDom (AcbAt st2 (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st2 (xPtr + 24#64) encX) dEX) ⋆ R) m := by
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have h2 := sep_mono (P' := WithDom (AcbAt st2 (resPtr + 24#64) encX) dER)
      (fun _ h => ⟨q_acbAt_mono hExt h.1, h.2⟩)
      (fperm% hm : (WithDom (AcbAt st1 (resPtr + 24#64) encX) dER ⋆ _) m)
    fperm h2
  · simp only [heq, ↓reduceIte] at hm ⊢
    have h2 := sep_mono (P' := WithDom (AcbAt st2 (xPtr + 24#64) encX) dEX)
      (fun _ h => ⟨q_acbAt_mono hExt h.1, h.2⟩)
      (fperm% hm : (WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX ⋆ _) m)
    fperm h2

private theorem q_pow_ui_mono_rest {st1 st2 : PoolState} {resPtr xPtr : BitVec 64}
    {Px : FmpzPoly} {allocR allocX : Nat} {encX : AcbVal} {dPR dER dPX dEX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st1.Extends st2)
    (hm : (FmpzPolyUnaryCapPre st1 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    (FmpzPolyUnaryCapPre st2 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st2 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st2 (xPtr + 24#64) encX) dEX) ⋆ R) m := by
  have h1 := q_fmpzPolyUnaryCapPre_mono (m := m) hExt (fperm% hm :
    (FmpzPolyUnaryCapPre st1 resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  have h2 := q_pow_ui_mono_acb (resPtr := resPtr) (xPtr := xPtr) (m := m) hExt
    (fperm% h1)
  fperm h2

private theorem q_pow_ui_4dom_merge {d1 d2 d3 d4 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (MemDom d1 ⋆ MemDom d2 ⋆ MemDom d3 ⋆ MemDom d4 ⋆ R) m) :
    (MemDom (fun j => d1 j ∨ d2 j ∨ d3 j ∨ d4 j) ⋆ R) m := by
  have h34 := q_memDom_or_sep (fperm% hm : (MemDom d3 ⋆ MemDom d4 ⋆ _) m)
  have h234 := q_memDom_or_sep (fperm% h34 :
    (MemDom d2 ⋆ MemDom (fun j => d3 j ∨ d4 j) ⋆ _) m)
  have h1234 := q_memDom_or_sep (fperm% h234 :
    (MemDom d1 ⋆ MemDom (fun j => d2 j ∨ d3 j ∨ d4 j) ⋆ _) m)
  fperm h1234

private theorem q_pow_ui_cov4 {ar0 ar1 ar2 ar3 ar4 : ArenaState}
    {d1 d2 d3 d4 : BitVec 64 → Prop}
    (hwf0 : ar0.Wf) (h1 : ar0.clearRetired.Extends ar1) (h2 : ar1.Extends ar2)
    (h3 : ar2.Extends ar3) (h4 : ar3.Extends ar4) (hwf2 : ar2.Wf)
    (hwf3 : ar3.Wf) (hwf4 : ar4.Wf)
    (hc1 : ar0.clearRetired.Conserves ar1 (fun _ => False) d1)
    (hc2 : ar1.Conserves ar2 (fun _ => False) d2)
    (hc3 : ar2.Conserves ar3 (fun _ => False) d3)
    (hc4 : ar3.Conserves ar4 (fun _ => False) d4) :
    ∀ j, ((d1 j ∨ d2 j ∨ d3 j) ∨ d4 j ∨ ar4.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar4.top - ar0.top) j := by
  have c1 : ∀ j, (d1 j ∨ ar1.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) j := fun j => by
    simpa [ArenaState.Delta, ArenaState.clearRetired] using hc1 j
  have c2 := q_arena_frame_conserve_new hwf0 h1 h2 hwf2 hc2 c1
  have c3 := q_arena_frame_conserve_new hwf0 (ArenaState.Extends.trans h1 h2) h3 hwf3 hc3 c2
  have c4 := q_arena_frame_conserve_new hwf0
    (ArenaState.Extends.trans (ArenaState.Extends.trans h1 h2) h3) h4 hwf4 hc4 c3
  intro j; simpa [or_assoc] using c4 j

private def PowUiRatPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e : BitVec 64)
    (c0 : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px : FmpzPoly) (zx : CComplex)
    (dRes dX : BitVec 64 → Prop) (R : Mem 64 → Prop) (okE : BitVec 64) (mE : Mem 64) : Prop :=
  ∃ (stE : PoolState) (arE : ArenaState) (dResE : BitVec 64 → Prop) (used : Nat),
    used ≤ c0 ∧ (okE = 0#64 ∨ okE = 1#64) ∧ stE.Wf ∧ st0.Extends stE ∧
    arE.Wf ∧ ar0.Extends arE ∧ ar0.Conserves arE dRes dResE ∧
    (okE = 1#64 → ∃ Pr : FmpzPoly,
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ region s0 used ⋆
       QqbarUnaryDomPost stE resPtr xPtr Px Pr zx (cComplexPow zx e.toNat) dResE dX ⋆ R) mE) ∧
    (okE = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ region s0 used ⋆
       QqbarUnaryDomFail stE resPtr xPtr Px zx dResE dX ⋆ R) mE)

private theorem q_pow_ui_rat_restore {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e okE :
    BitVec 64} {c0 : Nat} {st0 : PoolState} {ar0 : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {mE : Mem 64} {Q : Post [i64]}
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hP : PowUiRatPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e c0 st0 ar0 Px zx
      dRes dX R okE mE)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st0.Extends st' → ar'.Wf → ar0.Extends ar' →
      ar0.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr, (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
        QqbarUnaryDomPost st' resPtr xPtr Px Pr zx (cComplexPow zx e.toNat) dRes' dX ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
        QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' → Q (0#64, ()) m')) :
    storeOk mE i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mE i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64) ∧
    Q (okE, ()) (storeMem (storeMem mE i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64)
      (BitVec.ofNat 64 c0)) := by
  obtain ⟨stE, arE, dResE, used, hle, h01, hwfE, hExtE, hwfArE, hExtArE, hConsE, h1, h0⟩ := hP
  rcases h01 with rfl | rfl
  · have hm0 := h0 rfl
    have hAc := qqbarCtxPtrs_to_arbCtx (fperm% hm0 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ _) mE)
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (m := mE) hc0 hs0 hfit hle
      (fperm% hAc)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mE i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hC := qqbarCtxPtrs_of_arbCtx (fperm% hmR)
    exact (hQ 0#64 stE arE dResE mR0 (Or.inl rfl) hwfE hExtE hwfArE hExtArE hConsE).2 rfl
      (fperm% hC)
  · obtain ⟨Pr, hm1⟩ := h1 rfl
    have hAc := qqbarCtxPtrs_to_arbCtx (fperm% hm1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
        (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ _) mE)
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (m := mE) hc0 hs0 hfit hle
      (fperm% hAc)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mE i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hC := qqbarCtxPtrs_of_arbCtx (fperm% hmR)
    exact (hQ 1#64 stE arE dResE mR0 (Or.inr rfl) hwfE hExtE hwfArE hExtArE hConsE).1 rfl Pr
      (fperm% hC)

private def PowUiPolyPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr
    ufPtr scEH : BitVec 64) (c0 allocR allocX : Nat) (st0 : PoolState) (ar0 ar4 : ArenaState)
    (Px : FmpzPoly) (zr : CComplex) (encX : AcbVal)
    (dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okP : BitVec 64) (mP : Mem 64) : Prop :=
  ∃ stP : PoolState, (okP = 0#64 ∨ okP = 1#64) ∧ stP.Wf ∧ st0.Extends stP ∧
    (okP = 1#64 → ∃ (Rz Rad : FmpzPoly) (scZ : Int),
      scZ ≠ 0 ∧ BigInt.Denotes stP scEH scZ ∧ Rz ≠ [] ∧ Rad ≠ [] ∧
      evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0) ∧
      (∀ w, evalZPolyC Rad w = (0, 0) ↔ evalZPolyC Rz w = (0, 0)) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar4 s0 c0 ⋆ MemDom ar0.retired ⋆
       MemDom dMp ⋆ WithDom (FmpzPolyAtCap stP rzPtr Rz Px.length) dRz ⋆
       WithDom (FmpzPolyAtCap stP radPtr Rad Px.length) dRad ⋆
       WithDom (FmpzPolySlotCap ufPtr Px.length) dUf ⋆
       FmpzPolyUnaryCapPre stP resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stP (xPtr + 24#64) encX) dEX) ⋆ R) mP) ∧
    (okP = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar4 s0 c0 ⋆ MemDom ar0.retired ⋆
       MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUf ⋆
       FmpzPolyUnaryCapPre stP resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stP (xPtr + 24#64) encX) dEX) ⋆ R) mP)

/-- Frozen loop-tail bundle (excludes `ArbCtxPtrs` and `Acb` slots) to keep `framecalc` O(1). -/
private def PowUiLoopTail (ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr :
    BitVec 64) (allocR allocX : Nat) (ar0 ar4 : ArenaState) (Px Rz Rad : FmpzPoly) (encX : AcbVal)
    (dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (s : PoolState) : Mem 64 → Prop :=
  cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
  cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar4 ⋆ MemDom ar0.retired ⋆
  MemDom dMp ⋆ WithDom (FmpzPolyAtCap s rzPtr Rz Px.length) dRz ⋆
  WithDom (FmpzPolyAtCap s radPtr Rad Px.length) dRad ⋆
  WithDom (FmpzPolySlotCap ufPtr Px.length) dUf ⋆
  FmpzPolyUnaryCapPre s resPtr xPtr Px allocR allocX dPR dPX ⋆
  (if resPtr = xPtr then WithDom (AcbAt s (resPtr + 24#64) encX) dER
   else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
        WithDom (AcbAt s (xPtr + 24#64) encX) dEX) ⋆ R

private theorem q_withDom_to_memDom {P : Mem 64 → Prop} {d : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (WithDom P d ⋆ R) m) : (MemDom d ⋆ R) m :=
  sep_mono (fun _ x => x.2) h

private theorem q_pow_ui_loopTail_mono {ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr
    radPtr ufPtr : BitVec 64} {allocR allocX : Nat} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly}
    {encX : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop}
    {s1 s2 : PoolState} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
      allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R s1 ⋆ P) m) :
    (PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
      allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R s2 ⋆ P) m := by
  unfold PowUiLoopTail at hm ⊢
  fsep_apply! [q_fmpzPolyAtCap_withDom_mono hExt] at hm
  exact fperm% (q_pow_ui_mono_rest (m := m) hExt (fperm% hm))

private def PowUiScrPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr : BitVec 64)
    (c0 u2 allocR allocX : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px : FmpzPoly)
    (zr : CComplex) (encX : AcbVal) (dPR dER dPX dEX : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okS : BitVec 64) (mS : Mem 64) : Prop :=
  ∃ (stF : PoolState) (arF : ArenaState),
    (okS = 0#64 ∨ okS = 1#64) ∧ stF.Wf ∧ st0.Extends stF ∧ arF.Wf ∧ ar0.clearRetired.Extends arF ∧
    (okS = 1#64 → ∃ (Uf' : FmpzPoly) (vRes : AcbVal) (dSrc dFrame : BitVec 64 → Prop),
      Uf' ≠ [] ∧ evalZPolyC Uf' zr = (0, 0) ∧ vRes.contains zr ∧
      (∀ w, vRes.contains w → evalZPolyC Uf' w = (0, 0) → w = zr) ∧
      (∀ j, (dSrc j ∨ dFrame j ∨ arF.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAt stF ufPtr Uf') dSrc ⋆ MemDom dFrame ⋆
       FmpzPolyUnaryCapPre stF resPtr xPtr Px allocR allocX dPR dPX ⋆
       WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
       (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆ R) mS) ∧
    (okS = 0#64 → ∃ dDead : BitVec 64 → Prop,
      (∀ j, (dDead j ∨ arF.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆ MemDom ar0.retired ⋆
       MemDom dDead ⋆ FmpzPolyUnaryCapFail stF resPtr xPtr Px allocR allocX dPR dPX ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
       (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆ R) mS)

private def PowUiSelPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr zwPtr scPtr :
    BitVec 64) (c0 u2 allocR allocX : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px : FmpzPoly)
    (zr : CComplex) (scZ : Int) (encX : AcbVal)
    (dPR dER dPX dEX dMp dRz dRad : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okSel : BitVec 64) (mSel : Mem 64) : Prop :=
  ∃ (stS : PoolState) (arS : ArenaState) (dUfS : BitVec 64 → Prop),
    (okSel = 0#64 ∨ okSel = 1#64) ∧ stS.Wf ∧ st0.Extends stS ∧ arS.Wf ∧
    ar0.clearRetired.Extends arS ∧
    (∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUfS j ∨ arS.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arS.top - ar0.top) j) ∧
    (okSel = 1#64 → ∃ (Uf' : FmpzPoly) (vPow : AcbVal), Uf' ≠ [] ∧ evalZPolyC Uf' zr = (0, 0) ∧
      vPow.contains zr ∧ (∀ w, vPow.contains w → evalZPolyC Uf' w = (0, 0) → w = zr) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆
       AcbSlot zwPtr ⋆ AcbAt stS (zwPtr + 80#64) vPow ⋆ AcbSlot (zwPtr + 160#64) ⋆
       AcbSlot (zwPtr + 240#64) ⋆ ArbAt stS scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
       WithDom (FmpzPolyAt stS ufPtr Uf') dUfS ⋆ MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆
       FmpzPolyUnaryCapPre stS resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stS (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stS (xPtr + 24#64) encX) dEX) ⋆ R) mSel) ∧
    (okSel = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆ MemDom ar0.retired ⋆
       MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUfS ⋆
       FmpzPolyUnaryCapFail stS resPtr xPtr Px allocR allocX dPR dPX ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
       (if resPtr = xPtr then emp else WithDom (AcbAt stS (xPtr + 24#64) encX) dEX) ⋆ R) mSel)

private theorem q_pow_ui_ok0_to_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    ufPtr : BitVec 64} {c0 allocR allocX : Nat} {st0 stP : PoolState} {ar0 ar4 : ArenaState}
    {Px : FmpzPoly} {zr : CComplex} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP : Mem 64}
    (hwfP : stP.Wf) (hExt0P : st0.Extends stP) (hwfAr4 : ar4.Wf)
    (hExt04 : ar0.clearRetired.Extends ar4)
    (hcov : ∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar4.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar4.top - ar0.top) j)
    (hmP : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar4 s0 c0 ⋆ MemDom ar0.retired ⋆
      MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUf ⋆
      FmpzPolyUnaryCapPre stP resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stP (xPtr + 24#64) encX) dEX) ⋆ R) mP) :
    RatFrameOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr
      c0 allocR allocX st0 ar0 Px zr encX dPR dER dPX dEX (fun _ => R) 0#64 mP := by
  have hD := q_pow_ui_4dom_merge (fperm% hmP :
    (MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUf ⋆ _) mP)
  have hF := q_rat_pre_to_fail_parts (m := mP) (fperm% hD)
  exact ⟨stP, ar4, Or.inl rfl, hwfP, hExt0P, hwfAr4, hExt04, fun h => absurd h (by decide),
    fun _ => ⟨fun j => dMp j ∨ dRz j ∨ dRad j ∨ dUf j,
      fun j => by simpa [or_assoc] using hcov j, by dsimp only; fperm hF⟩⟩

private theorem q_pow_ui_scr_to_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    ufPtr : BitVec 64} {c0 u2 allocR allocX : Nat} {st0 : PoolState} {ar0 : ArenaState}
    {Px : FmpzPoly} {zr : CComplex} {encX : AcbVal}
    {dPR dER dPX dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {okS : BitVec 64} {mS : Mem 64}
    (hu2 : u2 ≤ c0) (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hS : PowUiScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr c0 u2
      allocR allocX st0 ar0 Px zr encX dPR dER dPX dEX R okS mS) :
    storeOk mS i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mS i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64) ∧
    RatFrameOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr
      c0 allocR allocX st0 ar0 Px zr encX dPR dER dPX dEX (fun _ => R) okS
      (storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 c0)) := by
  obtain ⟨stF, arF, h01, hwfF, hExt0F, hwfArF, hExtArF, h1, h0⟩ := hS
  rcases h01 with rfl | rfl
  · obtain ⟨dDead, hcov, hm0⟩ := h0 rfl
    have hAc := qqbarCtxPtrs_to_arbCtx (fperm% hm0 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ _) mS)
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (m := mS) hc0 hs0 hfit hu2
      (fperm% hAc)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hC := qqbarCtxPtrs_of_arbCtx (fperm% hmR)
    exact ⟨stF, arF, Or.inl rfl, hwfF, hExt0F, hwfArF, hExtArF, fun h => absurd h (by decide),
      fun _ => ⟨dDead, hcov, by dsimp only; fperm hC⟩⟩
  · obtain ⟨Uf', vRes, dSrc, dFrame, hNe, hEv, hCon, hUniq, hcov, hm1⟩ := h1 rfl
    have hAc := qqbarCtxPtrs_to_arbCtx (fperm% hm1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ _) mS)
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (m := mS) hc0 hs0 hfit hu2
      (fperm% hAc)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hC := qqbarCtxPtrs_of_arbCtx (fperm% hmR)
    exact ⟨stF, arF, Or.inr rfl, hwfF, hExt0F, hwfArF, hExtArF,
      fun _ => ⟨Uf', vRes, dSrc, dFrame, hNe, hEv, hCon, hUniq, hcov,
        by dsimp only; fperm hC⟩,
      fun h => absurd h (by decide)⟩

private theorem q_pow_ui_rejoin_360 {s0 zwPtr scPtr : BitVec 64} {u2 : Nat} {s : PoolState}
    {scZ : Int} {P : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 320#64) (hu2 : u2 = 360)
    (hm : (AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt s scPtr (.ball (RatBall.point (scZ : Rat))) ⋆ P) m) :
    (region s0 u2 ⋆ P) m := by
  have h4 := q_rejoin_acb4 (p := zwPtr) (m := m) (fperm% hm)
  have h1 := q_arbAt_to_region40_sep (fperm% h4 : (ArbAt s scPtr _ ⋆ _) m)
  rw [hzwEq, hscEq] at h1
  have h0 : ((region s0 320 ⋆ region (s0 + 320#64) 40) ⋆ P) m := fperm% h1
  rw [← region_split (n1 := 320) (n2 := 40) (by decide),
    show (320 : Nat) + 40 = 360 by decide, ← hu2] at h0; exact h0

private theorem q_pow_ui_poly_fail_drop {P1 P2 P3 P4 : Mem 64 → Prop}
    {d1 d2 d3 d4 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ R) m) :
    (MemDom d1 ⋆ MemDom d2 ⋆ MemDom d3 ⋆ MemDom d4 ⋆ R) m := by
  fsep_apply [q_withDom_to_memDom (d := d1), q_withDom_to_memDom (d := d2),
    q_withDom_to_memDom (d := d3), q_withDom_to_memDom (d := d4)] at hm
  exact fperm% hm

private theorem q_pow_ui_sel_fail_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX allocU : Nat}
    {st0 stS stA stRad : PoolState} {ar0 arS : ArenaState} {Px Rz Rad : FmpzPoly}
    {zr : CComplex} {scZ : Int} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUfS : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 320#64) (hu2 : u2 = 360)
    (hwfS : stS.Wf) (hExt0S : st0.Extends stS) (hwfArS : arS.Wf)
    (hExtArS : ar0.clearRetired.Extends arS)
    (hcov : ∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUfS j ∨ arS.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arS.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dMp ⋆
      AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt stA scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAtCap stS rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap stRad radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr allocU) dUfS ⋆
      FmpzPolyUnaryCapPre stS resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stS (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stS (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    PowUiSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr zwPtr scPtr
      c0 u2 allocR allocX st0 ar0 Px zr scZ encX dPR dER dPX dEX dMp dRz dRad R 0#64 m := by
  have hRg := q_pow_ui_rejoin_360 (m := m) hzwEq hscEq hu2 (fperm% hm)
  have hD1 := sep_mono (P' := MemDom dRz) (fun _ h => h.2)
    (fperm% hRg : (WithDom (FmpzPolyAtCap stS rzPtr Rz Px.length) dRz ⋆ _) m)
  have hD2 := sep_mono (P' := MemDom dRad) (fun _ h => h.2)
    (fperm% hD1 : (WithDom (FmpzPolyAtCap stRad radPtr Rad Px.length) dRad ⋆ _) m)
  have hD3 := sep_mono (P' := MemDom dUfS) (fun _ h => h.2)
    (fperm% hD2 : (WithDom (FmpzPolySlotCap ufPtr allocU) dUfS ⋆ _) m)
  have hFl := q_rat_pre_to_fail_parts (m := m) (fperm% hD3)
  exact ⟨stS, arS, dUfS, Or.inl rfl, hwfS, hExt0S, hwfArS, hExtArS, hcov,
    fun h => absurd h (by decide), fun _ => fperm% hFl⟩

private theorem q_pow_ui_rat_carve {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr :
    BitVec 64} {c0 : Nat} {st : PoolState} {ar : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64) (hle16 : 16 ≤ c0)
    (hm : (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (s0 + BitVec.ofNat 64 16) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (c0 - 16)) ⋆ region s0 16 ⋆
      region (s0 + BitVec.ofNat 64 16) (c0 - 16) ⋆ BiPool.At poolPtr st ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
      QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m) :
    ∃ (d0 : BitVec 64 → Prop) (RF : Mem 64 → Prop),
      (∀ (s : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (WithDom (QqbarIsoAt s xPtr Px zx) d0 ⋆ RF ⋆ R') m' →
        (QqbarUnaryDomPre s resPtr xPtr Px zx dRes dX ⋆ R') m') ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar (s0 + 16#64) (c0 - 16) ⋆
       BigRat.Slot s0 ⋆ WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ RF ⋆ R) m := by
  obtain ⟨hc16, hs16, hfit16⟩ := arbCtxPtrs_sub_bounds hc0 hs0 hfit hle16
  have hmA := acbCtxPtrs_to_arbCtx (m := m) hc16 hs16 hfit16
    (by unfold AcbCtxPtrs; fperm hm)
  have hmC := qqbarCtxPtrs_of_arbCtx (fperm% hmA)
  have hS := sep_mono (P' := BigRat.Slot s0) (fun _ h => q_region16_to_bigRatSlot h)
    (fperm% hmC : (region s0 16 ⋆ _) m)
  unfold QqbarUnaryDomPre at hS ⊢; by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hS ⊢
    exact ⟨dRes, emp, fun s R' m' h => fperm% h, fperm% hS⟩
  · simp only [heq, ↓reduceIte] at hS ⊢
    exact ⟨dX, WithDom (QqbarSlot resPtr) dRes, fun s R' m' h => fperm% h,
      fperm% hS⟩

private theorem q_pow_ui_rat_set_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e :
    BitVec 64} {c0 : Nat} {st0 st3 st4 st5 : PoolState} {ar ar5 : ArenaState} {Px Pr : FmpzPoly}
    {zx : CComplex} {qx : Rat} {dRes dRes5 dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle16 : 16 ≤ c0) (hwf5 : st5.Wf) (hExt03 : st0.Extends st3) (hExt34 : st3.Extends st4)
    (hExt45 : st4.Extends st5) (hwfAr5 : ar5.Wf) (hExtAr5 : ar.Extends ar5)
    (hCons5 : ar.Conserves ar5 dRes dRes5) (hzxQ : zx = (CReal.ofRat qx, 0))
    (hdenNe : polyIntPow (qx.den : Int) e.toNat ≠ 0) :
    let qr := (BigRat.mkNorm (polyIntPow qx.num e.toNat) (polyIntPow (qx.den : Int) e.toNat)
      hdenNe).toRat
    ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar5 (s0 + 16#64) (c0 - 16) ⋆
      WithDom (QqbarIsoAt st5 resPtr Pr (CReal.ofRat qr, 0)) dRes5 ⋆ BigRat.AtRat st5 s0 qr ⋆
      QqbarUnaryDomRest st3 resPtr xPtr Px zx dX ⋆ R) m →
     PowUiRatPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e c0 st0 ar Px zx
       dRes dX R 1#64 m) ∧
    ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar5 (s0 + 16#64) (c0 - 16) ⋆
      WithDom (QqbarSlot resPtr) dRes5 ⋆ BigRat.AtRat st5 s0 qr ⋆
      QqbarUnaryDomRest st3 resPtr xPtr Px zx dX ⋆ R) m →
     PowUiRatPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e c0 st0 ar Px zx
       dRes dX R 0#64 m) := by
  dsimp only; constructor
  · intro hm6
    have hRest5 := sep_mono (P' := QqbarUnaryDomRest st5 resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono (PoolState.Extends.trans hExt34 hExt45) h)
      (fperm% hm6 : (QqbarUnaryDomRest st3 resPtr xPtr Px zx dX ⋆ _) m)
    have hRg6 := q_bigRatAtRat_to_region16_sep
      (fperm% hRest5 : (BigRat.AtRat st5 s0 _ ⋆ _) m)
    have hPowEq := q_cComplexPow_ofRat_mkNorm qx e.toNat hdenNe
    rw [← hzxQ] at hPowEq; rw [hPowEq] at hRg6
    exact ⟨st5, ar5, dRes5, 16, hle16, Or.inr rfl, hwf5,
      PoolState.Extends.trans hExt03 (PoolState.Extends.trans hExt34 hExt45), hwfAr5, hExtAr5,
      hCons5, fun _ => ⟨Pr, by unfold QqbarUnaryDomPost; fperm hRg6⟩,
      fun h => absurd h (by decide)⟩
  · intro hm6
    have hRest5 := sep_mono (P' := QqbarUnaryDomRest st5 resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono (PoolState.Extends.trans hExt34 hExt45) h)
      (fperm% hm6 : (QqbarUnaryDomRest st3 resPtr xPtr Px zx dX ⋆ _) m)
    have hRg6 := q_bigRatAtRat_to_region16_sep
      (fperm% hRest5 : (BigRat.AtRat st5 s0 _ ⋆ _) m)
    exact ⟨st5, ar5, dRes5, 16, hle16, Or.inl rfl, hwf5,
      PoolState.Extends.trans hExt03 (PoolState.Extends.trans hExt34 hExt45), hwfAr5, hExtAr5,
      hCons5, fun h => absurd h (by decide),
      fun _ => by unfold QqbarUnaryDomFail; fperm hRg6⟩

private theorem q_pow_ui_bufs_to_slots {p1 p2 p3 p4 : BitVec 64} {n : Nat}
    {w1 w2 w3 w4 : List (BitVec 64)} {d1 d2 d3 d4 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (h1 : w1.length = n) (h2 : w2.length = n) (h3 : w3.length = n) (h4 : w4.length = n)
    (hm : (WithDom (FmpzPolyBufAt p1 0 w1) d1 ⋆ WithDom (FmpzPolyBufAt p2 0 w2) d2 ⋆
      WithDom (FmpzPolyBufAt p3 0 w3) d3 ⋆ WithDom (FmpzPolyBufAt p4 0 w4) d4 ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p1 n) d1 ⋆ WithDom (FmpzPolySlotCap p2 n) d2 ⋆
      WithDom (FmpzPolySlotCap p3 n) d3 ⋆ WithDom (FmpzPolySlotCap p4 n) d4 ⋆ R) m := by
  have s1 := withDom_mono_pred (P' := FmpzPolySlotCap p1 n) (fun _ h => ⟨0, w1, h1, h⟩)
    (fperm% hm : (WithDom (FmpzPolyBufAt p1 0 w1) d1 ⋆ _) m)
  have s2 := withDom_mono_pred (P' := FmpzPolySlotCap p2 n) (fun _ h => ⟨0, w2, h2, h⟩)
    (fperm% s1 : (WithDom (FmpzPolyBufAt p2 0 w2) d2 ⋆ _) m)
  have s3 := withDom_mono_pred (P' := FmpzPolySlotCap p3 n) (fun _ h => ⟨0, w3, h3, h⟩)
    (fperm% s2 : (WithDom (FmpzPolyBufAt p3 0 w3) d3 ⋆ _) m)
  have s4 := withDom_mono_pred (P' := FmpzPolySlotCap p4 n) (fun _ h => ⟨0, w4, h4, h⟩)
    (fperm% s3 : (WithDom (FmpzPolyBufAt p4 0 w4) d4 ⋆ _) m)
  fperm s4

private theorem q_pow_ui_loop_ref_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr
    radPtr ufPtr scPtr : BitVec 64} {allocR allocX : Nat} {ar0 ar4 : ArenaState}
    {Px Rz Rad : FmpzPoly} {scZ : Int} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop}
    {stR stR2 : PoolState} {m : Mem 64} (hExt : stR.Extends stR2)
    (hm : (P ⋆ ArbAt stR scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar4 ⋆ MemDom ar0.retired ⋆
      MemDom dMp ⋆ WithDom (FmpzPolyAtCap stR rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap stR radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr Px.length) dUf ⋆
      FmpzPolyUnaryCapPre stR2 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stR (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stR (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    (P ⋆ ArbAt stR2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stR2) m := by
  fsep_apply! [q_arbAt_mono hExt, q_fmpzPolyAtCap_withDom_mono hExt] at hm
  have h4 := q_pow_ui_mono_acb (resPtr := resPtr) (xPtr := xPtr) (m := m) hExt (fperm% hm)
  unfold PowUiLoopTail; fperm h4

private theorem q_pow_ui_loop_deriv_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr
    radPtr ufPtr scPtr : BitVec 64} {allocR allocX : Nat} {ar0 ar4 : ArenaState}
    {Px Rz Rad : FmpzPoly} {scZ : Int} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop}
    {st2 st3 : PoolState} {m : Mem 64} (hExt : st2.Extends st3)
    (hm : (P ⋆ ArbAt st2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar4 ⋆ MemDom ar0.retired ⋆
      MemDom dMp ⋆ WithDom (FmpzPolyAtCap st2 rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap st3 radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr Px.length) dUf ⋆
      FmpzPolyUnaryCapPre st2 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st2 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st2 (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    (P ⋆ ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st3) m := by
  fsep_apply [q_arbAt_mono hExt, q_fmpzPolyAtCap_withDom_mono (p := rzPtr) hExt] at hm
  have h3 := q_pow_ui_mono_rest (m := m) hExt (fperm% hm)
  unfold PowUiLoopTail; fperm h3

private theorem q_pow_ui_sel_ok_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr
    radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX allocU6 : Nat}
    {st0 stL st5 st6 : PoolState} {ar0 ar6 : ArenaState} {Px Rz Rad Uf' : FmpzPoly}
    {zr : CComplex} {scZ : Int} {encX vPow : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf6 : st6.Wf) (hExt06 : st0.Extends st6) (hExtL5 : stL.Extends st5) (hExt56 : st5.Extends st6)
    (hwfAr6 : ar6.Wf) (hExt06A : ar0.clearRetired.Extends ar6)
    (hcov6 : ∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUf6 j ∨ ar6.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar6.top - ar0.top) j)
    (hUne : Uf' ≠ []) (hUev : evalZPolyC Uf' zr = (0, 0)) (hCon : vPow.contains zr)
    (hUniq : ∀ w, vPow.contains w → evalZPolyC Uf' w = (0, 0) → w = zr)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dMp ⋆
      AcbSlot zwPtr ⋆ AcbAt stL (zwPtr + 80#64) vPow ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAtCap st5 rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap stL radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolyAtCap st6 ufPtr Uf' allocU6) dUf6 ⋆
      FmpzPolyUnaryCapPre st5 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st5 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st5 (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    PowUiSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr zwPtr scPtr
      c0 u2 allocR allocX st0 ar0 Px zr scZ encX dPR dER dPX dEX dMp dRz dRad R 1#64 m := by
  have hM6 := q_pow_ui_mono_rest (m := m) hExt56 (fperm% hm)
  fsep_apply [q_acbAt_mono (p := zwPtr + 80#64) (PoolState.Extends.trans hExtL5 hExt56),
    q_arbAt_mono (PoolState.Extends.trans hExtL5 hExt56),
    q_withDom_to_memDom (d := dRz), q_withDom_to_memDom (d := dRad)] at hM6
  have hUfAt := withDom_mono_pred (P' := FmpzPolyAt st6 ufPtr Uf')
    (fun _ h => fmpzPolyAtCap_to_at h)
    (fperm% hM6 : (WithDom (FmpzPolyAtCap st6 ufPtr Uf' allocU6) dUf6 ⋆ _) m)
  exact ⟨st6, ar6, dUf6, Or.inr rfl, hwf6, hExt06, hwfAr6, hExt06A, hcov6,
    fun _ => ⟨Uf', vPow, hUne, hUev, hCon, hUniq, fperm% hUfAt⟩,
    fun h => absurd h (by decide)⟩

private theorem q_pow_ui_scr_null_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr : BitVec 64} {c0 u2 allocR allocX : Nat} {st0 stP : PoolState}
    {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly} {zr : CComplex} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfP : stP.Wf) (hExt0P : st0.Extends stP) (hwfAr4 : ar4.Wf)
    (hExt04 : ar0.clearRetired.Extends ar4)
    (hcov : ∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar4.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar4.top - ar0.top) j)
    (hm : (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stP) m) :
    PowUiScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr c0 u2
      allocR allocX st0 ar0 Px zr encX dPR dER dPX dEX R 0#64 m := by
  unfold PowUiLoopTail at hm
  have hC := qqbarCtxPtrs_of_arbCtx (fperm% hm)
  fsep_apply [q_withDom_to_memDom (d := dRz), q_withDom_to_memDom (d := dRad),
    q_withDom_to_memDom (d := dUf)] at hC
  have hD3 := hC
  have hDm := q_pow_ui_4dom_merge (fperm% hD3 :
    (MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUf ⋆ _) m)
  have hFl := q_rat_pre_to_fail_parts (m := m) (fperm% hDm)
  exact ⟨stP, ar4, Or.inl rfl, hwfP, hExt0P, hwfAr4, hExt04, fun h => absurd h (by decide),
    fun _ => ⟨fun j => dMp j ∨ dRz j ∨ dRad j ∨ dUf j,
      fun j => by simpa [or_assoc] using hcov j, fperm% hFl⟩⟩

private theorem q_pow_ui_rat_norm_fail {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e :
    BitVec 64} {c0 : Nat} {st stS : PoolState} {ar : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle16 : 16 ≤ c0) (hwfS : stS.Wf) (hExtS : st.Extends stS) (hwfAr : ar.Wf)
    (hm : (BigRat.Slot s0 ⋆ QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS ar
      (s0 + 16#64) (c0 - 16) ⋆ QqbarUnaryDomPre stS resPtr xPtr Px zx dRes dX ⋆ R) m) :
    PowUiRatPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e c0 st ar Px zx
      dRes dX R 0#64 m := by
  have hRg := sep_mono (P' := region s0 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (fperm% hm : (BigRat.Slot s0 ⋆ _) m)
  have hFl := q_qqbarUnaryDom_pre_to_fail (fperm% hRg :
    (QqbarUnaryDomPre stS resPtr xPtr Px zx dRes dX ⋆ _) m)
  exact ⟨stS, ar, dRes, 16, hle16, Or.inl rfl, hwfS, hExtS, hwfAr, ArenaState.Extends.refl _,
    ArenaState.Conserves.refl _ _, fun h => absurd h (by decide), fun _ => fperm% hFl⟩

private theorem q_pow_ui_loop_cert {scZ : Int} {Rz Rad : FmpzPoly} {zx zr : CComplex}
    {encL vPow vSc vD : AcbVal} {e : Nat}
    (hzr : zr = cComplexPow zx e) (hConL : encL.contains zx)
    (hvPow : ∀ w, encL.contains w → vPow.contains (cComplexPow w e))
    (hvSc : ∀ u r, vPow.contains u → (ArbVal.ball (RatBall.point (scZ : Rat))).contains r →
      vSc.contains (u.1 * r, u.2 * r))
    (hvD : ∀ u, vSc.contains u → vD.contains (evalZPolyC (zPolyDeriv Rad) u))
    (hDZ0 : ¬ vD.contains (0, 0))
    (hRadIff : ∀ w, evalZPolyC Rad w = (0, 0) ↔ evalZPolyC Rz w = (0, 0))
    (hRzRoot : evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0)) :
    vPow.contains zr ∧
    (∀ u, vPow.contains u → vSc.contains (u.1 * CReal.ofRat (scZ : Rat),
      u.2 * CReal.ofRat (scZ : Rat))) ∧
    vSc.contains (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) ∧
    (∀ w, vSc.contains w → evalZPolyC Rz w = (0, 0) →
      w = CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) := by
  have hConPow : vPow.contains zr := by rw [hzr]; exact hvPow zx hConL
  have hPtCon : (ArbVal.ball (RatBall.point (scZ : Rat))).contains (CReal.ofRat (scZ : Rat)) := by
    unfold ArbVal.contains RatBall.point CReal.inBall; dsimp only
    rw [show (scZ : Rat) - 0 = (scZ : Rat) by grind, show (scZ : Rat) + 0 = (scZ : Rat) by grind]
    exact ⟨CReal.le_refl _, CReal.le_refl _⟩
  have hMulBox : ∀ u, vPow.contains u → vSc.contains (u.1 * CReal.ofRat (scZ : Rat),
      u.2 * CReal.ofRat (scZ : Rat)) := fun u hu => hvSc u (CReal.ofRat (scZ : Rat)) hu hPtCon
  have hConSc : vSc.contains (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) := by
    rw [← q_cComplex_mul_scale (scZ : Rat) zr]; exact hMulBox zr hConPow
  exact ⟨hConPow, hMulBox, hConSc, q_rad_deriv_isolates_rz hRadIff hConSc hRzRoot hvD hDZ0⟩

private theorem q_pow_ui_sel_slot_prep {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX : Nat} {stS : PoolState}
    {ar0 arS : ArenaState} {Px Uf' : FmpzPoly} {scZ : Int} {encX vPow : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUfS : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆
      AcbSlot zwPtr ⋆ AcbAt stS (zwPtr + 80#64) vPow ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt stS scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAt stS ufPtr Uf') dUfS ⋆ MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆
      FmpzPolyUnaryCapPre stS resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stS (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stS (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stS (xPtr + 24#64) encX) dEX) ⋆
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆
      AcbSlot zwPtr ⋆ AcbAt stS (zwPtr + 80#64) vPow ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt stS scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAt stS ufPtr Uf') dUfS ⋆ MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆
      FmpzPolyUnaryCapPre stS resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m := by
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have hS := q_withDom_acbSlot_of_at (fperm% hm :
      (WithDom (AcbAt stS (resPtr + 24#64) encX) dER ⋆ _) m)
    fperm hS
  · simp only [heq, ↓reduceIte] at hm ⊢; fperm hm

private theorem q_pow_ui_refine_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr zwPtr scPtr :
      BitVec 64} {c0 u2 allocR allocX : Nat} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly}
    {zx : CComplex} {scZ : Int} {encX encL : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop}
    {stR : PoolState} {m : Mem 64} {precArg : Arg Val i64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwfR : stR.Wf) (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0))
    (hConL : encL.contains zx) (hUniqL : ∀ w, encL.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hm : (ArbCtxPtrs arbPtr poolPtr stR (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt stR zwPtr encL ⋆ ArbAt stR scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stR ⋆ P) m)
    (hK : ∀ (rc : BitVec 64) (st2 : PoolState) (enc2 : AcbVal) (m2 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st2.Wf → stR.Extends st2 →
      (rc = 1#64 → enc2.contains zx → (∀ w, enc2.contains w → evalZPolyC Px w = (0, 0) → w = zx) →
        (ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
         AcbAt st2 zwPtr enc2 ⋆ ArbAt st2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
           allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st2 ⋆ P) m2 →
        wp Γ Q X (k (1#64, ())) m2) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
         AcbSlot zwPtr ⋆ ArbAt st2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
           allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st2 ⋆ P) m2 →
        wp Γ Q X (k (0#64, ())) m2)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zwPtr, Arg.var xPtr, precArg, ()) k) m := by
  unfold PowUiLoopTail at hm
  refine q_unary_refine_zx_step hRefine hwfR hPxNe hPxEv hConL hUniqL (fperm% hm)
    (fun rc st2 enc2 m2 h01 hwf2 hExt => ⟨fun h1 hCon2 hUniq2 hm2 => ?_, fun h0 hm2 => ?_⟩)
  · subst h1
    have hPk := q_pow_ui_loop_ref_pack (ctxPtr := ctxPtr) (resPtr := resPtr) (xPtr := xPtr)
      (rzPtr := rzPtr) (radPtr := radPtr) (ufPtr := ufPtr) (scPtr := scPtr) (ar0 := ar0)
      (ar4 := ar4) (P := ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
        AcbAt st2 zwPtr enc2 ⋆ P) (m := m2) hExt (fperm% hm2)
    exact (hK 1#64 st2 enc2 m2 h01 hwf2 hExt).1 rfl hCon2 hUniq2 (fperm% hPk)
  · subst h0
    have hPk := q_pow_ui_loop_ref_pack (ctxPtr := ctxPtr) (resPtr := resPtr) (xPtr := xPtr)
      (rzPtr := rzPtr) (radPtr := radPtr) (ufPtr := ufPtr) (scPtr := scPtr) (ar0 := ar0)
      (ar4 := ar4) (P := ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
        AcbSlot zwPtr ⋆ P) (m := m2) hExt (fperm% hm2)
    exact (hK 0#64 st2 enc2 m2 h01 hwf2 hExt).2 rfl (fperm% hPk)

private theorem q_pow_ui_eval_deriv_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr dstPtr zPtr scPtr :
      BitVec 64} {c0 u2 allocR allocX : Nat} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly}
    {scZ : Int} {encX vz : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R P : Mem 64 → Prop} {st2 : PoolState} {m : Mem 64} {wpArg : Arg Val i64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec) (hwf2 : st2.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbSlot dstPtr ⋆ AcbAt st2 zPtr vz ⋆ ArbAt st2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st2 ⋆ P) m)
    (hK : ∀ (rc : BitVec 64) (st3 : PoolState) (vD : AcbVal) (m3 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st3.Wf → st2.Extends st3 →
      (rc = 1#64 → (∀ u, vz.contains u → vD.contains (evalZPolyC (zPolyDeriv Rad) u)) →
        (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
         AcbAt st3 dstPtr vD ⋆ AcbAt st3 zPtr vz ⋆
         ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
           allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st3 ⋆ P) m3 →
        wp Γ Q X (k (1#64, ())) m3) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
         AcbSlot dstPtr ⋆ AcbAt st3 zPtr vz ⋆ ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
           allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st3 ⋆ P) m3 →
        wp Γ Q X (k (0#64, ())) m3)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var arbPtr, Arg.var dstPtr, Arg.var radPtr, Arg.var zPtr, wpArg, ()) k) m := by
  unfold PowUiLoopTail at hm
  refine q_eval_deriv_step hEvalD hwf2 (fperm% hm)
    (fun rc st3 vD m3 h01 hwf3 hExt => ⟨fun h1 hvD hm3 => ?_, fun h0 hm3 => ?_⟩)
  · subst h1
    have hPk := q_pow_ui_loop_deriv_pack (ctxPtr := ctxPtr) (resPtr := resPtr) (xPtr := xPtr)
      (rzPtr := rzPtr) (radPtr := radPtr) (ufPtr := ufPtr) (scPtr := scPtr) (ar0 := ar0)
      (ar4 := ar4) (P := ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
        AcbAt st3 dstPtr vD ⋆ AcbAt st3 zPtr vz ⋆ P) (m := m3) hExt (fperm% hm3)
    exact (hK 1#64 st3 vD m3 h01 hwf3 hExt).1 rfl hvD (fperm% hPk)
  · subst h0
    have hPk := q_pow_ui_loop_deriv_pack (ctxPtr := ctxPtr) (resPtr := resPtr) (xPtr := xPtr)
      (rzPtr := rzPtr) (radPtr := radPtr) (ufPtr := ufPtr) (scPtr := scPtr) (ar0 := ar0)
      (ar4 := ar4) (P := ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
        AcbSlot dstPtr ⋆ AcbAt st3 zPtr vz ⋆ P) (m := m3) hExt (fperm% hm3)
    exact (hK 0#64 st3 vD m3 h01 hwf3 hExt).2 rfl (fperm% hPk)

private def PowUiLoopInv (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr
    zwPtr scPtr : BitVec 64) (c0 u2 allocR allocX : Nat) (stP : PoolState) (ar0 ar4 : ArenaState)
    (Px Rz Rad : FmpzPoly) (zx : CComplex) (scZ : Int) (encX : AcbVal)
    (dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (pr : BitVec 64) (mL : Mem 64) : Prop :=
  ∃ (stL : PoolState) (encL : AcbVal),
    stL.Wf ∧ stP.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
    encL.contains zx ∧ (∀ w, encL.contains w → evalZPolyC Px w = (0, 0) → w = zx) ∧
    (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
     AcbAt stL zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
     AcbSlot (zwPtr + 240#64) ⋆ ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
     PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
       allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stL) mL

private def PowUiLoopExitPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr
    ufPtr zwPtr scPtr : BitVec 64) (c0 u2 allocR allocX : Nat) (stP : PoolState)
    (ar0 ar4 : ArenaState) (Px Rz Rad : FmpzPoly) (zr : CComplex) (scZ : Int) (encX : AcbVal)
    (dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okL : BitVec 64) (mL : Mem 64) : Prop :=
  ∃ stL : PoolState, (okL = 0#64 ∨ okL = 1#64) ∧ stL.Wf ∧ stP.Extends stL ∧
    (okL = 1#64 → ∃ (vPow vSc : AcbVal), vPow.contains zr ∧
      (∀ u, vPow.contains u → vSc.contains (u.1 * CReal.ofRat (scZ : Rat),
        u.2 * CReal.ofRat (scZ : Rat))) ∧
      vSc.contains (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) ∧
      (∀ w, vSc.contains w → evalZPolyC Rz w = (0, 0) →
        w = CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) ∧
      (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
       AcbSlot zwPtr ⋆ AcbAt stL (zwPtr + 80#64) vPow ⋆ AcbAt stL (zwPtr + 160#64) vSc ⋆
       AcbSlot (zwPtr + 240#64) ⋆ ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
       PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
         allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stL) mL) ∧
    (okL = 0#64 →
      (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
       AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       AcbSlot (zwPtr + 240#64) ⋆ ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
       PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
         allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stL) mL)

private theorem q_pow_ui_sel_set_to_scr {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX : Nat} {st0 stS : PoolState}
    {ar0 arS : ArenaState} {Px Uf' : FmpzPoly} {zr : CComplex} {scZ : Int} {encX vPow : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUfS : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 320#64) (hu2 : u2 = 360)
    (hwfS : stS.Wf) (hExt0S : st0.Extends stS) (hwfArS : arS.Wf)
    (hExtArS : ar0.clearRetired.Extends arS)
    (hcovS : ∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUfS j ∨ arS.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arS.top - ar0.top) j)
    (hUne : Uf' ≠ []) (hUev : evalZPolyC Uf' zr = (0, 0)) (hCon : vPow.contains zr)
    (hUniq : ∀ w, vPow.contains w → evalZPolyC Uf' w = (0, 0) → w = zr)
    (hm : (WithDom (AcbAt stS (resPtr + 24#64) vPow) dER ⋆ AcbAt stS (zwPtr + 80#64) vPow ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stS (xPtr + 24#64) encX) dEX) ⋆
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆
      AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 160#64) ⋆ AcbSlot (zwPtr + 240#64) ⋆
      ArbAt stS scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAt stS ufPtr Uf') dUfS ⋆ MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆
      FmpzPolyUnaryCapPre stS resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m) :
    PowUiScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr c0 u2
      allocR allocX st0 ar0 Px zr encX dPR dER dPX dEX R 1#64 m := by
  have hP1S := q_acbAt_to_slot_sep (fperm% hm : (AcbAt stS (zwPtr + 80#64) vPow ⋆ _) m)
  have hRgS := q_pow_ui_rejoin_360 (m := m) hzwEq hscEq hu2 (fperm% hP1S)
  have hD12 := q_memDom_or_sep (fperm% hRgS : (MemDom dRz ⋆ MemDom dRad ⋆ _) m)
  have hD123 := q_memDom_or_sep (fperm% hD12 :
    (MemDom dMp ⋆ MemDom (fun j => dRz j ∨ dRad j) ⋆ _) m)
  exact ⟨stS, arS, Or.inr rfl, hwfS, hExt0S, hwfArS, hExtArS,
    fun _ => ⟨Uf', vPow, dUfS, fun j => dMp j ∨ dRz j ∨ dRad j, hUne, hUev, hCon, hUniq,
      fun j => by simpa [or_left_comm, or_comm, or_assoc] using hcovS j,
      fperm% hD123⟩, fun h => absurd h (by decide)⟩

private theorem q_pow_ui_scr_carve360 {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr
    radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX : Nat} {stP : PoolState}
    {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 320#64) (hu2V : u2 = 360)
    (hm : (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stP) m) :
    (ArbSlot scPtr ⋆ AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stP) m := by
  subst u2 zwPtr scPtr
  have h1 : (region s0 (320 + 40) ⋆
      (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 360) (c0 - 360) ⋆
       PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
         allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stP)) m :=
    fperm% hm
  rw [region_split (by decide)] at h1
  have hCarve := q_carve_acb4 (p := s0) (m := m) (fperm% h1)
  have hScSl := sep_mono (P' := ArbSlot (s0 + 320#64)) (fun _ h => q_region40_to_arbSlot h)
    (fperm% hCarve : (region (s0 + 320#64) 40 ⋆ _) m)
  fperm hScSl

private theorem q_pow_ui_rat_null_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e :
    BitVec 64} {c0 : Nat} {st : PoolState} {ar : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ region s0 c0 ⋆ BiPool.At poolPtr st ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
      QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m) :
    PowUiRatPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e c0 st ar Px zx
      dRes dX R 0#64 m := by
  have hmA := acbCtxPtrs_to_arbCtx (m := m) hc0 hs0 hfit (by unfold AcbCtxPtrs; fperm hm)
  have hmC := qqbarCtxPtrs_of_arbCtx (fperm% hmA)
  have hmF := q_qqbarUnaryDom_pre_to_fail (fperm% hmC :
    (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  exact ⟨st, ar, dRes, 0, Nat.zero_le _, Or.inl rfl, hwfSt, PoolState.Extends.refl _, hwfAr,
    ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _, fun h => absurd h (by decide),
    fun _ => by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
      region_zero]; fperm hmF⟩

private theorem q_pow_ui_rat_cells_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    hn hd : BitVec 64} {c0 : Nat} {st1 st3 : PoolState} {ar : ArenaState} {Px : FmpzPoly}
    {zx : CComplex} {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hc16 : c0 - 16 < 2 ^ 58) (hs16 : 0 < (s0 + 16#64).toNat)
    (hfit16 : (s0 + 16#64).toNat + (c0 - 16) < 2 ^ 64) (hExt : st1.Extends st3)
    (hm : (BiPool.At poolPtr st3 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (s0 + 16#64) ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (c0 - 16)) ⋆
      FlintArenaAt arenaPtr ar ⋆ region (s0 + 16#64) (c0 - 16) ⋆ cell64 s0 hn ⋆
      cell64 (s0 + 8#64) hd ⋆ QqbarUnaryDomPre st1 resPtr xPtr Px zx dRes dX ⋆ R) m) :
    (BigRat.Slot s0 ⋆ QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar
      (s0 + 16#64) (c0 - 16) ⋆ QqbarUnaryDomPre st3 resPtr xPtr Px zx dRes dX ⋆ R) m := by
  have hC := qqbarCtxPtrs_pack (m := m) hc16 hs16 hfit16 (fperm% hm)
  have hU := sep_mono (P' := QqbarUnaryDomPre st3 resPtr xPtr Px zx dRes dX)
    (fun _ h => q_unaryDomPre_mono hExt h)
    (fperm% hC : (QqbarUnaryDomPre st1 resPtr xPtr Px zx dRes dX ⋆ _) m)
  obtain ⟨ma, mb, hu, hdj, ha, hb⟩ := sep_iff.mp
    (fperm% hU : ((cell64 s0 hn ⋆ cell64 (s0 + 8#64) hd) ⋆ _) m)
  have h1 : (BigRat.Slot s0 ⋆ _) m := sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨hn, hd, ha⟩, hb⟩
  fperm h1

private theorem q_pow_ui_tail_to_ctx {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr
    radPtr ufPtr : BitVec 64} {c0 u2 allocR allocX : Nat} {st : PoolState} {ar0 ar4 : ArenaState}
    {Px Rz Rad : FmpzPoly} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st ⋆ P) m) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar4
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      MemDom ar0.retired ⋆ MemDom dMp ⋆ WithDom (FmpzPolyAtCap st rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap st radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr Px.length) dUf ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ P ⋆ R) m := by
  unfold PowUiLoopTail at hm
  have hC := qqbarCtxPtrs_of_arbCtx (fperm% hm :
    (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar4 ⋆ _)) m)
  fperm hC

private theorem q_pow_ui_sel0_to_scr {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr :
    BitVec 64} {c0 u2 allocR allocX : Nat} {st0 stS : PoolState} {ar0 arS : ArenaState}
    {Px : FmpzPoly} {zr : CComplex} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUfS : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfS : stS.Wf) (hExt0S : st0.Extends stS) (hwfArS : arS.Wf)
    (hExtArS : ar0.clearRetired.Extends arS)
    (hcovS : ∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUfS j ∨ arS.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arS.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆ MemDom ar0.retired ⋆
      MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUfS ⋆
      FmpzPolyUnaryCapFail stS resPtr xPtr Px allocR allocX dPR dPX ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stS (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    PowUiScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr c0 u2
      allocR allocX st0 ar0 Px zr encX dPR dER dPX dEX R 0#64 m := by
  have hD := q_pow_ui_4dom_merge (fperm% hm :
    (MemDom dMp ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUfS ⋆ _) m)
  exact ⟨stS, arS, Or.inl rfl, hwfS, hExt0S, hwfArS, hExtArS, fun h => absurd h (by decide),
    fun _ => ⟨fun j => dMp j ∨ dRz j ∨ dRad j ∨ dUfS j,
      fun j => by simpa [or_assoc] using hcovS j, fperm% hD⟩⟩

private def PowUiScaleEPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr scH e :
    BitVec 64) (c0 allocR allocX : Nat) (st1 : PoolState) (ar0 : ArenaState) (Px : FmpzPoly)
    (encX : AcbVal) (dPR dER dPX dEX : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (scEH : BitVec 64) (m2 : Mem 64) : Prop :=
  ∃ st2 : PoolState, st2.Wf ∧ st1.Extends st2 ∧
    (scEH = 0#64 ∨ ∃ scZ : Int, scZ ≠ 0 ∧ BigInt.Denotes st2 scH scZ ∧
      BigInt.Denotes st2 scEH (polyIntPow scZ e.toNat) ∧
      ∀ j : Nat, 1 ≤ j → j ≤ Px.length - 1 →
        Px.getD (Px.length - 1) 0 ∣ Px.getD (Px.length - 1 - j) 0 * polyIntPow scZ j) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar0.clearRetired s0 c0 ⋆
     MemDom ar0.retired ⋆ FmpzPolyUnaryCapPre st2 resPtr xPtr Px allocR allocX dPR dPX ⋆
     (if resPtr = xPtr then WithDom (AcbAt st2 (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st2 (xPtr + 24#64) encX) dEX) ⋆ R) m2

private theorem q_pow_ui_rat_norm_ok_prep {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr :
    BitVec 64} {c0 : Nat} {st3 st4 : PoolState} {ar : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {br : BigRat} {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hc16 : c0 - 16 < 2 ^ 58) (hs16 : 0 < (s0 + 16#64).toNat)
    (hfit16 : (s0 + 16#64).toNat + (c0 - 16) < 2 ^ 64)
    (hm : (BiPool.At poolPtr st4 ⋆ BigRat.At st4 s0 br ⋆ cell64 ctxPtr polyPtr ⋆
      cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (s0 + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (c0 - 16)) ⋆ FlintArenaAt arenaPtr ar ⋆
      region (s0 + 16#64) (c0 - 16) ⋆ QqbarUnaryDomPre st3 resPtr xPtr Px zx dRes dX ⋆ R) m) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar (s0 + 16#64) (c0 - 16) ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ BigRat.AtRat st4 s0 br.toRat ⋆
      QqbarUnaryDomRest st3 resPtr xPtr Px zx dX ⋆ R) m := by
  have hC := qqbarCtxPtrs_pack (m := m) hc16 hs16 hfit16 (fperm% hm)
  have hAt := sep_mono (P' := BigRat.AtRat st4 s0 br.toRat) (fun _ h => q_bigRat_at_to_atRat h)
    (fperm% hC : (BigRat.At st4 s0 br ⋆ _) m)
  have hFl := q_qqbarUnaryDom_pre_to_fail (fperm% hAt :
    (QqbarUnaryDomPre st3 resPtr xPtr Px zx dRes dX ⋆ _) m)
  unfold QqbarUnaryDomFail at hFl; fperm hFl

private theorem q_pow_ui_rat_norm0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e :
    BitVec 64} {c0 : Nat} {st st3 st4 : PoolState} {ar : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle16 : 16 ≤ c0) (hc16 : c0 - 16 < 2 ^ 58) (hs16 : 0 < (s0 + 16#64).toNat)
    (hfit16 : (s0 + 16#64).toNat + (c0 - 16) < 2 ^ 64)
    (hwf4 : st4.Wf) (hExt03 : st.Extends st3) (hExt34 : st3.Extends st4) (hwfAr : ar.Wf)
    (hm : (BiPool.At poolPtr st4 ⋆ BigRat.Slot s0 ⋆ cell64 ctxPtr polyPtr ⋆
      cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (s0 + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (c0 - 16)) ⋆ FlintArenaAt arenaPtr ar ⋆
      region (s0 + 16#64) (c0 - 16) ⋆ QqbarUnaryDomPre st3 resPtr xPtr Px zx dRes dX ⋆ R) m) :
    PowUiRatPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e c0 st ar Px zx
      dRes dX R 0#64 m := by
  have hC := qqbarCtxPtrs_pack (m := m) hc16 hs16 hfit16 (fperm% hm)
  have hU := sep_mono (P' := QqbarUnaryDomPre st4 resPtr xPtr Px zx dRes dX)
    (fun _ h => q_unaryDomPre_mono hExt34 h)
    (fperm% hC : (QqbarUnaryDomPre st3 resPtr xPtr Px zx dRes dX ⋆ _) m)
  exact q_pow_ui_rat_norm_fail hle16 hwf4 (PoolState.Extends.trans hExt03 hExt34) hwfAr
    (fperm% hU)

private theorem q_pow_ui_poly_fail_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr scEH : BitVec 64} {c0 allocR allocX : Nat} {st0 st1 st2 : PoolState}
    {ar0 ar4 : ArenaState} {Px : FmpzPoly} {zr : CComplex} {encX : AcbVal}
    {P1 P2 P3 P4 : Mem 64 → Prop} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf2 : st2.Wf) (hExt02 : st0.Extends st2) (hExt12 : st1.Extends st2)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar4 s0 c0 ⋆ MemDom ar0.retired ⋆
      WithDom P1 dMp ⋆ WithDom P2 dRz ⋆ WithDom P3 dRad ⋆ WithDom P4 dUf ⋆
      FmpzPolyUnaryCapPre st1 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    PowUiPolyPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr scEH
      c0 allocR allocX st0 ar0 ar4 Px zr encX dPR dER dPX dEX dMp dRz dRad dUf R 0#64 m := by
  have hM := q_pow_ui_mono_rest (m := m) hExt12 (fperm% hm)
  have hD := q_pow_ui_poly_fail_drop (fperm% hM :
    (WithDom P1 dMp ⋆ WithDom P2 dRz ⋆ WithDom P3 dRad ⋆ WithDom P4 dUf ⋆ _) m)
  exact ⟨st2, Or.inl rfl, hwf2, hExt02, fun h => absurd h (by decide),
    fun _ => fperm% hD⟩

private theorem q_pow_ui_loop_pow0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX : Nat}
    {stP stL st1 : PoolState} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly} {zr : CComplex}
    {scZ : Int} {encX encL : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf1 : st1.Wf) (hExtPL : stP.Extends stL) (hExtL1 : stL.Extends st1)
    (hm : (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stL) m) :
    PowUiLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr
      zwPtr scPtr c0 u2 allocR allocX stP ar0 ar4 Px Rz Rad zr scZ encX dPR dER dPX dEX
      dMp dRz dRad dUf R 0#64 m := by
  fsep_apply [q_arbAt_mono hExtL1, q_acbAt_to_slot_sep (p := zwPtr)] at hm
  have hT := q_pow_ui_loopTail_mono (m := m) hExtL1 (fperm% hm)
  exact ⟨st1, Or.inl rfl, hwf1, PoolState.Extends.trans hExtPL hExtL1,
    fun h => absurd h (by decide), fun _ => fperm% hT⟩

private theorem q_pow_ui_loop_mul0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX : Nat}
    {stP stL st1 st2 : PoolState} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly} {zr : CComplex}
    {scZ : Int} {encX encL vPow : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf2 : st2.Wf) (hExtPL : stP.Extends stL) (hExtL1 : stL.Extends st1) (hExt12 : st1.Extends st2)
    (hm : (ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encL ⋆ AcbAt st2 (zwPtr + 80#64) vPow ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt st2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stL) m) :
    PowUiLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr
      zwPtr scPtr c0 u2 allocR allocX stP ar0 ar4 Px Rz Rad zr scZ encX dPR dER dPX dEX
      dMp dRz dRad dUf R 0#64 m := by
  have hExtL2 := PoolState.Extends.trans hExtL1 hExt12
  fsep_apply [q_acbAt_to_slot_sep (p := zwPtr), q_acbAt_to_slot_sep (p := zwPtr + 80#64)] at hm
  have hT := q_pow_ui_loopTail_mono (m := m) hExtL2 (fperm% hm)
  exact ⟨st2, Or.inl rfl, hwf2, PoolState.Extends.trans hExtPL hExtL2,
    fun h => absurd h (by decide), fun _ => fperm% hT⟩

private theorem q_pow_ui_loop_ref_drop {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX : Nat}
    {st1 st2 st3 : PoolState} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly} {scZ : Int}
    {encX encL vPow vSc : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt12 : st1.Extends st2) (hExt23 : st2.Extends st3)
    (hm : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encL ⋆ AcbAt st2 (zwPtr + 80#64) vPow ⋆ AcbAt st3 (zwPtr + 160#64) vSc ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st3) m) :
    (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st3 zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st3) m := by
  fsep_apply [q_acbAt_to_slot_sep (p := zwPtr + 80#64), q_acbAt_to_slot_sep (p := zwPtr + 160#64),
    q_acbAt_mono (p := zwPtr) (PoolState.Extends.trans hExt12 hExt23)] at hm
  exact fperm% hm

private theorem q_pow_ui_sel_unsc0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX allocU6 : Nat}
    {st0 stL st5 st6 : PoolState} {ar0 ar4 ar5 ar6 : ArenaState} {Px Rz Rad : FmpzPoly}
    {zr : CComplex} {scZ : Int} {encX vPow : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf5 dUf6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 320#64) (hu2V : u2 = 360)
    (hwfAr : ar0.Wf) (hwf6 : st6.Wf) (hExt05 : st0.Extends st5) (hExt56 : st5.Extends st6)
    (hwfAr6 : ar6.Wf) (hExt04 : ar0.clearRetired.Extends ar4) (hExt45 : ar4.Extends ar5)
    (hExt56A : ar5.Extends ar6) (hCons56 : ar5.Conserves ar6 dUf5 dUf6)
    (hcov5 : ∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUf5 j ∨ ar5.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar5.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dMp ⋆
      AcbSlot zwPtr ⋆ AcbAt stL (zwPtr + 80#64) vPow ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAtCap st5 rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap stL radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr allocU6) dUf6 ⋆
      FmpzPolyUnaryCapPre st5 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st5 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st5 (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    PowUiSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr zwPtr scPtr
      c0 u2 allocR allocX st0 ar0 Px zr scZ encX dPR dER dPX dEX dMp dRz dRad R 0#64 m := by
  have hcov6 := q_arena_frame_conserve hwfAr (ArenaState.Extends.trans hExt04 hExt45) hExt56A
    hwfAr6 hCons56 hcov5
  have hM6 := q_pow_ui_mono_rest (m := m) hExt56 (fperm% hm)
  fsep_apply [q_fmpzPolyAtCap_withDom_mono (p := rzPtr) hExt56,
    q_acbAt_to_slot_sep (p := zwPtr + 80#64)] at hM6
  exact q_pow_ui_sel_fail_pack hzwEq hscEq hu2V hwf6 (PoolState.Extends.trans hExt05 hExt56)
    hwfAr6 (ArenaState.Extends.trans (ArenaState.Extends.trans hExt04 hExt45) hExt56A) hcov6
    (fperm% hM6)

private theorem q_pow_ui_sel_sqf0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX allocU5 : Nat}
    {st0 stL st5 : PoolState} {ar0 ar4 ar5 : ArenaState} {Px Rz Rad : FmpzPoly}
    {zr : CComplex} {scZ : Int} {encX vPow : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf dUf5 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 320#64) (hu2V : u2 = 360)
    (hwfAr : ar0.Wf) (hwf5 : st5.Wf) (hExt0L : st0.Extends stL) (hExtL5 : stL.Extends st5)
    (hwfAr5 : ar5.Wf) (hExt04 : ar0.clearRetired.Extends ar4) (hExt45 : ar4.Extends ar5)
    (hCons45 : ar4.Conserves ar5 dUf dUf5)
    (hcov4 : ∀ j, ((dMp j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar4.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar4.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar5
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dMp ⋆
      AcbSlot zwPtr ⋆ AcbAt stL (zwPtr + 80#64) vPow ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAtCap st5 rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap stL radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr allocU5) dUf5 ⋆
      FmpzPolyUnaryCapPre stL resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    PowUiSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr zwPtr scPtr
      c0 u2 allocR allocX st0 ar0 Px zr scZ encX dPR dER dPX dEX dMp dRz dRad R 0#64 m := by
  have hcov5 := q_arena_frame_conserve hwfAr hExt04 hExt45 hwfAr5 hCons45 hcov4
  have hM5 := q_pow_ui_mono_rest (m := m) hExtL5 (fperm% hm)
  have hS1 := q_acbAt_to_slot_sep (fperm% hM5 : (AcbAt stL (zwPtr + 80#64) vPow ⋆ _) m)
  exact q_pow_ui_sel_fail_pack hzwEq hscEq hu2V hwf5 (PoolState.Extends.trans hExt0L hExtL5)
    hwfAr5 (ArenaState.Extends.trans hExt04 hExt45) hcov5 (fperm% hS1)

private theorem q_pow_ui_alloc4_fail_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr scEH : BitVec 64} {c0 allocR allocX : Nat} {st2 : PoolState}
    {ar0 ar4 : ArenaState} {Px : FmpzPoly} {zr : CComplex} {encX : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {PMp PRz PRad PUf R : Mem 64 → Prop}
    {m6 : Mem 64} (hwf2 : st2.Wf)
    (hMpDom : ∀ m', PMp m' → MemDom dMp m') (hRzDom : ∀ m', PRz m' → MemDom dRz m')
    (hRadDom : ∀ m', PRad m' → MemDom dRad m') (hUfDom : ∀ m', PUf m' → MemDom dUf m')
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar4 s0 c0 ⋆ MemDom ar0.retired ⋆
      PMp ⋆ PRz ⋆ PRad ⋆ PUf ⋆ FmpzPolyUnaryCapPre st2 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st2 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st2 (xPtr + 24#64) encX) dEX) ⋆ R) m6) :
    PowUiPolyPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr scEH
      c0 allocR allocX st2 ar0 ar4 Px zr encX dPR dER dPX dEX dMp dRz dRad dUf R 0#64 m6 := by
  have h1 := sep_mono (P' := MemDom dMp) hMpDom (fperm% hm : (PMp ⋆ _) m6)
  have h2 := sep_mono (P' := MemDom dRz) hRzDom (fperm% h1 : (PRz ⋆ _) m6)
  have h3 := sep_mono (P' := MemDom dRad) hRadDom (fperm% h2 : (PRad ⋆ _) m6)
  have h4 := sep_mono (P' := MemDom dUf) hUfDom (fperm% h3 : (PUf ⋆ _) m6)
  exact ⟨st2, Or.inl rfl, hwf2, PoolState.Extends.refl _, fun h => absurd h (by decide),
    fun _ => fperm% h4⟩

private theorem q_pow_ui_bufs4_prep {mpPtr rzPtr radPtr ufPtr : BitVec 64} {n : Nat}
    {aN : Arg Val i64} {wsM wsZ wsR wsU : List (BitVec 64)}
    {dMp dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (haN : aN.val.toNat = n) (hn : n ≠ 0)
    (hM : wsM.length = if aN.val.toNat = 0 then 1 else aN.val.toNat)
    (hZ : wsZ.length = if aN.val.toNat = 0 then 1 else aN.val.toNat)
    (hR : wsR.length = if aN.val.toNat = 0 then 1 else aN.val.toNat)
    (hU : wsU.length = if aN.val.toNat = 0 then 1 else aN.val.toNat)
    (hm : (WithDom (FmpzPolyBufAt mpPtr 0 wsM) dMp ⋆ WithDom (FmpzPolyBufAt rzPtr 0 wsZ) dRz ⋆
      WithDom (FmpzPolyBufAt radPtr 0 wsR) dRad ⋆ WithDom (FmpzPolyBufAt ufPtr 0 wsU) dUf ⋆ R) m) :
    (WithDom (FmpzPolySlotCap mpPtr n) dMp ⋆ WithDom (FmpzPolySlotCap rzPtr n) dRz ⋆
      WithDom (FmpzPolySlotCap radPtr n) dRad ⋆ WithDom (FmpzPolySlotCap ufPtr n) dUf ⋆ R) m :=
  q_pow_ui_bufs_to_slots
    (by rw [hM, haN]; simp [hn]) (by rw [hZ, haN]; simp [hn])
    (by rw [hR, haN]; simp [hn]) (by rw [hU, haN]; simp [hn]) hm

private theorem q_pow_ui_poly_ok_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    mpPtr rzPtr radPtr ufPtr scEH : BitVec 64} {c0 allocR allocX eN : Nat}
    {st2 st4 st5 : PoolState} {ar0 ar4 : ArenaState} {Px Mp Rz Rad : FmpzPoly} {zx : CComplex}
    {scZ : Int} {encX : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m9 : Mem 64} (hwf5 : st5.Wf) (hExt25 : st2.Extends st5)
    (hExt45 : st4.Extends st5) (hscNe : scZ ≠ 0)
    (hscED : BigInt.Denotes st2 scEH (polyIntPow scZ eN)) (hRzNe : Rz ≠ []) (hRadNe : Rad ≠ [])
    (hRzRt : evalZPolyC Rz
      (CComplex.cMul (CReal.ofRat ((polyIntPow scZ eN : Int) : Rat), 0) (cComplexPow zx eN)) =
      (0, 0))
    (hRadIff : ∀ w, evalZPolyC Rad w = (0, 0) ↔ evalZPolyC Rz w = (0, 0))
    (hm9 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar4 s0 c0 ⋆ MemDom ar0.retired ⋆
      WithDom (FmpzPolyAtCap st4 mpPtr Mp Px.length) dMp ⋆
      WithDom (FmpzPolyAtCap st5 rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap st5 radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr Px.length) dUf ⋆
      FmpzPolyUnaryCapPre st4 resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st4 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st4 (xPtr + 24#64) encX) dEX) ⋆ R) m9) :
    PowUiPolyPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr scEH
      c0 allocR allocX st2 ar0 ar4 Px (cComplexPow zx eN) encX dPR dER dPX dEX dMp dRz dRad dUf R
      1#64 m9 := by
  have hM9 := q_pow_ui_mono_rest (m := m9) hExt45 (fperm% hm9)
  have hMDm := sep_mono (P' := MemDom dMp) (fun _ h => h.2)
    (fperm% hM9 : (WithDom (FmpzPolyAtCap st4 mpPtr Mp Px.length) dMp ⋆ _) m9)
  exact ⟨st5, Or.inr rfl, hwf5, hExt25,
    fun _ => ⟨Rz, Rad, polyIntPow scZ eN, q_polyIntPow_ne_zero hscNe eN,
      BigInt.Denotes.mono hExt25 hscED, hRzNe, hRadNe, hRzRt, hRadIff, fperm% hMDm⟩,
    fun h => absurd h (by decide)⟩

private def PowUiRefJoin (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr
    ufPtr zwPtr scPtr : BitVec 64) (c0 u2 allocR allocX : Nat) (stL : PoolState)
    (ar0 ar4 : ArenaState) (Px Rz Rad : FmpzPoly) (scZ : Int) (encX encL : AcbVal)
    (dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop) (R : Mem 64 → Prop) (mRef : Mem 64) :
    Prop :=
  ∃ stR : PoolState, stR.Wf ∧ stL.Extends stR ∧
    (ArbCtxPtrs arbPtr poolPtr stR (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
     AcbAt stR zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
     AcbSlot (zwPtr + 240#64) ⋆ ArbAt stR scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
     PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
       allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stR) mRef

private theorem q_pow_ui_loop_cert_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX eN : Nat}
    {stP stL st1 st2 st3 : PoolState} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly}
    {zx zr : CComplex} {scZ : Int} {encX encL vPow vSc vD : AcbVal}
    {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hwf3 : st3.Wf) (hExtPL : stP.Extends stL) (hExtL3 : stL.Extends st3) (hExt23 : st2.Extends st3)
    (hzr : zr = cComplexPow zx eN) (hConL : encL.contains zx)
    (hvPow : ∀ u, encL.contains u → vPow.contains (cComplexPow u eN))
    (hvSc : ∀ u y, vPow.contains u → ArbVal.contains y (.ball (RatBall.point (scZ : Rat))) →
      vSc.contains (u.1 * y, u.2 * y))
    (hvD : ∀ u, vSc.contains u → vD.contains (evalZPolyC (zPolyDeriv Rad) u))
    (hDNe0 : ¬ vD.contains (0, 0))
    (hRadIff : ∀ z, evalZPolyC Rad z = (0, 0) ↔ evalZPolyC Rz z = (0, 0))
    (hRzRoot : evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0))
    (hm3 : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encL ⋆ AcbAt st2 (zwPtr + 80#64) vPow ⋆ AcbAt st3 (zwPtr + 160#64) vSc ⋆
      AcbAt st3 (zwPtr + 240#64) vD ⋆ ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st3) m3) :
    PowUiLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr
      zwPtr scPtr c0 u2 allocR allocX stP ar0 ar4 Px Rz Rad zr scZ encX dPR dER dPX dEX dMp dRz
      dRad dUf R 1#64 m3 := by
  obtain ⟨hConPow, hMulBox, hConSc, hIsoRz⟩ :=
    q_pow_ui_loop_cert hzr hConL hvPow hvSc hvD hDNe0 hRadIff hRzRoot
  have hS3 := q_acbAt_to_slot_sep (fperm% hm3 : (AcbAt st3 (zwPtr + 240#64) vD ⋆ _) m3)
  have hS0 := q_acbAt_to_slot_sep (fperm% hS3 : (AcbAt st1 zwPtr encL ⋆ _) m3)
  have hP3 := sep_mono (P' := AcbAt st3 (zwPtr + 80#64) vPow) (fun _ h => q_acbAt_mono hExt23 h)
    (fperm% hS0 : (AcbAt st2 (zwPtr + 80#64) vPow ⋆ _) m3)
  exact ⟨st3, Or.inr rfl, hwf3, PoolState.Extends.trans hExtPL hExtL3,
    fun _ => ⟨vPow, vSc, hConPow, hMulBox, hConSc, hIsoRz, fperm% hP3⟩,
    fun h => absurd h (by decide)⟩

private theorem q_pow_ui_ref_drop_vD {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR allocX : Nat}
    {stL st1 st2 st3 : PoolState} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly} {scZ : Int}
    {encX encL vPow vSc vD : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m3 : Mem 64} (hwf3 : st3.Wf) (hExtL3 : stL.Extends st3)
    (hExt12 : st1.Extends st2) (hExt23 : st2.Extends st3)
    (hm3 : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encL ⋆ AcbAt st2 (zwPtr + 80#64) vPow ⋆ AcbAt st3 (zwPtr + 160#64) vSc ⋆
      AcbAt st3 (zwPtr + 240#64) vD ⋆ ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R st3) m3) :
    PowUiRefJoin ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr zwPtr
      scPtr c0 u2 allocR allocX stL ar0 ar4 Px Rz Rad scZ encX encL dPR dER dPX dEX dMp dRz dRad
      dUf R m3 := by
  have hS3 := q_acbAt_to_slot_sep (fperm% hm3 : (AcbAt st3 (zwPtr + 240#64) vD ⋆ _) m3)
  exact ⟨st3, hwf3, hExtL3, q_pow_ui_loop_ref_drop hExt12 hExt23 (fperm% hS3)⟩

private theorem q_pow_ui_entry_loads {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr :
    BitVec 64} {c0 allocR allocX : Nat} {st : PoolState} {ar : ArenaState} {Px : FmpzPoly}
    {encX : AcbVal} {dPR dER dPX dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    loadVal m i64 ctxPtr = some polyPtr ∧ loadVal m i64 (polyPtr + 8#64) = some arenaPtr ∧
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired s0 c0 ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (MemDom ar.retired ⋆
       (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R)) m := by
  have hm0 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R)) m := fperm% hm
  have hP := q_qqbarCtxPtrs_load_poly hm0; have hA := q_qqbarCtxPtrs_load_arena hm0
  have hmEnt := qqbarCtxPtrs_enter_frame hm0
  obtain ⟨_, _, _, huEnt⟩ := qqbarCtxPtrs_unpack (fperm% hmEnt :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired s0 c0 ⋆ _) m)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at huEnt; dsimp only [ArenaState.clearRetired] at huEnt
    exact loadVal_cell64 (fperm% huEnt)
  exact ⟨hP, hA, hldTop, fperm% hmEnt⟩

private theorem q_pow_ui_scr_enter {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr
    radPtr ufPtr : BitVec 64} {c0 allocR allocX : Nat} {stP : PoolState} {ar0 ar4 : ArenaState}
    {Px Rz Rad : FmpzPoly} {encX : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mP : Mem 64}
    (hmP1 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar4 s0 c0 ⋆
      MemDom ar0.retired ⋆ MemDom dMp ⋆ WithDom (FmpzPolyAtCap stP rzPtr Rz Px.length) dRz ⋆
      WithDom (FmpzPolyAtCap stP radPtr Rad Px.length) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr Px.length) dUf ⋆
      FmpzPolyUnaryCapPre stP resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stP (xPtr + 24#64) encX) dEX) ⋆ R) mP) :
    loadVal mP i64 (arbPtr + 8#64) = some s0 ∧
    loadVal mP i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 c0) ∧
    (ArbCtxPtrs arbPtr poolPtr stP s0 c0 ⋆
     PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
       allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stP) mP := by
  have hAcP := qqbarCtxPtrs_to_arbCtx (fperm% hmP1 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar4 s0 c0 ⋆ _) mP)
  refine ⟨arbCtxPtrs_load_scr hAcP, arbCtxPtrs_load_cap hAcP, ?_⟩
  unfold PowUiLoopTail; fperm hAcP

private theorem q_pow_ui_rad_len_load {radPtr : BitVec 64} {n : Nat} {stP : PoolState}
    {Rad : FmpzPoly} {dRad : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap stP radPtr Rad n) dRad ⋆ R) m) :
    loadVal m i64 (radPtr + 8#64) = some (BitVec.ofNat 64 Rad.length) := by
  obtain ⟨_, _, _, _, _, _, _, _, hu⟩ := fmpzPolyAtCap_unpack (withDom_elim hm)
  exact loadVal_cell64 (fperm% hu)

private theorem q_pow_ui_ref1_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr
    radPtr ufPtr zwPtr scPtr pr : BitVec 64} {c0 u2 allocR allocX : Nat}
    {stP stL stR stR2 : PoolState} {ar0 ar4 : ArenaState} {Px Rz Rad : FmpzPoly} {zx : CComplex}
    {scZ : Int} {encX encR2 : AcbVal} {dPR dER dPX dEX dMp dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mR2 : Mem 64} (hwfR2 : stR2.Wf) (hExtPL : stP.Extends stL)
    (hExtLR : stL.Extends stR) (hExtR2 : stR.Extends stR2) (hpr128 : 128 ≤ pr.toNat)
    (hpr4096 : pr.toNat ≤ 4096) (hConR2 : encR2.contains zx)
    (hUniqR2 : ∀ w, encR2.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hmR2 : (ArbCtxPtrs arbPtr poolPtr stR2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt stR2 zwPtr encR2 ⋆ ArbAt stR2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      PowUiLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr rzPtr radPtr ufPtr
        allocR allocX ar0 ar4 Px Rz Rad encX dPR dER dPX dEX dMp dRz dRad dUf R stR2 ⋆
      (AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆ AcbSlot (zwPtr + 240#64))) mR2) :
    8192 - (pr * 2#64).toNat < 8192 - pr.toNat ∧
    PowUiLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr ufPtr zwPtr
      scPtr c0 u2 allocR allocX stP ar0 ar4 Px Rz Rad zx scZ encX dPR dER dPX dEX dMp dRz dRad
      dUf R (pr * 2#64) mR2 := by
  have hpr2 : (pr * 2#64).toNat = pr.toNat * 2 := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, stR2, encR2, hwfR2,
    PoolState.Extends.trans hExtPL (PoolState.Extends.trans hExtLR hExtR2),
    by omega, by omega, hConR2, hUniqR2, fperm% hmR2⟩

/-! ## 60. `qqbar_pow_ui_wp` -/

theorem qqbar_pow_ui_wp (Γ : Env)
    (hIsOne : Γ.Has "qqbar_is_one" qqbarIsOneSpec) (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec)
    (hOne : Γ.Has "qqbar_one" (qqbarConstFullSpec (1, 0)))
    (hIsZero : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hZero : Γ.Has "qqbar_zero" (qqbarConstFullSpec (0, 0)))
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetQ : Γ.Has "qqbar_get_fmpq" qqbarGetFmpqFullSpec)
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hSetQ : Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec)
    (hSmartScale : Γ.Has "qqbar_poly_smart_scale" qqbarPolySmartScaleSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpec)
    (hMakeMonic : Γ.Has "qqbar_poly_make_monic_scaled" qqbarPolyMakeMonicScaledSpec)
    (hCompPow : Γ.Has "fmpz_poly_composed_pow_monic" fmpzPolyComposedPowMonicPtrsSpec)
    (hRzRad : Γ.Has "qqbar_rz_to_rad" qqbarRzToRadSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec) (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hAcbPow : Γ.Has "acb_pow_ui" acbPowUiFullSpec)
    (hAcbMulArb : Γ.Has "acb_mul_arb" acbMulArbFullSpec)
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hSelSqf : Γ.Has "qqbar_select_sqfree_factor" qqbarSelectSqfreeFactorSpec)
    (hUnscale : Γ.Has "qqbar_poly_unscale" qqbarPolyUnscaleSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hSimp : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec) :
    ∀ xs m Q X, qqbarPowUiFullSpec xs m Q X → Func.wp Γ qqbar_pow_ui.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, e, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_pow_ui, qqbar_pow_ui_body]
  refine wp_join0 (fun m1 => m = m1 ∧ (e = 0#64 ∨ zx = (1, 0)))
    (fun _ m1 ⟨hmEq, h1c⟩ => by
      subst hmEq
      have hpow1 : cComplexPow zx e.toNat = (1, 0) :=
        h1c.elim (fun h => h ▸ q_cComplexPow_zero zx) (fun h => h ▸ q_cComplexPow_one_base e.toNat)
      rw [hpow1] at hQ; exact q_unary_const_call hOne hwfSt hwfAr hm hQ) (fun _ hGoOne => ?_)
  fbranch he0 heNz; · exact hGoOne m ⟨rfl, Or.inl he0⟩
  obtain ⟨Rx, hmIx⟩ := q_qqbarUnaryDom_x_iso (fperm% hm :
    (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  refine wp_call_spec hIsOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIx, fun rc1 h011 hIs1 => ?_⟩
  dsimp only; fbranch h1Nz h10; · exact hGoOne m ⟨rfl, Or.inr (hIs1 (h011.resolve_left h1Nz))⟩
  fbranch he1 heN1
  · have hpowE1 : cComplexPow zx e.toNat = zx := by
      rw [show e = 1#64 from he1]; exact q_cComplexPow_one zx
    rw [hpowE1] at hQ; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, R,
      hwfSt, hwfAr, hm, fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 h1 Px hm',
         fun h0 hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 h0 hm'⟩⟩
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIx, fun rc0 h010 hIs0 => ?_⟩
  dsimp only; fbranch h0Nz h00
  · have heGe1 : 1 ≤ e.toNat := by
      have : e.toNat ≠ 0 := fun h => heNz (BitVec.eq_of_toNat_eq (by simpa using h)); omega
    have hpow0 : cComplexPow zx e.toNat = (0, 0) := by
      rw [hIs0 (h010.resolve_left h0Nz)]; exact q_cComplexPow_zero_base heGe1
    rw [hpow0] at hQ; exact q_unary_const_call hZero hwfSt hwfAr hm hQ
  obtain ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hPxNe, hPxEv, hConX, hUniqX, hdRes, hdX,
    hmSp⟩ := q_qqbarUnaryDom_split (fperm% hm :
      (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  have ⟨_, _, _, hPxNorm, _, _, hltX, _, _, hldLenX, _, _⟩ := q_fmpzPolyUnaryCapPre_x_reads (m := m)
    (fperm% hmSp : (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  have hPxGe2 : 2 ≤ Px.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPxLenNat : (BitVec.ofNat 64 Px.length).toNat = Px.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hc0, hs0, hfit, _⟩ := qqbarCtxPtrs_unpack (fperm% hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  have hldPoly0 := q_qqbarCtxPtrs_load_poly (fperm% hm)
  have hldPool0 := q_qqbarCtxPtrs_load_pool (fperm% hm)
  have hldArb0 := q_qqbarCtxPtrs_load_arb (fperm% hm)
  fsteps_straight; refine ⟨polyPtr, hldPoly0, ?_⟩; fsteps_straight; refine ⟨poolPtr, hldPool0, ?_⟩
  fsteps_straight; refine ⟨arbPtr, hldArb0, ?_⟩; fsteps_straight
  refine ⟨BitVec.ofNat 64 Px.length, hldLenX, ?_⟩
  fbranch hlen2 hlenN2
  · have hAc0 := qqbarCtxPtrs_to_arbCtx (fperm% hm :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    obtain ⟨_, _, _, hAcb0⟩ := arbCtxPtrs_to_acbCtx hAc0; unfold AcbCtxPtrs at hAcb0
    fsteps_straight; refine ⟨s0, arbCtxPtrs_load_scr hAc0, ?_⟩
    fsteps_straight; refine ⟨BitVec.ofNat 64 c0, arbCtxPtrs_load_cap hAc0, ?_⟩; fsteps_straight
    refine wp_call_spec hArbAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, s0, c0, _, hc0, hs0, hfit, fperm% hAcb0, fun rPtr m1 hres => ?_⟩
    dsimp only
    let RP := PowUiRatPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr e c0 st ar
      Px zx dRes dX R
    fjoin_vars (inv := fun okE mE => RP okE mE)
    · exact fun hE => by fsteps_straight; exact q_pow_ui_rat_restore hc0 hs0 hfit hE hQ
    have hOut := hJ; rcases hres with ⟨hr0, hm1⟩ | ⟨hrEq, hrNz, hle16, hm1⟩
    · subst hr0; fguard; fsteps_straight
      exact hOut 0#64 m1 (q_pow_ui_rat_null_pack hc0 hs0 hfit hwfSt hwfAr (fperm% hm1))
    subst rPtr; fguard; fsteps_straight
    have hal16 : ((if BitVec.toNat (16 : BitVec 64) = 0 then 8
        else BitVec.toNat (16 : BitVec 64)) + 7) / 8 * 8 = 16 := by decide
    rw [hal16] at hle16 hm1
    obtain ⟨d0, RF, hRepack, hmIso1⟩ := q_pow_ui_rat_carve (resPtr := resPtr) (dRes := dRes)
      (dX := dX) (m := m1) hc0 hs0 hfit hle16 (fperm% hm1)
    refine wp_call_spec hGetQ ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0 + 16#64, c0 - 16, st, ar, Px, zx, d0, RF ⋆ R,
      hwfSt, hwfAr, fperm% hmIso1, fun rc1 st1 m2 _ hwf1 hExt01 =>
        ⟨fun h1 qx hzxQ hm2 => ?_, fun h0 hm2 => ?_⟩⟩
    · subst h1; dsimp only; fguard
      have hU2 := hRepack st1 (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar
        (s0 + 16#64) (c0 - 16) ⋆ BigRat.AtRat st1 s0 qx ⋆ R) m2 (fperm% hm2)
      obtain ⟨hn, hd, hdn, hdd, hmR2⟩ := q_bigRat_atRat_unpack (fperm% hU2 :
        (BigRat.AtRat st1 s0 qx ⋆ _) m2)
      obtain ⟨hc16', hs16', hfit16', hu2⟩ := qqbarCtxPtrs_unpack (fperm% hmR2 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar (s0 + 16#64) (c0 - 16) ⋆ _) m2)
      fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
      refine ⟨hn, loadVal_cell64 (fperm% hu2), ?_⟩; fsteps_straight
      refine q_pow_bi_step hPowBi hwf1 hdn (fperm% hu2) (fun pn st2 m3 hwf2 hExt12 hpn hm3 => ?_)
      fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
      refine ⟨hd, loadVal_cell64 (fperm% hm3), ?_⟩; fsteps_straight
      refine q_pow_bi_step hPowBi hwf2 (BigInt.Denotes.mono hExt12 hdd) (fperm% hm3)
        (fun pd st3 m4 hwf3 hExt23 hpd hm4 => ?_)
      have hExt03 := PoolState.Extends.trans hExt01 (PoolState.Extends.trans hExt12 hExt23)
      have hS4 := q_pow_ui_rat_cells_pack (m := m4) hc16' hs16' hfit16'
        (PoolState.Extends.trans hExt12 hExt23) (fperm% hm4)
      fjoin_vars (inv := fun ok2 m2 => RP ok2 m2)
      · exact fun h => by fsteps_straight; exact hOut ok2 m2 h
      have hIn := hJ; fbranch hpnNz hpn0; rotate_left
      · fsteps_straight; exact hIn 0#64 m4 (q_pow_ui_rat_norm_fail hle16 hwf3 hExt03 hwfAr hS4)
      fbranch hpdNz hpd0; rotate_left
      · fsteps_straight; exact hIn 0#64 m4 (q_pow_ui_rat_norm_fail hle16 hwf3 hExt03 hwfAr hS4)
      obtain ⟨_, _, _, hu4⟩ := qqbarCtxPtrs_unpack (fperm% hS4 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar (s0 + 16#64) (c0 - 16) ⋆ _) m4)
      fsteps_straight; refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
      refine ⟨st3, polyIntPow qx.num e.toNat, polyIntPow (qx.den : Int) e.toNat, _, hwf3,
        BigInt.Denotes.mono hExt23 (hpn.resolve_left hpnNz), hpd.resolve_left hpdNz,
        fperm% hu4, fun rcN st4 m5 _ hwf4 hExt34 =>
          ⟨fun h1N hdenNe hm5 => ?_, fun h0N hm5 => ?_⟩⟩
      · subst h1N; dsimp only; fguard
        have hFail5 := q_pow_ui_rat_norm_ok_prep (m := m5) hc16' hs16' hfit16' (fperm% hm5)
        fsteps_straight; refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0 + 16#64, c0 - 16, st4, ar,
          (BigRat.mkNorm (polyIntPow qx.num e.toNat) (polyIntPow (qx.den : Int) e.toNat)
            hdenNe).toRat,
          dRes, QqbarUnaryDomRest st3 resPtr xPtr Px zx dX ⋆ R, hwf4, hwfAr, fperm% hFail5,
          fun rcS st5 ar5 dRes5 m6 _ hwf5 hExt45 hwfAr5 hExtAr5 hCons5 =>
            ⟨fun h1S Pr hm6 => by
              subst h1S; fsteps_straight
              exact hIn 1#64 m6 ((q_pow_ui_rat_set_pack (Pr := Pr) hle16 hwf5 hExt03
                hExt34 hExt45 hwfAr5 hExtAr5 hCons5 hzxQ hdenNe).1 (fperm% hm6)),
             fun h0S hm6 => by
              subst h0S; fsteps_straight
              exact hIn 0#64 m6 ((q_pow_ui_rat_set_pack (Pr := Px) hle16 hwf5 hExt03
                hExt34 hExt45 hwfAr5 hExtAr5 hCons5 hzxQ hdenNe).2 (fperm% hm6))⟩⟩
      · subst h0N; dsimp only; fguard; fsteps_straight
        exact hIn 0#64 m5 (q_pow_ui_rat_norm0_pack (m := m5) hle16 hc16' hs16' hfit16' hwf4
          hExt03 hExt34 hwfAr (fperm% hm5))
    · subst h0; dsimp only; fguard; fsteps_straight
      have hU2 := hRepack st1 (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar
        (s0 + 16#64) (c0 - 16) ⋆ BigRat.Slot s0 ⋆ R) m2 (fperm% hm2)
      exact hOut 0#64 m2 (q_pow_ui_rat_norm_fail hle16 hwf1 hExt01 hwfAr (fperm% hU2))
  obtain ⟨hldP, hldA, hldTop, hmEnt⟩ := q_pow_ui_entry_loads (m := m) (fperm% hmSp)
  fsteps_straight; refine ⟨polyPtr, hldP, ?_⟩; fsteps_straight; refine ⟨arenaPtr, hldA, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩; fsteps_straight
  refine ⟨BitVec.ofNat 64 Px.length, hldLenX, ?_⟩; fsteps_straight
  refine ⟨polyPtr, hldP, ?_⟩; fsteps_straight
  refine q_unary_smart_scale_step hSmartScale hwfSt (ArenaState.Wf.clearRetired hwfAr) hPxGe2 hmEnt
    (fun scH st1 m1 hwf1 hExt01 hsc hm1 => ?_)
  have hM1 := q_pow_ui_mono_acb (resPtr := resPtr) (xPtr := xPtr) (m := m1) hExt01 (fperm% hm1)
  let ScP := PowUiScaleEPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr scH e c0
    allocR allocX st1 ar Px encX dPR dER dPX dEX R
  fjoin_vars (inv := fun scEH m2 => ScP scEH m2); rotate_left
  · fsteps_straight; fbranch hsc0 hscNz
    · fsteps_straight
      exact hJ 0#64 m1 ⟨st1, hwf1, PoolState.Extends.refl _, Or.inl rfl, fperm% hM1⟩
    obtain ⟨scZ, hscNe, hscD, hscDvd⟩ := hsc.resolve_left hscNz
    obtain ⟨_, _, _, hu1⟩ := qqbarCtxPtrs_unpack (fperm% hM1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar.clearRetired s0 c0 ⋆ _) m1)
    fsteps_straight; refine q_pow_bi_step hPowBi hwf1 hscD (fperm% hu1)
      (fun scEH st2 m2 hwf2 hExt12 hscED hm2 => ?_); fsteps_straight
    have hC2 := qqbarCtxPtrs_pack (m := m2) hc0 hs0 hfit (fperm% hm2)
    have hM2 := q_pow_ui_mono_rest (m := m2) hExt12 (fperm% hC2)
    exact hJ scEH m2 ⟨st2, hwf2, hExt12, hscED.imp_right fun hD =>
      ⟨scZ, hscNe, BigInt.Denotes.mono hExt12 hscD, hD, hscDvd⟩, fperm% hM2⟩
  rintro ⟨st2, hwf2, hExt12, hscE, hm2⟩; have hExt02 := PoolState.Extends.trans hExt01 hExt12
  have hd1Eq : BitVec.ofNat 64 Px.length - (1 : BitVec 64) + 1 = BitVec.ofNat 64 Px.length := by
    bv_omega
  obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (fperm% hm2 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar.clearRetired s0 c0 ⋆ _) m2)
  fsteps_straight; rw [hd1Eq]
  refine q_unary_alloc_zp_step hAllocZp (ArenaState.Wf.clearRetired hwfAr)
    (by dsimp only [Arg.val]; omega) (fperm% hu2)
    (fun mpPtr ar1 dMp PMp m3 hwfAr1 hExtAr1 hCons1 hMpNz hMpDom hm3 => ?_)
  fsteps_straight; rw [hd1Eq]
  refine q_unary_alloc_zp_step hAllocZp hwfAr1 (by dsimp only [Arg.val]; omega)
    (fperm% hm3) (fun rzPtr ar2 dRz PRz m4 hwfAr2 hExtAr2 hCons2 hRzNz hRzDom hm4 => ?_)
  fsteps_straight; rw [hd1Eq]
  refine q_unary_alloc_zp_step hAllocZp hwfAr2 (by dsimp only [Arg.val]; omega) (fperm% hm4)
    (fun radPtr ar3 dRad PRad m5 hwfAr3 hExtAr3 hCons3 hRadNz hRadDom hm5 => ?_)
  fsteps_straight; rw [hd1Eq]
  refine q_unary_alloc_zp_step hAllocZp hwfAr3 (by dsimp only [Arg.val]; omega)
    (fperm% hm5) (fun ufPtr ar4 dUf PUf m6 hwfAr4 hExtAr4 hCons4 hUfNz hUfDom hm6 => ?_)
  have hExt04 := ArenaState.Extends.trans (ArenaState.Extends.trans hExtAr1 hExtAr2)
    (ArenaState.Extends.trans hExtAr3 hExtAr4)
  have hcov4 := q_pow_ui_cov4 hwfAr hExtAr1 hExtAr2 hExtAr3 hExtAr4 hwfAr2 hwfAr3 hwfAr4
    hCons1 hCons2 hCons3 hCons4
  have hC6 := qqbarCtxPtrs_pack (m := m6) hc0 hs0 hfit (fperm% hm6)
  let zr := cComplexPow zx e.toNat
  let PPost := PowUiPolyPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr
    ufPtr scEH c0 allocR allocX st2 ar ar4 Px zr encX dPR dER dPX dEX dMp dRz dRad dUf R
  let FPost := RatFrameOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr
    c0 allocR allocX st ar Px zr encX dPR dER dPX dEX (fun _ => R)
  fjoin_vars (inv := fun okP mP => PPost okP mP); rotate_left
  · have hPExit := hJ
    have hm6D : PPost 0#64 m6 :=
      q_pow_ui_alloc4_fail_pack hwf2 hMpDom hRzDom hRadDom hUfDom (fperm% hC6)
    fsteps_straight; fbranch hscENz hscE0; rotate_left; · fsteps_straight; exact hPExit 0#64 m6 hm6D
    fbranch hmpNz hmp0; rotate_left; · fsteps_straight; exact hPExit 0#64 m6 hm6D
    fbranch hrzNz hrz0; rotate_left; · fsteps_straight; exact hPExit 0#64 m6 hm6D
    fbranch hradNz hrad0; rotate_left; · fsteps_straight; exact hPExit 0#64 m6 hm6D
    fbranch hufNz huf0; rotate_left; · fsteps_straight; exact hPExit 0#64 m6 hm6D
    obtain ⟨scZ, hscNe, hscD, hscED, hscDvd⟩ := hscE.resolve_left hscENz
    obtain ⟨wsM, hwsML, rfl⟩ := hMpNz hmpNz; obtain ⟨wsZ, hwsZL, rfl⟩ := hRzNz hrzNz
    obtain ⟨wsR, hwsRL, rfl⟩ := hRadNz hradNz; obtain ⟨wsU, hwsUL, rfl⟩ := hUfNz hufNz
    have hS6U := q_pow_ui_bufs4_prep (n := Px.length) (m := m6)
      (by dsimp only [Arg.val]; exact hPxLenNat) (by omega) hwsML hwsZL hwsRL hwsUL (fperm% hC6)
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
    refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (fperm% hS6U), ?_⟩; fsteps_straight
    refine q_unary_make_monic_step hMakeMonic hwf2 hwfAr4 hPxGe2 (Nat.le_refl _) hscNe hscD hscDvd
      (fperm% hS6U) (fun rcM st3 m7 _ hwf3 hExt23 =>
        ⟨fun h1M Mp hMpL hMpLd hMpIff hm7 => ?_, fun h0M hm7 => ?_⟩)
    · subst h1M; dsimp only; fguard
      have hM7 := q_pow_ui_mono_acb (resPtr := resPtr) (xPtr := xPtr) (m := m7) hExt23 (fperm% hm7)
      have ⟨_, _, _, hMpNorm, _⟩ := fmpzPolyAtCap_unpack (withDom_elim
        (fperm% hM7 : (WithDom (FmpzPolyAtCap st3 mpPtr Mp Px.length) dMp ⋆ _) m7))
      fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
      refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (fperm% hM7), ?_⟩; fsteps_straight
      refine q_composed_pow_monic_step hCompPow hwf3 hwfAr4 (by omega) hMpLd (fperm% hM7)
        (fun rcC st4 m8 _ hwf4 hExt34 => ⟨fun h1C Rz hRzL _ hRzCh hm8 => ?_, fun h0C hm8 => ?_⟩)
      · subst h1C; dsimp only; fguard
        have hM8 := q_pow_ui_mono_rest (m := m8) hExt34 (fperm% hm8)
        have hRzNe : Rz ≠ [] := fun h => by rw [h] at hRzL; simp at hRzL; omega
        fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
        refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (fperm% hM8), ?_⟩; fsteps_straight
        refine q_rz_to_rad_step (allocRad := Px.length) hRzRad hwf4 hwfAr4 hRzNe (by omega)
          (fperm% hM8) (fun rcR st5 m9 _ hwf5 hExt45 =>
            ⟨fun h1R Rad hRadNe hRadIff hm9 => ?_, fun h0R hm9 => ?_⟩)
        · subst h1R; dsimp only; fguard; fsteps_straight
          exact hPExit 1#64 m9 (q_pow_ui_poly_ok_pack hwf5
            (PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34 hExt45)) hExt45 hscNe
            hscED hRzNe hRadNe (q_composed_pow_root hPxEv hMpNorm (by omega) hMpLd hMpIff hRzCh)
            hRadIff (fperm% hm9))
        · subst h0R; dsimp only; fguard; fsteps_straight
          exact hPExit 0#64 m9 (q_pow_ui_poly_fail_pack (m := m9) hwf5
            (PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34 hExt45)) hExt45
            (fperm% hm9))
      · subst h0C; dsimp only; fguard; fsteps_straight
        exact hPExit 0#64 m8 (q_pow_ui_poly_fail_pack (m := m8) hwf4
          (PoolState.Extends.trans hExt23 hExt34) hExt34 (fperm% hm8))
    · subst h0M; dsimp only; fguard; fsteps_straight
      have hM7 := q_pow_ui_mono_acb (resPtr := resPtr) (xPtr := xPtr) (m := m7) hExt23 (fperm% hm7)
      exact hPExit 0#64 m7 (q_pow_ui_poly_fail_pack (m := m7) hwf3 hExt23
        (PoolState.Extends.refl _) (fperm% hM7))
  rintro ⟨stP, hokP01, hwfP, hExt2P, hP1, hP0⟩; have hExt0P := PoolState.Extends.trans hExt02 hExt2P
  fjoin_vars (inv := fun okF mF => FPost okF mF)
  · rintro ⟨stF, arF, hokF01, hwfF, hExt0F, hwfArF, hExtArF, hF1, hF0⟩
    fsteps_straight; fbranch hokF0 hokFNz
    · obtain ⟨dDead, hcovD, hmF0⟩ := hF0 hokF0; dsimp only at hmF0
      obtain ⟨hokRel, hRet0⟩ := q_rat_frame_fail_release (RExtra := fun _ => R) hwfF hExt0F hwfAr
        hwfArF hExtArF hcovD hPxNe hPxEv hConX hUniqX hdRes hdX (fperm% hmF0) hQ
      fsteps_straight; refine ⟨hokRel, ?_⟩; fsteps_straight; dsimp only [Arg.val]; exact hRet0
    obtain ⟨Uf', vRes, dSrc, dFrame, hUfNe, hUfEv, hConR, hUniqR, hcovS, hmF1⟩ :=
      hF1 (hokF01.resolve_left hokFNz)
    fjoin_vars (inv := fun rc mR => Q (rc, ()) mR); · exact fun h => by fsteps_straight; exact h
    have hRet := hJ; fsteps_straight
    refine q_unary_commit_step hCommit hwfF hwfArF hwfAr hExtArF hcovS (fperm% hmF1)
      (fun rc arOut allocR' dPR' mC _ => ⟨fun h1C hwfO hExtO hConsO hmC => ?_, fun h0C hmC => ?_⟩)
    · subst h1C; dsimp only at hmC ⊢; fguard; fsteps_straight
      exact q_rat_tail_simplify (RExtra := fun _ => R) hSimp hwfF hExt0F hwfO hExtO hConsO
        hPxNe hPxEv hConX hUniqX hUfNe hUfEv hConR hUniqR hdRes hdX (fun _ h => h)
        (fperm% hmC) (fun rc m' h => by fsteps_straight; exact hRet rc m' h) hQ
    · subst h0C; dsimp only at hmC ⊢; fguard; fsteps_straight
      exact hRet 0#64 mC (q_rat_frame_commit0_fail (RExtra := fun _ => R) hwfF hExt0F hwfAr
        hPxNe hPxEv hConX hUniqX hdRes hdX (fperm% hmC) hQ)
  have hFinalExit := hJ; fsteps_straight; fbranch hokPNz hokP0; rotate_left
  · fsteps_straight; rw [hokP0]
    exact hFinalExit 0#64 mP (q_pow_ui_ok0_to_frame hwfP hExt0P hwfAr4 hExt04 hcov4 (hP0 hokP0))
  obtain ⟨Rz, Rad, scZ, hscZNe, hscZD, hRzNe, hRadNe, hRzRoot, hRadIff, hmP1⟩ :=
    hP1 (hokP01.resolve_left hokPNz)
  obtain ⟨hldS, hldC, hAcPT⟩ := q_pow_ui_scr_enter hmP1
  fsteps_straight; refine ⟨s0, hldS, ?_⟩; fsteps_straight
  refine ⟨BitVec.ofNat 64 c0, hldC, ?_⟩; fsteps_straight
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 320) (Nat.zero_le c0) hc0 hs0 hfit (by decide)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
        fperm hAcPT) (fun zwPtr u1 mS1 hu1 hmS1 hZwOk => ?_)
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 40) hu1 hc0 hs0 hfit (by decide)
    (fperm% hmS1) (fun scPtr u2 mS2 hu2 hmS2 hScOk => ?_)
  let SPost := PowUiScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr c0 u2
    allocR allocX st ar Px zr encX dPR dER dPX dEX R
  fjoin_vars (inv := fun okS mS => SPost okS mS)
  · exact fun hS => by
      obtain ⟨hok1, hok2, hF⟩ := q_pow_ui_scr_to_frame hu2 hc0 hs0 hfit hS
      fsteps_straight; refine ⟨hok1, ?_⟩; fsteps_straight; refine ⟨hok2, ?_⟩
      fsteps_straight; dsimp only [Arg.val]; exact hFinalExit okS _ hF
  have hScrExit := hJ; fsteps_straight
  have hScrNull : SPost 0#64 mS2 :=
    q_pow_ui_scr_null_pack hwfP hExt0P hwfAr4 hExt04 hcov4 (fperm% hmS2)
  fbranch hzwNz hzw0; rotate_left; · fsteps_straight; exact hScrExit 0#64 mS2 hScrNull
  fbranch hscNz hsc0; rotate_left; · fsteps_straight; exact hScrExit 0#64 mS2 hScrNull
  obtain ⟨hzwEq0, hu1Eq⟩ := hZwOk hzwNz; obtain ⟨hscEq0, hu2Eq⟩ := hScOk hscNz
  have hzwEq : zwPtr = s0 := by rw [hzwEq0]; exact BitVec.add_zero s0
  have hu2V : u2 = 360 := by omega
  have hscEq : scPtr = s0 + 320#64 := by rw [hscEq0, show u1 = 320 by omega]
  have hScSl := q_pow_ui_scr_carve360 (m := mS2) hzwEq hscEq hu2V (fperm% hmS2)
  fsteps_straight; refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
  refine ⟨stP, scZ, _, hwfP, hscZD, fperm% hScSl, fun mS3 hmS3 => ?_⟩
  dsimp only; fguard; unfold PowUiLoopTail at hmS3; fsteps_straight
  refine q_unary_acb_set_zx (resPtr := resPtr) hAcbSet hwfP (fperm% hmS3) (fun mS4 hmS4 => ?_)
  obtain ⟨_, _, _, hAcb4⟩ := arbCtxPtrs_to_acbCtx (fperm% hmS4 :
    (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ _) mS4)
  unfold AcbCtxPtrs at hAcb4; fsteps_straight
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨stP, Rad, Px.length, dRad, _, hwfP, fperm% hAcb4, fun mbits => ?_⟩
  fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
  refine ⟨BitVec.ofNat 64 Rad.length, q_pow_ui_rad_len_load (fperm% hmS4), ?_⟩; fsteps_straight
  let LInv := PowUiLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr
    ufPtr zwPtr scPtr c0 u2 allocR allocX stP ar ar4 Px Rz Rad zx scZ encX dPR dER dPX dEX
    dMp dRz dRad dUf R
  let LExit := PowUiLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr
    radPtr ufPtr zwPtr scPtr c0 u2 allocR allocX stP ar ar4 Px Rz Rad zr scZ encX dPR dER dPX dEX
    dMp dRz dRad dUf R
  have h180 : (1#64 : BitVec 64) * 80 = 80#64 := rfl
  have h280 : (2#64 : BitVec 64) * 80 = 160#64 := rfl
  have h380 : (3#64 : BitVec 64) * 80 = 240#64 := rfl
  fjoin_vars (inv := fun okL prL mL => let _ := prL; LExit okL mL); rotate_left
  · have hLoopExit := hJ
    fwhile_vars (μ := fun pr => 8192 - pr.toNat) (inv := fun pr mL => LInv pr mL); rotate_left
    · fsteps_straight; exact hJ 128#64 mS4 ⟨stP, encX, hwfP, PoolState.Extends.refl _, by decide,
        by decide, hConX, hUniqX, by unfold PowUiLoopTail; fperm hmS4⟩
    rintro ⟨stL, encL, hwfL, hExtPL, hpr128, hprLe, hConL, hUniqL, hmL⟩
    fsteps_straight; fbranch hprOk hprGt; rotate_left
    · have hS0 := q_acbAt_to_slot_sep (fperm% hmL : (AcbAt stL zwPtr encL ⋆ _) mL)
      fsteps_straight; exact hLoopExit 0#64 pr mL ⟨stL, Or.inl rfl, hwfL, hExtPL,
        fun h => absurd h (by decide), fun _ => fperm% hS0⟩
    have hpr4096 : pr.toNat ≤ 4096 := hprOk
    fsteps_straight; refine wp_call_spec hClamp ?_
    dsimp only [vals, Arg.val, qqbarClampPrecSpec]; fsteps_straight; rw [h180]
    refine q_acb_pow_ui_step hAcbPow hwfL (fperm% hmL)
      (fun rcP st1 vPow m1 _ hwf1 hExtL1 => ⟨fun h1P hvPow hm1 => ?_, fun h0P hm1 => ?_⟩)
    rotate_left
    · subst h0P; dsimp only; fguard; fsteps_straight
      exact hLoopExit 0#64 pr m1 (q_pow_ui_loop_pow0_pack hwf1 hExtPL hExtL1 (fperm% hm1))
    subst h1P; dsimp only; fguard; fsep_apply [q_arbAt_mono (p := scPtr) hExtL1] at hm1
    fsteps_straight; rw [h280, h180]
    refine q_acb_mul_arb_disj_step hAcbMulArb hwf1 (fperm% hm1)
      (fun rcM st2 vSc m2 _ hwf2 hExt12 => ⟨fun h1M hvSc hm2 => ?_, fun h0M hm2 => ?_⟩)
    rotate_left
    · subst h0M; dsimp only; fguard; fsteps_straight
      exact hLoopExit 0#64 pr m2 (q_pow_ui_loop_mul0_pack hwf2 hExtPL hExtL1 hExt12 (fperm% hm2))
    subst h1M; dsimp only; fguard; have hExtL2 := PoolState.Extends.trans hExtL1 hExt12
    have hT2 := q_pow_ui_loopTail_mono (m := m2) hExtL2 (fperm% hm2)
    let RefJ := PowUiRefJoin ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr rzPtr radPtr
      ufPtr zwPtr scPtr c0 u2 allocR allocX stL ar ar4 Px Rz Rad scZ encX encL dPR dER dPX dEX dMp
      dRz dRad dUf R
    refine wp_join0 RefJ (fun _ mRef ⟨stR, hwfR, hExtLR, hmRef⟩ => by
        fsteps_straight
        refine q_pow_ui_refine_step hRefine hwfR hPxNe hPxEv hConL hUniqL (fperm% hmRef)
          (fun rcRf stR2 encR2 mR2 _ hwfR2 hExtR2 =>
            ⟨fun h1R hConR2 hUniqR2 hmR2 => ?_, fun h0R hmR2 => ?_⟩)
        · subst h1R; dsimp only; fguard
          obtain ⟨hDec, hInv⟩ := q_pow_ui_ref1_pack (mR2 := mR2) hwfR2 hExtPL hExtLR hExtR2 hpr128
            hpr4096 hConR2 hUniqR2 (fperm% hmR2)
          fsteps_straight; exact hBack (pr * 2#64) mR2 hDec hInv
        · subst h0R; dsimp only; fguard; fsteps_straight
          exact hLoopExit 0#64 pr mR2 ⟨stR2, Or.inl rfl, hwfR2,
            PoolState.Extends.trans hExtPL (PoolState.Extends.trans hExtLR hExtR2),
            fun h => absurd h (by decide), fun _ => fperm% hmR2⟩)
      (fun _ hGoRef => ?_)
    fsteps_straight; rw [h380, h280]
    refine q_pow_ui_eval_deriv_step hEvalD hwf2 (fperm% hT2)
      (fun rcD st3 vD m3 _ hwf3 hExt23 => ⟨fun h1D hvD hm3 => ?_, fun h0D hm3 => ?_⟩)
    rotate_left
    · subst h0D; dsimp only; fguard; fsteps_straight
      exact hGoRef m3 ⟨st3, hwf3, PoolState.Extends.trans hExtL2 hExt23,
        q_pow_ui_loop_ref_drop hExt12 hExt23 (fperm% hm3)⟩
    subst h1D; dsimp only; fguard; have hExtL3 := PoolState.Extends.trans hExtL2 hExt23
    fsteps_straight; rw [h380]
    refine q_unary_acb_zero_step hAcbZero hwf3 (fperm% hm3) (fun rcDZ hDZ0 hmDZ => ?_)
    fbranch hdz0 hdzNz
    · fsteps_straight
      exact hLoopExit 1#64 pr m3 (q_pow_ui_loop_cert_pack hwf3 hExtPL hExtL3 hExt23 rfl hConL
        hvPow hvSc hvD (hDZ0 hdz0) hRadIff hRzRoot (fperm% hmDZ))
    · fsteps_straight
      exact hGoRef m3 (q_pow_ui_ref_drop_vD hwf3 hExtL3 hExt12 hExt23 (fperm% hmDZ))
  rintro ⟨stL, hokL01, hwfL, hExtPL, hL1, hL0⟩; have hExt0L := PoolState.Extends.trans hExt0P hExtPL
  let SelP := PowUiSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr ufPtr zwPtr scPtr
    c0 u2 allocR allocX st ar Px zr scZ encX dPR dER dPX dEX dMp dRz dRad R
  fjoin_vars (inv := fun okSel mSel => SelP okSel mSel)
  · rintro ⟨stS, arS, dUfS, hokS01, hwfS, hExt0S, hwfArS, hExtArS, hcovS, hS1, hS0⟩
    refine wp_join0 (fun mOut => SPost okSel mOut)
      (fun _ mOut hOut => by fsteps_straight; exact hScrExit okSel mOut hOut) (fun _ hGoOut => ?_)
    fsteps_straight; fbranch hsNz hs0; rotate_left
    · fsteps_straight; rw [show okSel = 0#64 from hs0] at hGoOut
      exact hGoOut mSel (q_pow_ui_sel0_to_scr hwfS hExt0S hwfArS hExtArS hcovS (hS0 hs0))
    have hokS1 : okSel = 1#64 := hokS01.resolve_left hsNz
    obtain ⟨Uf', vPow, hUne, hUev, hCon, hUniq, hmS1⟩ := hS1 hokS1
    have hSlotE := q_pow_ui_sel_slot_prep hmS1; fsteps_straight; rw [h180]
    refine q_unary_acb_set_res hAcbSet hwfS (fperm% hSlotE) (fun mSet hmSet => ?_)
    fsteps_straight; rw [hokS1] at hGoOut
    exact hGoOut mSet (q_pow_ui_sel_set_to_scr hzwEq hscEq hu2V hwfS hExt0S
      hwfArS hExtArS hcovS hUne hUev hCon hUniq (fperm% hmSet))
  have hSelOut := hJ; fsteps_straight; fbranch hokLNz hokL0; rotate_left
  · have hmL0 := hL0 hokL0; have hC0 := q_pow_ui_tail_to_ctx (m := mL) (fperm% hmL0)
    fsteps_straight; rw [hokL0]
    exact hSelOut 0#64 mL (q_pow_ui_sel_fail_pack hzwEq hscEq hu2V hwfL hExt0L
      hwfAr4 hExt04 hcov4 (fperm% hC0))
  obtain ⟨vPow, vSc, hConPow, hMulBox, hConSc, hIsoRz, hmL1⟩ := hL1 (hokL01.resolve_left hokLNz)
  have hC1 := q_pow_ui_tail_to_ctx (m := mL) (fperm% hmL1)
  fjoin_vars (inv := fun okT mT => SelP okT mT)
  · exact fun h => by fsteps_straight; exact hSelOut okT mT h
  have hSelIn := hJ; fsteps_straight; rw [h280]
  refine q_select_sqfree_disj_step hSelSqf hwfL hwfAr4 hRzNe hRzRoot hConSc hIsoRz (fperm% hC1)
    (fun rcS st5 ar5 allocU5 dUf5 vSc' m5 _ hwf5 hExtL5 hwfAr5 hExt45 hCons45 =>
      ⟨fun h1S Uf hUfNe hUfRt hUfSub hm5 => ?_, fun h0S hm5 => ?_⟩)
  · subst h1S; dsimp only; fguard
    have hcov5 := q_arena_frame_conserve hwfAr hExt04 hExt45 hwfAr5 hCons45 hcov4
    have hExt05 := PoolState.Extends.trans hExt0L hExtL5
    have hM5 := q_pow_ui_mono_rest (m := m5) hExtL5 (fperm% hm5)
    fsep_apply [q_acbAt_to_slot_sep (p := zwPtr + 160#64)] at hM5
    fsteps_straight; rw [wp_load]; dsimp only [Arg.val]
    refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (fperm% hM5), ?_⟩; fsteps_straight
    refine q_poly_unscale_inplace_step hUnscale hwf5 hwfAr5 hscZNe
      (BigInt.Denotes.mono (PoolState.Extends.trans hExtPL hExtL5) hscZD) (fperm% hM5)
      (fun rcU st6 ar6 allocU6 dUf6 m6 _ hwf6 hExt56 hwfAr6 hExt56A hCons56 =>
        ⟨fun h1U Uf' hUf'Ne hUf'Iff hm6 => ?_, fun h0U hm6 => ?_⟩)
    · subst h1U; dsimp only; fguard; fsteps_straight
      have hcov6 := q_arena_frame_conserve hwfAr (ArenaState.Extends.trans hExt04 hExt45) hExt56A
        hwfAr6 hCons56 hcov5
      obtain ⟨hEv', hUniq'⟩ :=
        q_scaled_box_isolates_unscaled hscZNe hMulBox hIsoRz hUfRt hUfSub hUf'Iff
      exact hSelIn 1#64 m6 (q_pow_ui_sel_ok_pack hwf6 (PoolState.Extends.trans hExt05 hExt56)
        hExtL5 hExt56 hwfAr6 (ArenaState.Extends.trans (ArenaState.Extends.trans hExt04 hExt45)
        hExt56A) hcov6 (hUf'Ne hUfNe) hEv' hConPow hUniq' (fperm% hm6))
    · subst h0U; dsimp only; fguard; fsteps_straight
      exact hSelIn 0#64 m6 (q_pow_ui_sel_unsc0_pack hzwEq hscEq hu2V hwfAr hwf6 hExt05 hExt56
        hwfAr6 hExt04 hExt45 hExt56A hCons56 hcov5 (fperm% hm6))
  · subst h0S; dsimp only; fguard; fsteps_straight
    exact hSelIn 0#64 m5 (q_pow_ui_sel_sqf0_pack hzwEq hscEq hu2V hwfAr hwf5 hExt0L hExtL5
      hwfAr5 hExt04 hExt45 hCons45 hcov4 (fperm% hm5))

end

#assert_std3 qqbar_pow_ui_wp

end LeanQbe.T.Examples.Flint.Proofs
