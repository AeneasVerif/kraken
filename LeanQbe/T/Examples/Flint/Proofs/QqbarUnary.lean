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
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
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
# FrameCalc WP Proofs for FLINT `qqbar` Layer 5–6 Unary Ops (`51`–`54`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `51`–`54` of `Flint/Src/Qqbar.lean`:
* `qqbar_neg`, `qqbar_conj`, `qqbar_inv`, `qqbar_sqrt`.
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

/-! ## 0. Shared Unary Helpers (`51`–`54` + `QqbarPowRat` / `QqbarOps`) -/

theorem q_unary_alloc_zp_step {rs : List Ty} {Γ : Env}
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpec)
    {arenaPtr : BitVec 64} {capArg : Arg Val i64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwfAr : ar.Wf) (hcapLt : capArg.val.toNat < 2 ^ 60)
    (hm : (FlintArenaAt arenaPtr ar ⋆ R) m)
    (hK : ∀ (ret : BitVec 64) (ar1 : ArenaState) (d : BitVec 64 → Prop) (P : Mem 64 → Prop)
      (m1 : Mem 64), ar1.Wf → ar.Extends ar1 → ar.Conserves ar1 (fun _ => False) d →
      (ret ≠ 0#64 → ∃ ws : List (BitVec 64),
        ws.length = (if capArg.val.toNat = 0 then 1 else capArg.val.toNat) ∧
        P = WithDom (FmpzPolyBufAt ret 0 ws) d) →
      (∀ m', P m' → MemDom d m') →
      (FlintArenaAt arenaPtr ar1 ⋆ P ⋆ R) m1 → wp Γ Q X (k (ret, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_alloc_zp"
      (Arg.var arenaPtr, capArg, ()) k) m := by
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, R, hwfAr, hcapLt, hm, fun ret ar1 m1 hwf1 hExt1 hres => ?_⟩
  obtain ⟨d, P, hCons, hNz, hDom, hm1⟩ := q_allocZp_to_opt hres
  exact hK ret ar1 d P m1 hwf1 hExt1 hCons hNz hDom hm1

theorem q_fmpzPolyUnaryCapPre_mono {st st' : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {allocR allocX : Nat} {dPR dPX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hm : (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m) :
    (FmpzPolyUnaryCapPre st' resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m := by
  unfold FmpzPolyUnaryCapPre at hm ⊢
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    exact sep_mono (P' := WithDom (FmpzPolyAtCap st' resPtr Px allocR) dPR)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) hm
  · simp only [heq, ↓reduceIte] at hm ⊢
    have h' := sep_mono (P' := WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hm : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
    framecalc using h'

theorem q_unary_commit_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr resPtr xPtr srcPtr : BitVec 64}
    {scrCap allocR allocX : Nat} {st : PoolState} {ar arF : ArenaState}
    {Px Pr : FmpzPoly} {dPR dPX dSrc dFrame : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hwfSt : st.Wf) (hwfArF : arF.Wf) (hwfAr : ar.Wf)
    (hExtF : ar.clearRetired.Extends arF)
    (hcov : ∀ j, (dSrc j ∨ dFrame j ∨ arF.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arF scrPtr scrCap ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      WithDom (FmpzPolyAt st srcPtr Pr) dSrc ⋆ MemDom dFrame ⋆ MemDom ar.retired ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (arOut : ArenaState) (allocR' : Nat) (dPR' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → arOut.Wf → ar.Extends arOut → ar.Conserves arOut dPR dPR' →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st arOut scrPtr scrCap ⋆
         FmpzPolyUnaryCapPost st resPtr xPtr Px Pr allocR' allocX dPR' dPX ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
         FmpzPolyUnaryCapFail st resPtr xPtr Px allocR allocX dPR dPX ⋆
         MemDom ar.retired ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_commit"
      (Arg.var ctxPtr, Arg.var resPtr, Arg.var srcPtr,
       Arg.var (BitVec.ofNat 64 ar.top), ()) k) m := by
  have hslot := q_fmpzPolyUnaryCapPre_to_slot (by framecalc using hm :
    (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    have h1 := hwfAr.1; have h2 := hwfAr.2.1; have h3 := hwfAr.2.2.2.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htopLe : (BitVec.ofNat 64 ar.top).toNat ≤ arF.top := by rw [htopNat]; exact hExtF.2.2.1
  have htopAl : (BitVec.ofNat 64 ar.top).toNat % 8 = 0 := by rw [htopNat]; exact hwfAr.2.2.1
  have hbufEq : arF.bufPtr = ar.bufPtr := hExtF.1
  have hcapEq : arF.cap = ar.cap := hExtF.2.1
  have harSavedEq : ArenaState.mk arF.bufPtr (BitVec.ofNat 64 ar.top).toNat arF.cap
      (fun _ => False) = ar.clearRetired := by
    simp only [ArenaState.clearRetired, hbufEq, hcapEq, htopNat]
  refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, arF, Pr, allocR, dPR, dFrame,
    FmpzPolyUnaryCapRest st resPtr xPtr Px allocX dPX ⋆ MemDom ar.retired ⋆ R,
    hwfSt, hwfArF, htopLe, htopAl,
    Or.inl ⟨dSrc, fun j => by rw [hbufEq, htopNat]; exact hcov j, by framecalc using hslot⟩,
    fun rc ar1 alloc1 dPR1 m1 h01 hwf1 hExt1 hCons1 _ =>
      ⟨fun h1 hm1 => ?_, fun h0 hEq1 hEqD hm1 => ?_⟩⟩
  · subst h1; rw [harSavedEq] at hExt1 hCons1
    obtain ⟨arOut, hwfO, hExtO, hConsO, hmO⟩ := q_qqbarCtxPtrs_reattach_retired hwf1 hExt1 hCons1
      (by framecalc using hm1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
          MemDom ar.retired ⋆ _) m1)
    exact (hK 1#64 arOut alloc1 dPR1 m1 h01).1 rfl hwfO hExtO hConsO
      (by unfold FmpzPolyUnaryCapPost; framecalc using hmO)
  · subst h0; rw [harSavedEq] at hEq1 hm1
    exact (hK 0#64 ar.clearRetired allocR dPR m1 h01).2 rfl
      (by unfold FmpzPolyUnaryCapFail; framecalc using hm1)

/-! ## 51 & 52. `qqbar_neg_wp` & `qqbar_conj_wp` -/

private theorem q_unary_poly_set_fail
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64}
    {c0 alloc1 allocX : Nat} {st : PoolState} {ar1 : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {encX : AcbVal} {dPR1 dER dPX dEX dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w : CComplex, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdX : resPtr ≠ xPtr → ∀ k, dX k ↔ dPX k ∨ dEX k)
    (hm1 : (FlintArenaAt arenaPtr ar1 ⋆
      FmpzPolyUnaryCapFail st resPtr xPtr Px alloc1 allocX dPR1 dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆ region s0 c0 ⋆ R) m1) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 s0 c0 ⋆
      QqbarUnaryDomFail st resPtr xPtr Px zx (fun k => dPR1 k ∨ dER k) dX ⋆ R) m1 := by
  have hctx1 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hm1 :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m1)
  have hE := q_unary_acb_to_slot (by framecalc using hctx1 :
    ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) m1)
  have hF := q_qqbarUnaryDom_pack_fail (m := m1) (allocR := alloc1) (allocX := allocX)
    (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) hPxNe hPxEv hConX hUniqX hdX
    (by framecalc using hE)
  framecalc using hF

private def ExactAcbUnarySpec (fV : AcbVal → AcbVal) : Spec [i64, i64, i64] [i64] :=
  fun (pPtr, rPtr, zPtr, ()) m Q _ =>
    (∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (BiPool.At pPtr st ⋆ AcbSlot rPtr ⋆ AcbAt st zPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → vres = fV vz →
          (BiPool.At pPtr st' ⋆ AcbAt st' rPtr vres ⋆ AcbAt st' zPtr vz ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At pPtr st' ⋆ AcbSlot rPtr ⋆ AcbAt st' zPtr vz ⋆ R) m' → Q (0#64, ()) m')) ∨
    (∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
      rPtr = zPtr ∧ st.Wf ∧ (BiPool.At pPtr st ⋆ AcbAt st rPtr vz ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vres : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → vres = fV vz →
          (BiPool.At pPtr st' ⋆ AcbAt st' rPtr vres ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (BiPool.At pPtr st' ⋆ AcbSlot rPtr ⋆ R) m' → Q (0#64, ()) m'))

private theorem q_unary_exact_acb_finish {Γ : Env} {sym : Sym} {fZ : CComplex → CComplex}
    {fV : AcbVal → AcbVal}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64}
    {c0 alloc1 allocX : Nat} {st stL : PoolState} {ar ar1 : ArenaState} {Px Pr : FmpzPoly}
    {zx : CComplex} {encX : AcbVal} {dRes dPR1 dER dPX dEX dX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [i64]} {X : XPost}
    (hCall : Γ.Has sym (ExactAcbUnarySpec fV))
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hwfL : stL.Wf) (hExtL : st.Extends stL) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.Extends ar1)
    (hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k))
    (hPrNe : Pr ≠ []) (hPrEv : evalZPolyC Pr (fZ zx) = (0, 0))
    (hConR : (fV encX).contains (fZ zx))
    (hUniqR : ∀ w : CComplex, (fV encX).contains w → evalZPolyC Pr w = (0, 0) → w = fZ zx)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w : CComplex, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdX : resPtr ≠ xPtr → ∀ k, dX k ↔ dPX k ∨ dEX k)
    (hmL : (WithDom (FmpzPolyAtCap stL resPtr Pr alloc1) dPR1 ⋆
      FmpzPolyUnaryCapRest stL resPtr xPtr Px allocX dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr stL ⋆
      FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ R) mL)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr' : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr xPtr Px Pr' zx (fZ zx) dRes' dX ⋆ R) m' →
            Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) sym
      (Arg.var poolPtr, Arg.var (resPtr + 24#64), Arg.var (xPtr + 24#64), ())
      fun p => Expr.ret (Arg.var p.fst, ())) mL := by
  by_cases heq : resPtr = xPtr
  · subst heq; unfold FmpzPolyUnaryCapRest at hmL; simp only [↓reduceIte] at hmL
    obtain ⟨hdER, hflat⟩ := q_withDom_acbAt_dom
      (by framecalc using hmL : (WithDom (AcbAt stL (resPtr + 24#64) encX) dER ⋆ _) mL)
    refine wp_call_spec hCall ?_; dsimp only [vals, Arg.val]
    refine Or.inr ⟨stL, encX, _, rfl, hwfL, by framecalc using hflat,
      fun rc st2 vres m2 _ hwf2 hExtL2 => ⟨fun h1 hvEq hm2 => ?_, fun h0 hm2 => ?_⟩⟩
    · subst h1; subst hvEq
      have hPr2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 resPtr Pr alloc1) dPR1)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtL2 h)
        (by framecalc using hm2 : (WithDom (FmpzPolyAtCap stL resPtr Pr alloc1) dPR1 ⋆ _) m2)
      have hE2 := q_acbAt_to_withDom hdER (by framecalc using hPr2 :
        (AcbAt st2 (resPtr + 24#64) (fV encX) ⋆ _) m2)
      have hctx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hE2 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
         FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m2)
      have hPost := q_qqbarUnaryDom_pack_post (m := m2) (allocR := alloc1) (allocX := allocX)
        (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) (dX := dX)
        hPrNe hPrEv hConR hUniqR hPxNe hPxEv hConX hUniqX hdX
        (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest; simp only [↓reduceIte]
            framecalc using hctx2)
      exact (hQ 1#64 st2 ar1 (fun k => dPR1 k ∨ dER k) m2 (Or.inr rfl) hwf2
        (PoolState.Extends.trans hExtL hExtL2) hwfAr1 hExtAr1 hCons1).1 rfl Pr
        (by framecalc using hPost)
    · subst h0
      have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc1)
        (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
        (by framecalc using hm2 : (WithDom (FmpzPolyAtCap stL resPtr Pr alloc1) dPR1 ⋆ _) m2)
      have hE2 := q_acbSlot_to_withDom hdER (by framecalc using hPslot :
        (AcbSlot (resPtr + 24#64) ⋆ _) m2)
      have hctx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hE2 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
         FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m2)
      have hFail := q_qqbarUnaryDom_pack_fail (st := st2) (m := m2) (allocR := alloc1)
        (allocX := allocX) (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) (dX := dX)
        hPxNe hPxEv hConX hUniqX hdX
        (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest; simp only [↓reduceIte]
            framecalc using hctx2)
      exact (hQ 0#64 st2 ar1 (fun k => dPR1 k ∨ dER k) m2 (Or.inl rfl) hwf2
        (PoolState.Extends.trans hExtL hExtL2) hwfAr1 hExtAr1 hCons1).2 rfl
        (by framecalc using hFail)
  · simp only [heq, ↓reduceIte] at hmL
    obtain ⟨hdER, hflat1⟩ := q_withDom_acbSlot_dom
      (by framecalc using hmL : (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) mL)
    obtain ⟨hdEX, hflat2⟩ := q_withDom_acbAt_dom
      (by framecalc using hflat1 : (WithDom (AcbAt stL (xPtr + 24#64) encX) dEX ⋆ _) mL)
    refine wp_call_spec hCall ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨stL, encX, _, hwfL, by framecalc using hflat2,
      fun rc st2 vres m2 _ hwf2 hExtL2 => ⟨fun h1 hvEq hm2 => ?_, fun h0 hm2 => ?_⟩⟩
    · subst h1; subst hvEq
      have hPr2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 resPtr Pr alloc1) dPR1)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtL2 h)
        (by framecalc using hm2 : (WithDom (FmpzPolyAtCap stL resPtr Pr alloc1) dPR1 ⋆ _) m2)
      have hRest2 := sep_mono (P' := FmpzPolyUnaryCapRest st2 resPtr xPtr Px allocX dPX)
        (fun _ h => FmpzPolyUnaryCapRest.monoQ hExtL2 h)
        (by framecalc using hPr2 : (FmpzPolyUnaryCapRest stL resPtr xPtr Px allocX dPX ⋆ _) m2)
      have hER2 := q_acbAt_to_withDom hdER (by framecalc using hRest2 :
        (AcbAt st2 (resPtr + 24#64) (fV encX) ⋆ _) m2)
      have hEX2 := q_acbAt_to_withDom hdEX (by framecalc using hER2 :
        (AcbAt st2 (xPtr + 24#64) encX ⋆ _) m2)
      have hctx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hEX2 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
         FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m2)
      have hPost := q_qqbarUnaryDom_pack_post (m := m2) (allocR := alloc1) (allocX := allocX)
        (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) (dX := dX)
        hPrNe hPrEv hConR hUniqR hPxNe hPxEv hConX hUniqX hdX
        (by unfold FmpzPolyUnaryCapPost; simp only [heq, ↓reduceIte]; framecalc using hctx2)
      exact (hQ 1#64 st2 ar1 (fun k => dPR1 k ∨ dER k) m2 (Or.inr rfl) hwf2
        (PoolState.Extends.trans hExtL hExtL2) hwfAr1 hExtAr1 hCons1).1 rfl Pr
        (by framecalc using hPost)
    · subst h0
      have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc1)
        (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
        (by framecalc using hm2 : (WithDom (FmpzPolyAtCap stL resPtr Pr alloc1) dPR1 ⋆ _) m2)
      have hRest2 := sep_mono (P' := FmpzPolyUnaryCapRest st2 resPtr xPtr Px allocX dPX)
        (fun _ h => FmpzPolyUnaryCapRest.monoQ hExtL2 h)
        (by framecalc using hPslot : (FmpzPolyUnaryCapRest stL resPtr xPtr Px allocX dPX ⋆ _) m2)
      have hER2 := q_acbSlot_to_withDom hdER (by framecalc using hRest2 :
        (AcbSlot (resPtr + 24#64) ⋆ _) m2)
      have hEX2 := q_acbAt_to_withDom hdEX (by framecalc using hER2 :
        (AcbAt st2 (xPtr + 24#64) encX ⋆ _) m2)
      have hctx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hEX2 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
         FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m2)
      have hFail := q_qqbarUnaryDom_pack_fail (st := st2) (m := m2) (allocR := alloc1)
        (allocX := allocX) (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) (dX := dX)
        hPxNe hPxEv hConX hUniqX hdX
        (by unfold FmpzPolyUnaryCapFail; simp only [heq, ↓reduceIte]; framecalc using hctx2)
      exact (hQ 0#64 st2 ar1 (fun k => dPR1 k ∨ dER k) m2 (Or.inl rfl) hwf2
        (PoolState.Extends.trans hExtL hExtL2) hwfAr1 hExtAr1 hCons1).2 rfl
        (by framecalc using hFail)

theorem qqbar_neg_wp (Γ : Env)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegFullSpec) :
    ∀ xs m Q X, qqbarNegFullSpec xs m Q X → Func.wp Γ qqbar_neg.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, R,
     hwfSt, hwfAr, _, hm, hQ⟩
  dsimp only [Func.wp, qqbar_neg, qqbar_neg_body]
  obtain ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hPxNe, hPxEv, hConX, hUniqX, hdRes, hdX,
    hmSp⟩ := q_qqbarUnaryDom_split
    (by framecalc using hm : (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  obtain ⟨_, _, _, hPxNorm, _, hlePx, hltPx, _, _, hldLenX, _, _⟩ :=
    q_fmpzPolyUnaryCapPre_x_reads (m := m) (by framecalc using hmSp)
  have hPxGe2 : 2 ≤ Px.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPxLenNat : (BitVec.ofNat 64 Px.length).toNat = Px.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLenX, ?_⟩
  fbranch hle1 hgt1
  · exfalso; rw [hPxLenNat] at hle1; change Px.length ≤ 1 at hle1; omega
  refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hmSp),
    arenaPtr, q_qqbarCtxPtrs_load_arena (by framecalc using hmSp), ?_⟩
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (by framecalc using hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hPolySet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, Px, allocR, allocX, dPR, dPX, _, hwfSt, hwfAr, by framecalc using hctxU,
    fun rcS ar1 alloc1 dPR1 m1 _ hwfAr1 hExtAr1 hConsP1 _ =>
      ⟨fun h1S hm1 => ?_, fun h0S hm1 => ?_⟩⟩
  rotate_left
  · subst h0S; dsimp only; fbranch hs0' hsNz'
    · wp_unfold
      have hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k) :=
        ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
          (q_conserves_or_right hConsP1)
      exact (hQ 0#64 st ar1 (fun k => dPR1 k ∨ dER k) m1 (Or.inl rfl) hwfSt
        (PoolState.Extends.refl st) hwfAr1 hExtAr1 hCons1).2 rfl
        (q_unary_poly_set_fail hc0 hs0 hfit hPxNe hPxEv hConX hUniqX hdX (by framecalc using hm1))
    · exact absurd rfl hsNz'
  subst h1S; dsimp only; fbranch hs0' hsNz'
  · exact absurd hs0' (by decide)
  have hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k) :=
    ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsP1)
  unfold FmpzPolyUnaryCapPost at hm1
  obtain ⟨cRes, hsR, tailR, _, hhsRLen, hleR, hltR, hdenR, hdPR1Eq, hflatR⟩ :=
    q_fmpzPolyAtCap_withDom_unpack (by framecalc using hm1 :
      (WithDom (FmpzPolyAtCap st resPtr Px alloc1) dPR1 ⋆ _) m1)
  let degNat := Px.length - 1
  have hdegBv : (BitVec.ofNat 64 Px.length - 1#64).toNat = degNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPxLenNat]; change 1 ≤ Px.length; omega),
      hPxLenNat]; rfl
  let prCoeff (j : Nat) : Int := if (degNat - j) % 2 = 1 then -Px.getD j 0 else Px.getD j 0
  let Pr : FmpzPoly := List.ofFn (fun j : Fin Px.length => prCoeff j.val)
  have hPrLen : Pr.length = Px.length := by simp [Pr]
  have hPrGet : ∀ (j : Nat) (hj : j < Px.length),
      Pr[j]'(by rw [hPrLen]; exact hj) = prCoeff j := fun j hj => by simp [Pr]
  have hPrNe : Pr ≠ [] := fun h0 => by
    have := congrArg List.length h0; rw [hPrLen, List.length_nil] at this; omega
  have hPrNorm : zPolyIsNormal Pr := by
    apply zPolyIsNormal_of_last_ne_zero (Or.inr ?_)
    rw [hPrLen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hPrLen]; omega),
      hPrGet degNat (by omega)]
    dsimp only [Option.getD, prCoeff]; rw [Nat.sub_self]
    simp only [Nat.zero_mod, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    exact zPolyIsNormal_last_ne_zero hPxNorm hPxNe
  have hPrRootIff : ∀ w : CComplex, evalZPolyC Pr w = (0, 0) ↔ evalZPolyC Px (-w) = (0, 0) :=
    q_neg_poly_root_iff hPrLen fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hPrLen]; exact hi)]
      exact hPrGet i hi
  wp_unfold
  fwhile_vars (μ := fun i => Px.length - i.toNat)
    (inv := fun iL mL =>
      ∃ (stL : PoolState) (wsL : List (BitVec 64)) (hwsLLen : wsL.length = Px.length),
        stL.Wf ∧ st.Extends stL ∧ iL.toNat ≤ Px.length ∧
        (∀ j : Nat, j < iL.toNat → ∀ hj : j < Px.length,
          BigInt.Denotes stL (wsL[j]'(by omega)) (prCoeff j)) ∧
        (∀ j : Nat, iL.toNat ≤ j → ∀ hj : j < Px.length,
          BigInt.Denotes stL (wsL[j]'(by omega)) (Px.getD j 0)) ∧
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 Px.length) ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 alloc1) ⋆ array64 cRes (wsL ++ tailR) ⋆
         FmpzPolyUnaryCapRest stL resPtr xPtr Px allocX dPX ⋆
         (if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆
         cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr stL ⋆
         FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ R) mL)
  rotate_left
  · exact hJ 0#64 m1 ⟨st, hsR, hhsRLen, hwfSt, PoolState.Extends.refl st, Nat.zero_le _,
      fun _ hj _ => by change _ < 0 at hj; omega,
      fun j _ hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        exact BigIntListDenotes.getElem hdenR j (by omega) hj,
      by framecalc using hflatR⟩
  rintro ⟨stL, wsL, hwsLLen, hwfL, hExtL, hiLe, hPref, hSuf, hmL⟩
  fbranch hiLt hiGe; rotate_left
  · have hiEq : iL.toNat = Px.length := by rw [hPxLenNat] at hiGe; omega
    have hdenPr : BigIntListDenotes stL wsL Pr :=
      BigIntListDenotes.of_getElem (by omega) fun j _ _ => by
        rw [hPrGet j (by omega)]; exact hPref j (by omega) (by omega)
    have hpackPr := q_fmpzPolyAtCap_withDom_pack (P := Pr) (hs := wsL) (tail := tailR)
      (alloc := alloc1) hPrNorm (by omega) (by omega) hltR hdenPr hdPR1Eq
      (by rw [hPrLen]; framecalc using hmL :
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 Pr.length) ⋆
          cell64 (resPtr + 16#64) (BitVec.ofNat 64 alloc1) ⋆ array64 cRes (wsL ++ tailR) ⋆ _) mL)
    wp_unfold
    refine ⟨arbPtr, loadVal_cell64 (by framecalc using hpackPr),
      poolPtr, loadVal_cell64 (by framecalc using hpackPr), ?_⟩
    have hCallNeg : Γ.Has "acb_neg"
        (ExactAcbUnarySpec fun v => (Spec.ArbVal.neg v.1, Spec.ArbVal.neg v.2)) :=
      hAcbNeg.of_le fun xs m Q X h => by
        rcases h with ⟨st, vz, R, hwf, hm, hK⟩ | ⟨st, vz, R, heq, hwf, hm, hK⟩
        · exact Or.inl ⟨st, vz, R, hwf, hm, fun rc st' vres m' h01 hwf' hExt =>
            ⟨fun h1 hv _ => (hK rc st' vres m' h01 hwf' hExt).1 h1 hv,
             (hK rc st' vres m' h01 hwf' hExt).2⟩⟩
        · exact Or.inr ⟨st, vz, R, heq, hwf, hm, fun rc st' vres m' h01 hwf' hExt =>
            ⟨fun h1 hv _ => (hK rc st' vres m' h01 hwf' hExt).1 h1 hv,
             (hK rc st' vres m' h01 hwf' hExt).2⟩⟩
    have hnnZx : (-(-zx.1, -zx.2) : CComplex) = zx :=
      Prod.ext (by change -(-zx.1) = zx.1; grind) (by change -(-zx.2) = zx.2; grind)
    exact q_unary_exact_acb_finish (fZ := fun z => (-z.1, -z.2))
      (fV := fun v => (Spec.ArbVal.neg v.1, Spec.ArbVal.neg v.2))
      hCallNeg hc0 hs0 hfit hwfL hExtL hwfAr1 hExtAr1 hCons1
      hPrNe ((hPrRootIff (-zx.1, -zx.2)).mpr (by rw [hnnZx]; exact hPxEv))
      (q_acbVal_neg_contains_iff.mpr
        (by have h1 : (- -zx.1, - -zx.2) = zx := hnnZx; rw [h1]; exact hConX))
      (fun w hw hwr => by
        have hnw := hUniqX (-w.1, -w.2) (q_acbVal_neg_contains_iff.mp hw) ((hPrRootIff w).mp hwr)
        have h1 := congrArg Prod.fst hnw; have h2 := congrArg Prod.snd hnw
        exact Prod.ext (by grind) (by grind))
      hPxNe hPxEv hConX hUniqX hdX (by framecalc using hpackPr) hQ
  have hiLtN : iL.toNat < Px.length := by rw [hPxLenNat] at hiLt; exact hiLt
  have hparBv : ((BitVec.ofNat 64 Px.length - 1#64 - iL) &&& 1#64).toNat =
      (degNat - iL.toNat) % 2 := by
    have hsub : (BitVec.ofNat 64 Px.length - 1#64 - iL).toNat = degNat - iL.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdegBv]; omega), hdegBv]
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, hsub, Nat.and_one_is_mod]
  refine wp_join0 (fun mStep =>
    ∃ (stS : PoolState) (wNew : BitVec 64),
      stS.Wf ∧ stL.Extends stS ∧ BigInt.Denotes stS wNew (prCoeff iL.toNat) ∧
      (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 Px.length) ⋆
       cell64 (resPtr + 16#64) (BitVec.ofNat 64 alloc1) ⋆
       array64 cRes ((wsL.set iL.toNat wNew) ++ tailR) ⋆
       FmpzPolyUnaryCapRest stS resPtr xPtr Px allocX dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stS (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stS (xPtr + 24#64) encX) dEX) ⋆
       cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr stS ⋆
       FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ R) mStep)
    (fun _ mStep ⟨stS, wNew, hwfS, hExtLS, hwNewD, hmStep⟩ => by
      have hi1Nat := q_bv64_add1_toNat (a := iL) (by omega)
      wp_unfold
      refine hBack (iL + 1#64) mStep (by omega) ⟨stS, wsL.set iL.toNat wNew, by simp [hwsLLen],
        hwfS, PoolState.Extends.trans hExtL hExtLS, by omega,
        fun j hj hjP => ?_, fun j hjLo hjHi => ?_, hmStep⟩
      · rw [hi1Nat] at hj
        by_cases hji : j = iL.toNat
        · subst hji; simp only [List.getElem_set_self]; exact hwNewD
        · rw [List.getElem_set_ne (Ne.symm hji)]
          exact BigInt.Denotes.mono hExtLS (hPref j (by omega) hjP)
      · rw [hi1Nat] at hjLo; rw [List.getElem_set_ne (by omega)]
        exact BigInt.Denotes.mono hExtLS (hSuf j (by omega) hjHi))
    (fun _ hStep => ?_)
  fbranch hodd heven; rotate_left
  · have hevN : (degNat - iL.toNat) % 2 ≠ 1 := by
      have hz : ((BitVec.ofNat 64 Px.length - 1#64 - iL) &&& 1#64).toNat = 0 := by
        simpa using congrArg BitVec.toNat heven
      omega
    have hprEq : prCoeff iL.toNat = Px.getD iL.toNat 0 := by
      dsimp only [prCoeff]; simp only [hevN, ↓reduceIte]
    wp_unfold; exact hStep mL ⟨stL, wsL[iL.toNat]'(by omega), hwfL,
      PoolState.Extends.refl stL, by rw [hprEq]; exact hSuf iL.toNat (Nat.le_refl _) hiLtN,
      by rw [List.set_getElem_self (by omega)]; exact hmL⟩
  have hoddN : (degNat - iL.toNat) % 2 = 1 := by
    have hnz : ((BitVec.ofNat 64 Px.length - 1#64 - iL) &&& 1#64).toNat ≠ 0 :=
      fun h0 => hodd (BitVec.eq_of_toNat_eq h0)
    omega
  have hldC : loadVal mL i64 resPtr = some cRes := loadVal_cell64 (by framecalc using hmL)
  have hmul8 : iL * (8 : BitVec 64) = BitVec.ofNat 64 (8 * iL.toNat) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm])
  have hldW : loadVal mL i64 (cRes + iL * 8#64) = some (wsL[iL.toNat]'(by omega)) := by
    have h0 := loadVal_array64 (i := iL.toNat) (by simp; omega)
      (by framecalc using hmL : (array64 cRes (wsL ++ tailR) ⋆ _) mL)
    rw [List.getElem_append_left (by omega)] at h0
    rw [show (8#64 : BitVec 64) = (8 : BitVec 64) from rfl, hmul8]; exact h0
  wp_unfold; refine ⟨cRes, hldC, wsL[iL.toNat]'(by omega), hldW, ?_⟩
  fbranch hwNz hw0; rotate_left
  · have hwZ : Px.getD iL.toNat 0 = 0 :=
      (BigInt.Denotes.eq_one_iff (hSuf iL.toNat (Nat.le_refl _) hiLtN)).mp hw0
    have hpr0 : prCoeff iL.toNat = 0 := by dsimp only [prCoeff]; rw [hwZ]; split <;> simp
    exact hStep mL ⟨stL, wsL[iL.toNat]'(by omega), hwfL, PoolState.Extends.refl stL,
      by rw [hpr0, ← hwZ]; exact hSuf iL.toNat (Nat.le_refl _) hiLtN,
      by rw [List.set_getElem_self (by omega)]; exact hmL⟩
  refine ⟨polyPtr, loadVal_cell64 (by framecalc using hmL),
    poolPtr, loadVal_cell64 (by framecalc using hmL), cRes, hldC,
    wsL[iL.toNat]'(by omega), hldW, ?_⟩
  refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, Px.getD iL.toNat 0, _, hwfL, hSuf iL.toNat (Nat.le_refl _) hiLtN,
    by framecalc using hmL, fun nc st1 mN hwf1 hExtL1 hncRes hmN => ?_⟩
  dsimp only
  have hRest1 := sep_mono (P' := FmpzPolyUnaryCapRest st1 resPtr xPtr Px allocX dPX)
    (fun _ h => FmpzPolyUnaryCapRest.monoQ hExtL1 h)
    (by framecalc using hmN : (FmpzPolyUnaryCapRest stL resPtr xPtr Px allocX dPX ⋆ _) mN)
  have hAcb1 := q_unary_acb_ite_mono hExtL1 (by framecalc using hRest1 :
    ((if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ _) mN)
  fbranch hnc0 hncNz
  · wp_unfold
    have hPslot := q_fmpzPoly_raw_to_slotCap (m := mN) (ws := wsL ++ tailR)
      (len := Px.length) (alloc := alloc1) (by simp [hwsLLen]; omega) (by omega) hltR
      hdPR1Eq (by framecalc using hAcb1)
    have hFail := q_unary_poly_set_fail (m1 := mN) hc0 hs0 hfit hPxNe hPxEv hConX hUniqX hdX
      (by unfold FmpzPolyUnaryCapFail; framecalc using hPslot)
    exact (hQ 0#64 st1 ar1 (fun j => dPR1 j ∨ dER j) mN (Or.inl rfl) hwf1
      (PoolState.Extends.trans hExtL hExtL1) hwfAr1 hExtAr1 hCons1).2 rfl hFail
  have hncD : BigInt.Denotes st1 nc (prCoeff iL.toNat) := by
    dsimp only [prCoeff]; simp only [hoddN, ↓reduceIte]; exact hncRes.resolve_left hncNz
  obtain ⟨hokS, msN⟩ := store_array64 (i := iL.toNat) nc (by simp; omega)
    (by framecalc using hAcb1 : (array64 cRes (wsL ++ tailR) ⋆ _) mN)
  wp_unfold; refine ⟨cRes, loadVal_cell64 (by framecalc using hAcb1), by rw [hmul8]; exact hokS, ?_⟩
  rw [List.set_append_left (h := by omega)] at msN
  exact hStep _ ⟨st1, nc, hwf1, hExtL1, hncD, by rw [hmul8]; framecalc using msN⟩

theorem qqbar_conj_wp (Γ : Env)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hAcbConj : Γ.Has "acb_conj" acbConjFullSpec) :
    ∀ xs m Q X, qqbarConjFullSpec xs m Q X → Func.wp Γ qqbar_conj.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, R,
     hwfSt, hwfAr, _, hm, hQ⟩
  dsimp only [Func.wp, qqbar_conj, qqbar_conj_body]
  obtain ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hPxNe, hPxEv, hConX, hUniqX, hdRes, hdX,
    hmSp⟩ := q_qqbarUnaryDom_split
    (by framecalc using hm : (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hmSp),
    arenaPtr, q_qqbarCtxPtrs_load_arena (by framecalc using hmSp), ?_⟩
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (by framecalc using hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hPolySet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, Px, allocR, allocX, dPR, dPX, _, hwfSt, hwfAr, by framecalc using hctxU,
    fun rcS ar1 alloc1 dPR1 m1 _ hwfAr1 hExtAr1 hConsP1 _ =>
      ⟨fun h1S hm1 => ?_, fun h0S hm1 => ?_⟩⟩
  rotate_left
  · subst h0S; dsimp only; fbranch hs0' hsNz'
    · wp_unfold
      have hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k) :=
        ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
          (q_conserves_or_right hConsP1)
      exact (hQ 0#64 st ar1 (fun k => dPR1 k ∨ dER k) m1 (Or.inl rfl) hwfSt
        (PoolState.Extends.refl st) hwfAr1 hExtAr1 hCons1).2 rfl
        (q_unary_poly_set_fail hc0 hs0 hfit hPxNe hPxEv hConX hUniqX hdX (by framecalc using hm1))
    · exact absurd rfl hsNz'
  subst h1S; dsimp only; fbranch hs0' hsNz'
  · exact absurd hs0' (by decide)
  have hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k) :=
    ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsP1)
  wp_unfold; refine ⟨arbPtr, loadVal_cell64 (by framecalc using hm1),
    poolPtr, loadVal_cell64 (by framecalc using hm1), ?_⟩
  have hConjRoot : ∀ w : CComplex, evalZPolyC Px w = (0, 0) ↔ evalZPolyC Px (w.1, -w.2) = (0, 0) :=
    fun w => by
      rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex]
      refine ⟨fun h => qqbar_conj_poly h, fun h => ?_⟩
      have h2 := qqbar_conj_poly h
      rwa [show CComplex.cConj (w.1, -w.2) = w from
        Prod.ext rfl (by change -(-w.2) = w.2; grind)] at h2
  have hCallConj : Γ.Has "acb_conj" (ExactAcbUnarySpec fun v => (v.1, Spec.ArbVal.neg v.2)) :=
    hAcbConj.of_le fun xs m Q X h => by
      rcases h with ⟨st, vz, R, hwf, hm, hK⟩ | ⟨st, vz, R, heq, hwf, hm, hK⟩
      · exact Or.inl ⟨st, vz, R, hwf, hm, fun rc st' vres m' h01 hwf' hExt =>
          ⟨fun h1 hv _ => (hK rc st' vres m' h01 hwf' hExt).1 h1 hv,
           (hK rc st' vres m' h01 hwf' hExt).2⟩⟩
      · exact Or.inr ⟨st, vz, R, heq, hwf, hm, fun rc st' vres m' h01 hwf' hExt =>
          ⟨fun h1 hv _ => (hK rc st' vres m' h01 hwf' hExt).1 h1 hv,
           (hK rc st' vres m' h01 hwf' hExt).2⟩⟩
  unfold FmpzPolyUnaryCapPost at hm1
  exact q_unary_exact_acb_finish (fZ := fun z => (z.1, -z.2))
    (fV := fun v => (v.1, Spec.ArbVal.neg v.2))
    hCallConj hc0 hs0 hfit hwfSt (PoolState.Extends.refl st) hwfAr1 hExtAr1 hCons1
    hPxNe ((hConjRoot zx).mp hPxEv)
    (q_acbVal_conj_contains_iff.mpr (by simpa [show -(-zx.2) = zx.2 by grind] using hConX))
    (fun w hw hwr => by
      have hcw := hUniqX (w.1, -w.2) (q_acbVal_conj_contains_iff.mp hw) ((hConjRoot w).mp hwr)
      have h1 := congrArg Prod.fst hcw; have h2 := congrArg Prod.snd hcw
      exact Prod.ext h1 (by grind))
    hPxNe hPxEv hConX hUniqX hdX (by framecalc using hm1) hQ

/-! ## 53. `qqbar_inv_wp` -/

private theorem q_inv_poly_root {Px : FmpzPoly} {zx : CComplex} {shift : Nat}
    (hPxEv : evalZPolyC Px zx = (0, 0)) (hzxNe0 : zx ≠ (0, 0))
    (hshiftLt : shift < Px.length) (hzeroPref : ∀ j, j < shift → Px.getD j 0 = 0)
    (hshiftNz : Px.getD shift 0 ≠ 0) :
    let R0 : FmpzPoly := List.ofFn fun i : Fin (Px.length - shift) =>
      Px.getD (Px.length - 1 - i.val) 0
    let Rev : FmpzPoly := zPolyPrimitivePart (zPolyNormalise R0)
    Rev ≠ [] ∧ evalZPolyC Rev (caComplexInv zx) = (0, 0) := by
  dsimp only
  let R0 : FmpzPoly := List.ofFn fun i : Fin (Px.length - shift) =>
    Px.getD (Px.length - 1 - i.val) 0
  have hR0Eq : R0 = zPolyRecip (Px.drop shift) := by
    unfold zPolyRecip
    apply List.ext_getElem (by simp [R0])
    intro i hi1 hi2
    have hi : i < Px.length - shift := by simp [R0] at hi1; exact hi1
    simp only [R0, List.getElem_ofFn, List.getElem_reverse, List.length_drop, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    dsimp only [Option.getD]; congr 1; omega
  have hDropNe : Px.drop shift ≠ [] := fun h0 => by
    have := congrArg List.length h0; simp at this; omega
  have hPxDecomp : Px = List.replicate shift 0 ++ Px.drop shift := by
    apply List.ext_getElem (by simp; omega)
    intro j hj1 _
    by_cases hjs : j < shift
    · rw [List.getElem_append_left (by simp; exact hjs), List.getElem_replicate]
      have h0 := hzeroPref j hjs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1] at h0; exact h0
    · have hge : (List.replicate shift (0 : Int)).length ≤ j := by simp; omega
      rw [List.getElem_append_right hge, List.getElem_drop]
      congr 1; simp; omega
  have hEvalRep : ∀ (n : Nat) (Q : FmpzPoly),
      evalZPolyComplex (List.replicate n 0 ++ Q) zx = zx ^ n * evalZPolyComplex Q zx := by
    intro n Q; induction n with
    | zero => change evalZPolyComplex Q zx = 1 * evalZPolyComplex Q zx; grind
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      change (0 : CComplex) + zx * evalZPolyComplex (List.replicate k 0 ++ Q) zx =
        (zx * zx ^ k) * evalZPolyComplex Q zx
      rw [ih]; grind
  have hPowNe : zx ^ shift ≠ (0, 0) := by
    clear hshiftLt hzeroPref hshiftNz hR0Eq hDropNe hPxDecomp hPxEv hEvalRep
    induction shift with
    | zero => exact CComplex.zero_ne_one.symm
    | succ k ih =>
      intro h0; change zx * zx ^ k = 0 at h0
      rcases CComplex.cMul_eq_zero_iff.mp h0 with h1 | h2
      · exact hzxNe0 h1
      · exact ih h2
  have hDropRoot : evalZPolyComplex (Px.drop shift) zx = (0, 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex, hPxDecomp, hEvalRep] at hPxEv
    rcases CComplex.cMul_eq_zero_iff.mp hPxEv with h1 | h2
    · exact absurd h1 hPowNe
    · exact h2
  have hR0Norm : zPolyIsNormal R0 := by
    apply zPolyIsNormal_of_last_ne_zero (Or.inr ?_)
    have hR0Len : R0.length = Px.length - shift := by simp [R0]
    rw [hR0Len, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    dsimp only [Option.getD, R0]; simp only [List.getElem_ofFn]
    rwa [show Px.length - 1 - (Px.length - shift - 1) = shift by omega]
  have hR0Ne : R0 ≠ [] := fun h0 => by
    have := congrArg List.length h0; simp [R0] at this; omega
  have hNormR0 : zPolyIsNormal (zPolyNormalise R0) := (zPolyNormalise_idemp R0).symm
  refine ⟨zPolyPrimitivePart_ne_nil hNormR0 (by rw [← hR0Norm]; exact hR0Ne), ?_⟩
  rw [evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff, evalZPolyComplex_normalise]
  change evalZPolyComplex R0 (caComplexInv zx) = (0, 0)
  rw [hR0Eq, caComplexInv_eq_cComplexInv, cComplexInv_eq_cInv]
  exact qqbar_inv_poly hDropNe hzxNe0 hDropRoot

def UnaryOkPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64)
    (c0 u1 : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px : FmpzPoly) (zx zr : CComplex)
    (dRes dX : BitVec 64 → Prop) (R : Mem 64 → Prop) (ok : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (stF : PoolState) (arF : ArenaState) (dResF : BitVec 64 → Prop),
    (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st0.Extends stF ∧
    arF.Wf ∧ ar0.Extends arF ∧ ar0.Conserves arF dRes dResF ∧
    (ok = 1#64 → ∃ (Pr : FmpzPoly) (encF : AcbVal) (allocR' : Nat)
      (dPR' dER dPX dEX : BitVec 64 → Prop),
      Pr ≠ [] ∧ evalZPolyC Pr zr = (0, 0) ∧ encF.contains zr ∧
      (∀ w, encF.contains w → evalZPolyC Pr w = (0, 0) → w = zr) ∧
      (∀ k, dResF k ↔ dPR' k ∨ dER k) ∧ (resPtr ≠ xPtr → ∀ k, dX k ↔ dPX k ∨ dEX k) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arF ⋆
       ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ region s0 u1 ⋆
       WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
       WithDom (AcbAt stF (resPtr + 24#64) encF) dER ⋆
       QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ R) m) ∧
    (ok = 0#64 →
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arF ⋆
       ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ region s0 u1 ⋆
       QqbarUnaryDomFail stF resPtr xPtr Px zx dResF dX ⋆ R) m)

theorem q_unary_ok_fail_of_parts
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64}
    {c0 u1 allocR allocX : Nat} {st0 stF : PoolState} {ar0 : ArenaState} {Px : FmpzPoly}
    {zx zr : CComplex} {encX : AcbVal} {dRes dPR dER dPX dEX dX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : stF.Wf) (hExtF : st0.Extends stF) (hwfAr : ar0.Wf)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdRes : ∀ k, dRes k ↔ dPR k ∨ dER k) (hdX : resPtr ≠ xPtr → ∀ k, dX k ↔ dPX k ∨ dEX k)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar0 ⋆
      ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ region s0 u1 ⋆
      FmpzPolyUnaryCapFail stF resPtr xPtr Px allocR allocX dPR dPX ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 u1 st0 ar0 Px zx zr
      dRes dX R 0#64 m := by
  have hF := q_qqbarUnaryDom_pack_fail (m := m) (allocR := allocR) (allocX := allocX)
    (dPR := dPR) (dER := dER) (dPX := dPX) (dEX := dEX) hPxNe hPxEv hConX hUniqX hdX
    (by framecalc using hm)
  exact ⟨stF, ar0, fun k => dPR k ∨ dER k, Or.inl rfl, hwfF, hExtF, hwfAr,
    ArenaState.Extends.refl ar0,
    ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
      (ArenaState.Conserves.refl ar0 (fun k => dPR k ∨ dER k)),
    fun h => absurd h (by decide), fun _ => by framecalc using hF⟩

theorem q_unary_release_frame_fail
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64}
    {c0 u1 allocR allocX : Nat} {st0 stF : PoolState} {ar arF : ArenaState}
    {Px : FmpzPoly} {zx zr : CComplex} {encX : AcbVal}
    {dRes dPR dER dPX dEX dX dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : stF.Wf) (hExt0F : st0.Extends stF) (hwfAr : ar.Wf) (hwfArF : arF.Wf)
    (hExtArF : ar.clearRetired.Extends arF)
    (hcov : ∀ j, (dDead j ∨ arF.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) j)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arF ⋆ MemDom ar.retired ⋆
      MemDom dDead ⋆ ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
      region s0 u1 ⋆ FmpzPolyUnaryCapFail stF resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stF (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 u1 st0 ar Px zx zr
      dRes dX R 0#64 (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hctxF := qqbarCtxPtrs_of_arbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ _) m)
  obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) (m := m) hwfArF hExtArF.1
    hExtArF.2.1 hExtArF.2.2.1 hcov (by framecalc using hctxF)
  refine ⟨hokRel, ?_⟩
  generalize hmR : storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mR at hmRel ⊢
  have hArbR := qqbarCtxPtrs_to_arbCtx (by framecalc using hmRel :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
      (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ _) mR)
  have hSlotE := q_unary_acb_to_slot (by framecalc using hArbR :
    ((if resPtr = xPtr then WithDom (AcbAt stF (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆ _) mR)
  exact q_unary_ok_fail_of_parts hwfF hExt0F hwfAr hPxNe hPxEv hConX hUniqX hdRes hdX
    (by framecalc using hSlotE)

theorem q_unary_commit_pack_ok
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr zxPtr : BitVec 64}
    {c0 allocR' allocX : Nat} {st0 stL : PoolState} {ar arOut : ArenaState}
    {Px Pr : FmpzPoly} {zx zr : CComplex} {encX vRes : AcbVal}
    {dRes dPR dPR' dER dPX dEX dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hzxEq : zxPtr = s0) (hwfL : stL.Wf) (hExt0L : st0.Extends stL)
    (hwfO : arOut.Wf) (hExtO : ar.Extends arOut) (hConsO : ar.Conserves arOut dPR dPR')
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hPrNe : Pr ≠ []) (hPrEv : evalZPolyC Pr zr = (0, 0)) (hConR : vRes.contains zr)
    (hUniqR : ∀ w, vRes.contains w → evalZPolyC Pr w = (0, 0) → w = zr)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arOut
      (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
      FmpzPolyUnaryCapPost stL resPtr xPtr Px Pr allocR' allocX dPR' dPX ⋆
      WithDom (AcbAt stL (resPtr + 24#64) vRes) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆
      AcbSlot zxPtr ⋆ AcbAt stL (zxPtr + 80#64) vRes ⋆ AcbSlot (zxPtr + 160#64) ⋆ R) m) :
    UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 240 st0 ar Px zx zr
      dRes dX R 1#64 m := by
  have hZ1S := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt stL (zxPtr + 80#64) vRes ⋆ _) m)
  have hreg := q_rejoin_acb3 (p := zxPtr) (m := m) (by framecalc using hZ1S)
  rw [hzxEq] at hreg
  have hArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hreg :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arOut
      (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) m)
  unfold FmpzPolyUnaryCapPost at hArb
  have hRest : (QqbarUnaryDomRest stL resPtr xPtr Px zx dX ⋆
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arOut ⋆
       ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ region s0 240 ⋆
       WithDom (FmpzPolyAtCap stL resPtr Pr allocR') dPR' ⋆
       WithDom (AcbAt stL (resPtr + 24#64) vRes) dER ⋆ R)) m := by
    unfold FmpzPolyUnaryCapRest at hArb; unfold QqbarUnaryDomRest
    by_cases heq : resPtr = xPtr
    · subst heq; simp only [↓reduceIte] at hArb ⊢; framecalc using hArb
    · simp only [heq, ↓reduceIte] at hArb ⊢
      have hx := qqbarIsoAt_withDom_pack hPxNe hPxEv hConX hUniqX (by framecalc using hArb :
        (WithDom (FmpzPolyAtCap stL xPtr Px allocX) dPX ⋆
          WithDom (AcbAt stL (xPtr + 24#64) encX) dEX ⋆ _) m)
      have hx' := q_withDom_congr (fun j => (hdX heq j).symm) hx
      framecalc using hx'
  have hConsRes : ar.Conserves arOut dRes (fun j => dPR' j ∨ dER j) :=
    ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsO)
  exact ⟨stL, arOut, fun j => dPR' j ∨ dER j, Or.inr rfl, hwfL, hExt0L, hwfO, hExtO, hConsRes,
    fun _ => ⟨Pr, vRes, allocR', dPR', dER, dPX, dEX,
      hPrNe, hPrEv, hConR, hUniqR, fun _ => Iff.rfl, hdX, by framecalc using hRest⟩,
    fun h => absurd h (by decide)⟩

theorem q_memDom_false_intro {P : Mem 64 → Prop} {m : Mem 64} (hm : P m) :
    (MemDom (fun _ => False) ⋆ P) m := by
  rw [memDom_empty]; framecalc using hm

theorem q_unary_tail_refine {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64} {c0 allocR' : Nat}
    {st stF : PoolState} {ar arF : ArenaState} {Px Pr : FmpzPoly} {zx zr : CComplex}
    {encF : AcbVal} {dRes dResF dPR' dER dX : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mR0 : Mem 64} {precArg : Arg Val i64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwfF : stF.Wf) (hExt0F : st.Extends stF) (hwfArF : arF.Wf) (hExtArF : ar.Extends arF)
    (hConsF : ar.Conserves arF dRes dResF)
    (hPrNe : Pr ≠ []) (hPrEv : evalZPolyC Pr zr = (0, 0)) (hConF : encF.contains zr)
    (hUniqF : ∀ w, encF.contains w → evalZPolyC Pr w = (0, 0) → w = zr)
    (hdResF : ∀ j, dResF j ↔ dPR' j ∨ dER j)
    (hmR : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆
      WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
      WithDom (AcbAt stF (resPtr + 24#64) encF) dER ⋆
      QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ R) mR0)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr' : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr xPtr Px Pr' zx zr dRes' dX ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var (resPtr + 24#64), Arg.var resPtr, precArg, ()) k) mR0 := by
  have hmArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hmR :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆ _) mR0)
  obtain ⟨hdER, hmFlat⟩ := q_withDom_acbAt_dom (by framecalc using hmArb :
    (WithDom (AcbAt stF (resPtr + 24#64) encF) dER ⋆ _) mR0)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, stF, Pr, allocR', dPR', encF, zr, _,
    hwfF, hPrNe, hPrEv, hConF, hUniqF, by framecalc using hmFlat,
    fun rcR stR encR mR _ hwfR hExtFR => ⟨fun h1R hConR hUniqR hmR' => ?_, fun h0R hmR' => ?_⟩⟩
  · subst h1R
    have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR' :
      (ArbCtxPtrs arbPtr poolPtr stR s0 c0 ⋆ _) mR)
    have hRestR := sep_mono (P' := QqbarUnaryDomRest stR resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFR h)
      (by framecalc using hctxR : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mR)
    have hE' := q_acbAt_to_withDom hdER (by framecalc using hRestR :
      (AcbAt stR (resPtr + 24#64) encR ⋆ _) mR)
    have hiso := q_withDom_congr (fun j => (hdResF j).symm)
      (qqbarIsoAt_withDom_pack hPrNe hPrEv hConR hUniqR (by framecalc using hE' :
        (WithDom (FmpzPolyAtCap stR resPtr Pr allocR') dPR' ⋆
          WithDom (AcbAt stR (resPtr + 24#64) encR) dER ⋆ _) mR))
    exact hK 1#64 mR ((hQ 1#64 stR arF dResF mR (Or.inr rfl) hwfR
      (PoolState.Extends.trans hExt0F hExtFR) hwfArF hExtArF hConsF).1 rfl Pr
      (by unfold QqbarUnaryDomPost; framecalc using hiso))
  · subst h0R
    have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR' :
      (ArbCtxPtrs arbPtr poolPtr stR s0 c0 ⋆ _) mR)
    have hRestR := sep_mono (P' := QqbarUnaryDomRest stR resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFR h)
      (by framecalc using hctxR : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mR)
    have hE' := q_acbSlot_to_withDom hdER (by framecalc using hRestR :
      (AcbSlot (resPtr + 24#64) ⋆ _) mR)
    have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr allocR')
      (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
      (by framecalc using hE' : (WithDom (FmpzPolyAtCap stR resPtr Pr allocR') dPR' ⋆ _) mR)
    have hQslot := q_withDom_congr (fun j => (hdResF j).symm)
      (qqbarSlot_withDom_pack (by framecalc using hPslot :
        (WithDom (FmpzPolySlotCap resPtr allocR') dPR' ⋆
          WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) mR))
    exact hK 0#64 mR ((hQ 0#64 stR arF dResF mR (Or.inl rfl) hwfR
      (PoolState.Extends.trans hExt0F hExtFR) hwfArF hExtArF hConsF).2 rfl
      (by unfold QqbarUnaryDomFail; framecalc using hQslot))

theorem q_unary_tail_simplify {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64} {c0 allocR' : Nat}
    {st stF : PoolState} {ar arF : ArenaState} {Px Pr : FmpzPoly} {zx zr : CComplex}
    {encF : AcbVal} {dRes dResF dPR' dER dX : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mR0 : Mem 64} {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hSimp : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    (hwfF : stF.Wf) (hExt0F : st.Extends stF) (hwfArF : arF.Wf) (hExtArF : ar.Extends arF)
    (hConsF : ar.Conserves arF dRes dResF)
    (hPrNe : Pr ≠ []) (hPrEv : evalZPolyC Pr zr = (0, 0)) (hConF : encF.contains zr)
    (hUniqF : ∀ w, encF.contains w → evalZPolyC Pr w = (0, 0) → w = zr)
    (hdResF : ∀ j, dResF j ↔ dPR' j ∨ dER j)
    (hmR : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆
      WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
      WithDom (AcbAt stF (resPtr + 24#64) encF) dER ⋆
      QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ R) mR0)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr' : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr xPtr Px Pr' zx zr dRes' dX ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_simplify_poly"
      (Arg.var ctxPtr, Arg.var resPtr, ()) k) mR0 := by
  have hiso := q_withDom_congr (fun j => (hdResF j).symm)
    (qqbarIsoAt_withDom_pack hPrNe hPrEv hConF hUniqF (by framecalc using hmR :
      (WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
        WithDom (AcbAt stF (resPtr + 24#64) encF) dER ⋆ _) mR0))
  refine wp_call_spec hSimp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stF, arF, Pr, zr, dResF,
    QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ R, hwfF, hwfArF, by framecalc using hiso,
    fun rcS stS arS dResS mS _ hwfS hExtFS hwfArS hExtArS hConsS =>
      ⟨fun h1S PrS hmS => ?_, fun h0S hmS => ?_⟩⟩
  · subst h1S
    have hRestS := sep_mono (P' := QqbarUnaryDomRest stS resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFS h)
      (by framecalc using hmS : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mS)
    exact hK 1#64 mS ((hQ 1#64 stS arS dResS mS (Or.inr rfl) hwfS
      (PoolState.Extends.trans hExt0F hExtFS) hwfArS
      (ArenaState.Extends.trans hExtArF hExtArS)
      (ArenaState.Conserves.trans hExtArF hExtArS hwfArS hConsF hConsS)).1 rfl PrS
      (by unfold QqbarUnaryDomPost; framecalc using hRestS))
  · subst h0S
    have hRestS := sep_mono (P' := QqbarUnaryDomRest stS resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFS h)
      (by framecalc using hmS : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mS)
    exact hK 0#64 mS ((hQ 0#64 stS arS dResS mS (Or.inl rfl) hwfS
      (PoolState.Extends.trans hExt0F hExtFS) hwfArS
      (ArenaState.Extends.trans hExtArF hExtArS)
      (ArenaState.Conserves.trans hExtArF hExtArS hwfArS hConsF hConsS)).2 rfl
      (by unfold QqbarUnaryDomFail; framecalc using hRestS))

theorem q_unary_acb_op_step {rs : List Ty} {Γ : Env} {sym : Sym}
    {P : CComplex → Prop} {f : CComplex → CComplex}
    {arbPtr poolPtr scrPtr zxPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vz : AcbVal} {R : Mem 64 → Prop} {m : Mem 64} {precArg : Arg Val i64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hOp : Γ.Has sym (acbUnaryFullSpec P f)) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbSlot (zxPtr + 80#64) ⋆
      AcbAt st zxPtr vz ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vRes : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ w, vz.contains w → P w → vRes.contains (f w)) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' (zxPtr + 80#64) vRes ⋆
          AcbAt st' zxPtr vz ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot (zxPtr + 80#64) ⋆
          AcbAt st' zxPtr vz ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) sym
      (Arg.var arbPtr, Arg.var (zxPtr + BitVec.signExtend 64 (1 : BitVec 32) * 80#64),
       Arg.var zxPtr, precArg, ()) k) m := by
  have hse8 : BitVec.signExtend 64 (1 : BitVec 32) * 80#64 = 80#64 := by decide
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec (hOp.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vz, R, hwf, hc, hs, hfit,
    by rw [hse8]; framecalc using hAcb,
    fun rc st' vRes m' h01 hwf' hExt => ⟨fun h1 hv hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; rw [hse8] at hm'
    have hArb' := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vRes m' h01 hwf' hExt).1 rfl hv (by framecalc using hArb')
  · subst h0; rw [hse8] at hm'
    have hArb' := acbCtxPtrs_to_arbCtx hc hs hfit (by framecalc using hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vRes m' h01 hwf' hExt).2 rfl (by framecalc using hArb')

theorem q_unary_eval_deriv_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr zxPtr tmpPtr : BitVec 64} {scrCap allocT : Nat}
    {st : PoolState} {P : FmpzPoly} {dT : BitVec 64 → Prop} {vRes : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {wpArg : Arg Val i64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbSlot (zxPtr + 160#64) ⋆
      WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ AcbAt st (zxPtr + 80#64) vRes ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vD : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (∀ u, vRes.contains u → vD.contains (evalZPolyC (zPolyDeriv P) u)) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' (zxPtr + 160#64) vD ⋆
          WithDom (FmpzPolyAtCap st' tmpPtr P allocT) dT ⋆ AcbAt st' (zxPtr + 80#64) vRes ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot (zxPtr + 160#64) ⋆
          WithDom (FmpzPolyAtCap st' tmpPtr P allocT) dT ⋆ AcbAt st' (zxPtr + 80#64) vRes ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var arbPtr, Arg.var (zxPtr + BitVec.signExtend 64 (2 : BitVec 32) * 80#64),
       Arg.var tmpPtr, Arg.var (zxPtr + BitVec.signExtend 64 (1 : BitVec 32) * 80#64),
       wpArg, ()) k) m := by
  have hse1 : BitVec.signExtend 64 (1 : BitVec 32) * 80#64 = 80#64 := by decide
  have hse2 : BitVec.signExtend 64 (2 : BitVec 32) * 80#64 = 160#64 := by decide
  refine wp_call_spec hEvalD ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, P, allocT, dT, vRes, R, hwf,
    by rw [hse1, hse2]; framecalc using hm,
    fun rc st' vD m' h01 hwf' hExt => ⟨fun h1 hv hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; rw [hse1, hse2] at hm'
    exact (hK 1#64 st' vD m' h01 hwf' hExt).1 rfl hv (by framecalc using hm')
  · subst h0; rw [hse1, hse2] at hm'
    exact (hK 0#64 st' vD m' h01 hwf' hExt).2 rfl (by framecalc using hm')

theorem q_unary_acb_zero_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr zPtr : BitVec 64} {scrCap : Nat} {st : PoolState} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr v ⋆ R) m)
    (hK : ∀ rcZ : BitVec 64, (rcZ = 0#64 → ¬ v.contains (0, 0)) →
      (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr v ⋆ R) m →
      wp Γ Q X (k (rcZ, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
      (Arg.var poolPtr, Arg.var zPtr, ()) k) m := by
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, v, _, hwf, by framecalc using hAcb, fun rcZ _ hZ0 => ?_⟩
  have hArb := acbCtxPtrs_to_arbCtx hc hs hfit (by unfold AcbCtxPtrs; framecalc using hAcb :
    (AcbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  exact hK rcZ hZ0 (by framecalc using hArb)

private theorem q_inv_rev_raw_pack {st : PoolState} {revPtr cRev : BitVec 64}
    {R0 : FmpzPoly} {wsL : List (BitVec 64)} {rlenNat : Nat} {dRev : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hR0Len : R0.length = rlenNat) (hwsLen : wsL.length = rlenNat) (hlt : rlenNat < 2 ^ 58)
    (hden : BigIntListDenotes st wsL R0)
    (hdRevDom : ∀ j, dRev j ↔ inRange revPtr 24 j ∨ inRange cRev (8 * rlenNat) j)
    (hm : (cell64 revPtr cRev ⋆ cell64 (revPtr + 8#64) (BitVec.ofNat 64 R0.length) ⋆
      cell64 (revPtr + 16#64) (BitVec.ofNat 64 rlenNat) ⋆ array64 cRev wsL ⋆ R) m) :
    (WithDom (FmpzPolyRawAtCap st revPtr R0 rlenNat) dRev ⋆ R) m := by
  have h0 : ((cell64 revPtr cRev ⋆ cell64 (revPtr + 8#64) (BitVec.ofNat 64 R0.length) ⋆
      cell64 (revPtr + 16#64) (BitVec.ofNat 64 rlenNat) ⋆ array64 cRev (wsL ++ [])) ⋆ R) m := by
    rw [List.append_nil]; framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨cRev, wsL, [], by omega, by simp [hwsLen], hlt,
    hden, hm1⟩, ?_⟩, hm2⟩
  obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp (by framecalc using hm1 :
    ((cell64 revPtr cRev ⋆ cell64 (revPtr + 8#64) (BitVec.ofNat 64 R0.length) ⋆
      cell64 (revPtr + 16#64) (BitVec.ofNat 64 rlenNat)) ⋆ array64 cRev (wsL ++ [])) m1)
  have hHreg : region revPtr 24 mH := by
    have h3 : array64 revPtr [cRev, BitVec.ofNat 64 R0.length, BitVec.ofNat 64 rlenNat] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cRev (8 * rlenNat) mArr := by
    have := array64_to_region (by simp [hwsLen]; omega) hArr
    simpa [hwsLen] using this
  intro j; rw [hdRevDom j, union_eq, mem_union_iff,
    region_to_memDom (by decide) hHreg j, region_to_memDom (by omega) hAreg j]

theorem q_unary_loop_post_mono {st st' : PoolState}
    {resPtr xPtr tmpPtr : BitVec 64} {allocR allocX allocT : Nat} {Px P : FmpzPoly} {encX : AcbVal}
    {dPR dER dPX dEX dT : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hm : (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆
      WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ R) m) :
    (FmpzPolyUnaryCapPre st' resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st' (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st' (xPtr + 24#64) encX) dEX) ⋆
      WithDom (FmpzPolyAtCap st' tmpPtr P allocT) dT ⋆ R) m := by
  have h1 := q_fmpzPolyUnaryCapPre_mono (m := m) hExt (by framecalc using hm)
  have h2 := q_unary_acb_ite_mono hExt (by framecalc using h1 :
    ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) m)
  have h3 := sep_mono (P' := WithDom (FmpzPolyAtCap st' tmpPtr P allocT) dT)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
    (by framecalc using h2 : (WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ _) m)
  framecalc using h3

theorem q_unary_refine_post_mono {st st' : PoolState}
    {resPtr xPtr tmpPtr : BitVec 64} {allocT : Nat} {P : FmpzPoly} {encX : AcbVal}
    {dER dEX dT : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hm : ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆
      WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ R) m) :
    ((if resPtr = xPtr then WithDom (AcbAt st' (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st' (xPtr + 24#64) encX) dEX) ⋆
      WithDom (FmpzPolyAtCap st' tmpPtr P allocT) dT ⋆ R) m := by
  have h1 := q_unary_acb_ite_mono hExt (by framecalc using hm :
    ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) m)
  have h2 := sep_mono (P' := WithDom (FmpzPolyAtCap st' tmpPtr P allocT) dT)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
    (by framecalc using h1 : (WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ _) m)
  framecalc using h2

theorem q_bv64_mul8 (x : BitVec 64) : x * (8 : BitVec 64) = BitVec.ofNat 64 (8 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm])

private theorem q_unary_zx_null_fail {st : PoolState} {ar : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64}
    {c0 u1 allocR allocX : Nat} {Px : FmpzPoly} {zx zr : CComplex} {encX : AcbVal}
    {dRes dPR dER dPX dEX dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0))
    (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
      ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ region s0 u1 ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 u1
      st ar Px zx zr dRes dX R 0#64 m := by
  have hS := q_fmpzPolyUnaryCapPre_to_slot (by framecalc using hm :
    (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  have hE := q_unary_acb_to_slot (by framecalc using hS :
    ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) m)
  exact q_unary_ok_fail_of_parts hwfSt (PoolState.Extends.refl st) hwfAr
    hPxNe hPxEv hConX hUniqX hdRes hdX (by unfold FmpzPolyUnaryCapFail; framecalc using hE)

private theorem q_unary_alloc_null_release {st : PoolState} {ar ar1 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 zxPtr resPtr xPtr : BitVec 64}
    {c0 allocR allocX : Nat} {Px : FmpzPoly} {zx zr : CComplex} {encX : AcbVal}
    {dRes dPR dER dPX dEX dX dRev : BitVec 64 → Prop} {PRev R : Mem 64 → Prop} {m : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hcov : ∀ j, (dRev j ∨ ar1.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) j)
    (hzxEq : zxPtr = s0) (hDom : ∀ m', PRev m' → MemDom dRev m')
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ PRev ⋆
      AcbAt st zxPtr encX ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 240
      st ar Px zx zr dRes dX R 0#64
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hZ0 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt st zxPtr encX ⋆ _) m)
  have hreg := q_rejoin_acb3 (p := zxPtr) (m := m) (by framecalc using hZ0); rw [hzxEq] at hreg
  have hD := sep_mono (P' := MemDom dRev) hDom (by framecalc using hreg : (PRev ⋆ _) m)
  have hS := q_fmpzPolyUnaryCapPre_to_slot (by framecalc using hD :
    (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  exact q_unary_release_frame_fail (m := m) (zr := zr)
    hwfSt (PoolState.Extends.refl st) hwfAr hwfAr1 hExtAr1 hcov
    hPxNe hPxEv hConX hUniqX hdRes hdX (by unfold FmpzPolyUnaryCapFail; framecalc using hS)

theorem q_unary_cert0_release_pack {st : PoolState}
    {zxPtr s0 resPtr xPtr tmpPtr : BitVec 64} {allocR allocX allocT : Nat}
    {Px P : FmpzPoly} {dPR dPX dT : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hzxEq : zxPtr = s0)
    (hm : (AcbSlot zxPtr ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ R) m) :
    (region s0 240 ⋆ MemDom dT ⋆
      FmpzPolyUnaryCapFail st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m := by
  have hreg := q_rejoin_acb3 (p := zxPtr) (m := m) (by framecalc using hm); rw [hzxEq] at hreg
  have hD := sep_mono (P' := MemDom dT) (fun _ h => h.2)
    (by framecalc using hreg : (WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ _) m)
  have hS := q_fmpzPolyUnaryCapPre_to_slot (by framecalc using hD :
    (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  unfold FmpzPolyUnaryCapFail; framecalc using hS

theorem q_unary_commit0_release_pack {st : PoolState} {ar : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 zxPtr : BitVec 64} {c0 : Nat} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hzxEq : zxPtr = s0)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired
        (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
      AcbSlot zxPtr ⋆ AcbAt st (zxPtr + 80#64) v ⋆ AcbSlot (zxPtr + 160#64) ⋆ R) m) :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar.clearRetired ⋆
      MemDom (fun _ => False) ⋆
      ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
      region s0 240 ⋆ R) m := by
  have hZ1 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt st (zxPtr + 80#64) v ⋆ _) m)
  have hreg := q_rejoin_acb3 (p := zxPtr) (m := m) (by framecalc using hZ1); rw [hzxEq] at hreg
  have hArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hreg :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired
      (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) m)
  have hEmp := q_memDom_false_intro hArb; framecalc using hEmp

theorem q_unary_loop_d0_pack {stL stI stD : PoolState}
    {zxPtr resPtr xPtr : BitVec 64} {allocR allocX : Nat} {Px : FmpzPoly} {encL encX vOp : AcbVal}
    {dPR dER dPX dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExtLI : stL.Extends stI) (hExtID : stI.Extends stD)
    (hm : (AcbAt stI zxPtr encL ⋆ AcbAt stD (zxPtr + 80#64) vOp ⋆
      FmpzPolyUnaryCapPre stL resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    (AcbAt stD zxPtr encL ⋆ AcbSlot (zxPtr + 80#64) ⋆
      FmpzPolyUnaryCapPre stD resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt stD (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stD (xPtr + 24#64) encX) dEX) ⋆ R) m := by
  have hExtLD := PoolState.Extends.trans hExtLI hExtID
  have hZ1 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt stD (zxPtr + 80#64) vOp ⋆ _) m)
  have hZx := sep_mono (P' := AcbAt stD zxPtr encL) (fun _ h => q_acbAt_mono hExtID h)
    (by framecalc using hZ1 : (AcbAt stI zxPtr encL ⋆ _) m)
  have hP := q_fmpzPolyUnaryCapPre_mono (m := m) hExtLD (by framecalc using hZx)
  have hA := q_unary_acb_ite_mono hExtLD (by framecalc using hP :
    ((if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ _) m)
  framecalc using hA

private theorem q_inv_prim_step {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr zxPtr revPtr : BitVec 64}
    {c0 allocR allocX rlenNat : Nat} {st : PoolState} {ar ar1 : ArenaState}
    {Px R0 : FmpzPoly} {zx : CComplex} {encX : AcbVal}
    {dRes dPR dER dPX dEX dX dRev : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hcovRev : ∀ j, (dRev j ∨ ar1.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) j)
    (hR0Len : R0.length = rlenNat) (hzxEq : zxPtr = s0)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hdX : resPtr ≠ xPtr → ∀ j, dX j ↔ dPX j ∨ dEX j)
    (hm : (FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
      WithDom (FmpzPolyAtCap st revPtr (zPolyNormalise R0) rlenNat) dRev ⋆
      AcbAt st zxPtr encX ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m)
    (hK : ∀ (rcP : BitVec 64) (st1 : PoolState) (mP : Mem 64),
      (rcP = 0#64 ∨ rcP = 1#64) → st1.Wf → st.Extends st1 →
      (rcP = 1#64 →
        (FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
         ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
         WithDom (FmpzPolyAtCap st1 revPtr (zPolyPrimitivePart (zPolyNormalise R0)) rlenNat) dRev ⋆
         AcbAt st1 zxPtr encX ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
         cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆
         FmpzPolyUnaryCapPre st1 resPtr xPtr Px allocR allocX dPR dPX ⋆
         (if resPtr = xPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX) ⋆ R) mP →
        wp Γ Q X (k (1#64, ())) mP) ∧
      (rcP = 0#64 →
        storeOk mP i64 (arenaPtr + 8#64) ∧
        UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 240 st ar Px zx
          (caComplexInv zx) dRes dX R 0#64
          (storeMem mP i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) →
        wp Γ Q X (k (0#64, ())) mP)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
      (Arg.var polyPtr, Arg.var revPtr, Arg.var revPtr, ()) k) m := by
  obtain ⟨hc240, hs240, hfit240, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  let RfP : Mem 64 → Prop := MemDom ar.retired ⋆ AcbAt st zxPtr encX ⋆ AcbSlot (zxPtr + 80#64) ⋆
    AcbSlot (zxPtr + 160#64) ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
    cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (s0 + BitVec.ofNat 64 240) ⋆
    cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (c0 - 240)) ⋆
    region (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
    FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
    (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
     else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
          WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R
  have hmPoly : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆
      FmpzPolyUnaryCapPre st revPtr revPtr (zPolyNormalise R0) rlenNat rlenNat dRev dRev ⋆
      RfP) m := by
    unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre; simp only [↓reduceIte]; dsimp only [RfP]
    framecalc using hAcb
  have hNo : (zPolyNormalise R0).length ≤ rlenNat :=
    Nat.le_trans (zPolyNormalise_length_le R0) (by omega)
  refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar1, zPolyNormalise R0, rlenNat, rlenNat, dRev, dRev, RfP,
    hwfSt, hwfAr1, hmPoly,
    fun rcP st1 arP allocP dRevP mP h01 hwf1 hExt1 _ _ _ hNoRe =>
      ⟨fun h1P hmP => ?_, fun h0P hmP => ?_⟩⟩
  · subst h1P; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNo
    unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmP
    simp only [↓reduceIte] at hmP; dsimp only [RfP] at hmP
    have hArbP := acbCtxPtrs_to_arbCtx hc240 hs240 hfit240
      (by unfold AcbCtxPtrs; framecalc using hmP :
        (AcbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mP)
    have hP1 := q_fmpzPolyUnaryCapPre_mono (m := mP) hExt1 (by framecalc using hArbP)
    have hAcb1 := q_unary_acb_ite_mono hExt1 (by framecalc using hP1 :
      ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) mP)
    have hZx1 := sep_mono (P' := AcbAt st1 zxPtr encX) (fun _ h => q_acbAt_mono hExt1 h)
      (by framecalc using hAcb1 : (AcbAt st zxPtr encX ⋆ _) mP)
    exact (hK 1#64 st1 mP h01 hwf1 hExt1).1 rfl (by framecalc using hZx1)
  · subst h0P; obtain ⟨hArE, hDE, hAlE⟩ := hNoRe hNo
    subst hArE; rw [hDE, hAlE] at hmP
    unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmP
    simp only [↓reduceIte] at hmP; dsimp only [RfP] at hmP
    have hArbP := acbCtxPtrs_to_arbCtx hc240 hs240 hfit240
      (by unfold AcbCtxPtrs; framecalc using hmP :
        (AcbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mP)
    have hP1 := q_fmpzPolyUnaryCapPre_mono (m := mP) hExt1 (by framecalc using hArbP)
    have hAcb1 := q_unary_acb_ite_mono hExt1 (by framecalc using hP1 :
      ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) mP)
    have hZ0S := q_acbAt_to_slot_sep (by framecalc using hAcb1 : (AcbAt st zxPtr encX ⋆ _) mP)
    have hregP := q_rejoin_acb3 (p := zxPtr) (m := mP) (by framecalc using hZ0S)
    rw [hzxEq] at hregP
    have hD := sep_mono (P' := MemDom dRev) (fun _ h => h.2)
      (by framecalc using hregP : (WithDom (FmpzPolySlotCap revPtr rlenNat) dRev ⋆ _) mP)
    have hSlotP := q_fmpzPolyUnaryCapPre_to_slot (by framecalc using hD :
      (FmpzPolyUnaryCapPre st1 resPtr xPtr Px allocR allocX dPR dPX ⋆ _) mP)
    exact (hK 0#64 st1 mP h01 hwf1 hExt1).2 rfl
      (q_unary_release_frame_fail (m := mP) (zr := caComplexInv zx) hwf1 hExt1 hwfAr hwfAr1
        hExtAr1 hcovRev hPxNe hPxEv hConX hUniqX hdRes hdX
        (by unfold FmpzPolyUnaryCapFail; framecalc using hSlotP))

theorem q_poly_coeff_load {st : PoolState} {xPtr idx : BitVec 64} {Px : FmpzPoly}
    {m : Mem 64} (hr : FmpzPolyReads st m xPtr Px) (hLt : idx.toNat < Px.length) :
    ∃ cX w : BitVec 64, loadVal m i64 xPtr = some cX ∧
      loadVal m i64 (cX + idx * 8#64) = some w ∧
      BigInt.Denotes st w (Px.getD idx.toNat 0) := by
  obtain ⟨cX, hs, _, _, hlen, _, _, hden, hldC, _, _, hldArr⟩ := hr
  refine ⟨cX, hs[idx.toNat]'(by omega), hldC, ?_, ?_⟩
  · rw [show (8#64 : BitVec 64) = (8 : BitVec 64) from rfl, q_bv64_mul8]
    exact hldArr idx.toNat (by omega)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]
    exact BigIntListDenotes.getElem hden idx.toNat (by omega) hLt

theorem qqbar_inv_wp (Γ : Env)
    (hIsZero : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hAcbInv : Γ.Has "acb_inv" acbInvFullSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, qqbarInvFullSpec xs m Q X → Func.wp Γ qqbar_inv.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, R,
     hwfSt, hwfAr, hzxNe0, hm, hQ⟩
  dsimp only [Func.wp, qqbar_inv, qqbar_inv_body]
  obtain ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hPxNe, hPxEv, hConX, hUniqX, hdRes, hdX,
    hmSp⟩ := q_qqbarUnaryDom_split (by framecalc using hm :
      (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  obtain ⟨cX, hsX, allocX', hPxNorm, hhsXLen, _, hltX, hdenX, hldCX, hldLenX, _, hldArrX⟩ :=
    q_fmpzPolyUnaryCapPre_x_reads (m := m) (by framecalc using hmSp)
  have hPxGe2 : 2 ≤ Px.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPxLenNat : (BitVec.ofNat 64 Px.length).toNat = Px.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨Rx, hmIsoX⟩ := q_qqbarUnaryDom_x_iso (by framecalc using hm :
    (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIsoX, fun rcZ h01Z hZ1 => ?_⟩
  dsimp only
  fbranch hrcNz hrcZ
  · exfalso; exact hzxNe0 (hZ1 (h01Z.resolve_left hrcNz))
  wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLenX, ?_⟩
  fbranch hle1 hgt1
  · exfalso; rw [hPxLenNat] at hle1; change Px.length ≤ 1 at hle1; omega
  obtain ⟨hc0, hs0, hfit, _⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine ⟨arbPtr, q_qqbarCtxPtrs_load_arb (by framecalc using hm),
    polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm),
    arenaPtr, q_qqbarCtxPtrs_load_arena (by framecalc using hm),
    s0, q_qqbarCtxPtrs_load_scr (by framecalc using hm),
    BitVec.ofNat 64 c0, q_qqbarCtxPtrs_load_cap (by framecalc using hm), ?_⟩
  let Rf0 : Mem 64 → Prop := cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
    FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
    (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
     else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
          WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R
  have hmArb0 : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 0) (c0 - 0) ⋆
      region s0 0 ⋆ Rf0) m := by
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
      Nat.sub_zero, region_zero]
    have h0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hmSp :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    dsimp only [Rf0]; framecalc using h0
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 240) (Nat.zero_le c0) hc0 hs0 hfit
    (by decide) hmArb0 (fun zxPtr u1 mA hu1 hmA hZxOk => ?_)
  let UPost := UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 u1
    st ar Px zx (caComplexInv zx) dRes dX R
  fjoin_vars (inv := fun ok mF => UPost ok mF)
  · rintro ⟨stF, arF, dResF, hok01, hwfF, hExt0F, hwfArF, hExtArF, hConsF, hOk1, hOk0⟩
    rcases hok01 with rfl | rfl
    · have hmF0 := hOk0 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr (m := mF) hu1 hc0 hs0 hfit
        (by framecalc using hmF0)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; wp_unfold; exact hqf
      fbranch hokNz hokZ
      · exact absurd rfl hokNz
      wp_unfold; exact hJ 0#64 mR0 ((hQ 0#64 stF arF dResF mR0 (Or.inl rfl) hwfF hExt0F hwfArF
        hExtArF hConsF).2 rfl (by framecalc using hmR))
    · obtain ⟨Pr, encF, allocR', dPR', dER', _, _, hPrNe, hPrEv, hConF, hUniqF, hdResF, _,
        hmF1⟩ := hOk1 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr (m := mF) hu1 hc0 hs0 hfit
        (by framecalc using hmF1)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; wp_unfold; exact hqf
      fbranch hokNz hokZ; rotate_left
      · exact absurd hokZ (by decide)
      wp_unfold; exact q_unary_tail_refine hRefine hwfF hExt0F hwfArF hExtArF hConsF
        hPrNe hPrEv hConF hUniqF hdResF (by framecalc using hmR)
        (fun rc m' h => by wp_unfold; exact hJ rc m' h) hQ
  have hTopExit := hJ
  dsimp only [Rf0] at hmA
  fbranch hzxNz hzx0; rotate_left
  · wp_unfold
    exact hTopExit 0#64 mA (q_unary_zx_null_fail (zr := caComplexInv zx) hwfSt hwfAr
      hPxNe hPxEv hConX hUniqX hdRes hdX (by framecalc using hmA))
  obtain ⟨hzxEq0, hu1Eq⟩ := hZxOk hzxNz
  have hzxEq : zxPtr = s0 := by
    rw [hzxEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu1Val : u1 = 240 := by omega
  subst hu1Val
  have hmCarve := q_carve_acb3 (p := zxPtr) (m := mA) (by rw [hzxEq]; framecalc using hmA)
  wp_unfold
  refine q_unary_acb_set_zx hAcbSet hwfSt (by framecalc using hmCarve) (fun mB hmB => ?_)
  have hmEnt := arena_enter_frame (by framecalc using hmB : (FlintArenaAt arenaPtr ar ⋆ _) mB)
  have hldTopB : loadVal mB i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hmEnt; dsimp only [ArenaState.clearRetired] at hmEnt
    exact loadVal_cell64 (by framecalc using hmEnt)
  have hrdB := q_fmpzPolyUnaryCapPre_x_reads (m := mB) (by framecalc using hmEnt)
  have ⟨_, _, _, _, _, _, _, _, _, hldLenXB, _, _⟩ := hrdB
  wp_unfold; refine ⟨BitVec.ofNat 64 ar.top, hldTopB, BitVec.ofNat 64 Px.length, hldLenXB, ?_⟩
  fwhile_vars (μ := fun sh => Px.length - sh.toNat)
    (inv := fun sh mS => mB = mS ∧ sh.toNat ≤ Px.length ∧
      ∀ j, j < sh.toNat → Px.getD j 0 = 0)
  rotate_left
  · exact hJ 0#64 mB ⟨rfl, Nat.zero_le _, fun _ h => by change _ < 0 at h; omega⟩
  rintro ⟨rfl, hshLe, hshPref⟩
  refine wp_join0 (fun mAfter => mB = mAfter ∧ sh.toNat < Px.length ∧ Px.getD sh.toNat 0 ≠ 0)
    (fun _ mAfter ⟨hEq, hshLtN, hshNz⟩ => ?_)
    (fun _ hShiftDone => ?_)
  rotate_left
  · fbranch hshLt hshGe; rotate_left
    · exfalso
      have hshEq : sh.toNat = Px.length := by rw [hPxLenNat] at hshGe; omega
      exact zPolyIsNormal_last_ne_zero hPxNorm hPxNe (hshPref (Px.length - 1) (by omega))
    have hshLtN : sh.toNat < Px.length := by rw [hPxLenNat] at hshLt; exact hshLt
    obtain ⟨cXB, wSh, hldCXB, hldW, hdenSh⟩ := q_poly_coeff_load hrdB hshLtN
    wp_unfold; refine ⟨cXB, hldCXB, wSh, hldW, ?_⟩
    fbranch hwEq1 hwNe1
    · have hsh0 : Px.getD sh.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hdenSh).mp hwEq1
      have hsh1 : (sh + 1#64).toNat = sh.toNat + 1 := q_bv64_add1_toNat (by omega)
      exact hBack (sh + 1#64) mB (by omega) ⟨rfl, by omega, fun j hj => by
        rw [hsh1] at hj
        by_cases hje : j = sh.toNat
        · subst hje; exact hsh0
        · exact hshPref j (by omega)⟩
    · exact hShiftDone mB ⟨rfl, hshLtN, fun h0 => hwNe1 ((BigInt.Denotes.eq_one_iff hdenSh).mpr h0)⟩
  subst hEq
  let rlenNat := Px.length - sh.toNat
  have hrlenBv : (BitVec.ofNat 64 Px.length - sh).toNat = rlenNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPxLenNat]; omega), hPxLenNat]
  wp_unfold
  refine q_unary_alloc_zp_step hAllocZp (ArenaState.Wf.clearRetired hwfAr)
    (by dsimp only [Arg.val]; omega)
    (by framecalc using hmEnt)
    (fun revPtr ar1 dRev PRev mC hwfAr1 hExtAr1 hConsRev hRevNz hRevDom hmC => ?_)
  have hcovRev : ∀ j, (dRev j ∨ ar1.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) j := fun j => by
    simpa [ArenaState.Delta, ArenaState.clearRetired] using hConsRev j
  fjoin_vars (inv := fun okR mR => UPost okR mR)
  · intro hR; wp_unfold; exact hTopExit okR mR hR
  have hRevExit := hJ
  fbranch hrevNz hrev0; rotate_left
  · obtain ⟨hokRel, hFailR⟩ := q_unary_alloc_null_release (m := mC) (zr := caComplexInv zx)
      hwfSt hwfAr hwfAr1 hExtAr1 hcovRev hzxEq hRevDom hPxNe hPxEv hConX hUniqX hdRes hdX
      (by framecalc using hmC)
    wp_unfold; refine ⟨hokRel, hRevExit 0#64 _ hFailR⟩
  obtain ⟨wsRev0, hwsRev0Len0, rfl⟩ := hRevNz hrevNz
  have hwsRev0Len : wsRev0.length = rlenNat := by
    simp only [Arg.val, hrlenBv] at hwsRev0Len0; rw [hwsRev0Len0]; split <;> omega
  obtain ⟨cRev, _, hwsRev0Lt, hdRevDom0, hflatRev⟩ := q_fmpzPolyBufAt_withDom_unpack
    (by framecalc using hmC : (WithDom (FmpzPolyBufAt revPtr 0 wsRev0) dRev ⋆ _) mC)
  have hdRevDom : ∀ j, dRev j ↔ inRange revPtr 24 j ∨ inRange cRev (8 * rlenNat) j := by
    intro j; rw [hdRevDom0 j, hwsRev0Len]
  let R0 : FmpzPoly := List.ofFn fun i : Fin rlenNat => Px.getD (Px.length - 1 - i.val) 0
  have hR0Len : R0.length = rlenNat := by simp [R0]
  have hR0Get : ∀ (i : Nat) (hi : i < rlenNat),
      R0[i]'(by rw [hR0Len]; exact hi) = Px.getD (Px.length - 1 - i) 0 := fun i hi => by simp [R0]
  wp_unfold
  fwhile_vars (μ := fun i => rlenNat - i.toNat)
    (inv := fun iL mL => ∃ (wsL : List (BitVec 64)) (hwsLen : wsL.length = rlenNat),
      iL.toNat ≤ rlenNat ∧
      (∀ j, j < iL.toNat → ∀ hj : j < rlenNat,
        BigInt.Denotes st (wsL[j]'(by omega)) (Px.getD (Px.length - 1 - j) 0)) ∧
      (cell64 revPtr cRev ⋆ cell64 (revPtr + 8#64) 0#64 ⋆
       cell64 (revPtr + 16#64) (BitVec.ofNat 64 rlenNat) ⋆ array64 cRev wsL ⋆
       FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
       AcbAt st zxPtr encX ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
       cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆
       FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) mL)
  rotate_left
  · exact hJ 0#64 mC ⟨wsRev0, hwsRev0Len, Nat.zero_le _,
      fun _ h _ => by change _ < 0 at h; omega,
      by rw [hwsRev0Len] at hflatRev; framecalc using hflatRev⟩
  rintro ⟨wsL, hwsLen, hiLe, hPref, hmL⟩
  fbranch hiLt hiGe
  · have hiLtN : iL.toNat < rlenNat := by rw [hrlenBv] at hiLt; exact hiLt
    have hsrcBv : (BitVec.ofNat 64 Px.length - 1#64 - iL).toNat = Px.length - 1 - iL.toNat := by
      have h1 : (BitVec.ofNat 64 Px.length - 1#64).toNat = Px.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPxLenNat]; change 1 ≤ Px.length; omega),
          hPxLenNat]; rfl
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; omega), h1]
    obtain ⟨cXL, wSrc, hldCXL, hldSrc, hdenSrc⟩ := q_poly_coeff_load
      (q_fmpzPolyUnaryCapPre_x_reads (m := mL) (by framecalc using hmL)) (by rw [hsrcBv]; omega)
    rw [hsrcBv] at hdenSrc
    obtain ⟨hokS, msL⟩ := store_array64 (i := iL.toNat) wSrc (by omega)
      (by framecalc using hmL : (array64 cRev wsL ⋆ _) mL)
    wp_unfold; refine ⟨cRev, loadVal_cell64 (by framecalc using hmL),
      cXL, hldCXL, wSrc, hldSrc, by rw [q_bv64_mul8]; exact hokS, ?_⟩
    have hi1 : (iL + 1#64).toNat = iL.toNat + 1 := q_bv64_add1_toNat (by omega)
    exact hBack (iL + 1#64) _ (by omega) ⟨wsL.set iL.toNat wSrc,
      by simp [hwsLen], by omega, fun j hj hjR => by
        rw [hi1] at hj
        by_cases hje : j = iL.toNat
        · subst hje; simp only [List.getElem_set_self]; exact hdenSrc
        · rw [List.getElem_set_ne (Ne.symm hje)]; exact hPref j (by omega) hjR,
      by rw [q_bv64_mul8]; framecalc using msL⟩
  have hiEq : iL.toNat = rlenNat := by rw [hrlenBv] at hiGe; omega
  obtain ⟨hokLen, msLen⟩ := store_cell64 (BitVec.ofNat 64 Px.length - sh)
    (by framecalc using hmL : (cell64 (revPtr + 8#64) 0#64 ⋆ _) mL)
  wp_unfold; refine ⟨hokLen, ?_⟩
  generalize hmN0 : storeMem mL i64 (revPtr + 8#64)
      (BitVec.ofNat 64 Px.length - sh) = mN0 at msLen ⊢
  have hrlenBvEq : BitVec.ofNat 64 Px.length - sh = BitVec.ofNat 64 R0.length :=
    BitVec.eq_of_toNat_eq
      (by rw [hrlenBv, hR0Len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [hrlenBvEq] at msLen
  have hdenR0 : BigIntListDenotes st wsL R0 :=
    BigIntListDenotes.of_getElem (by omega) fun j _ _ => by
      rw [hR0Get j (by omega)]; exact hPref j (by omega) (by omega)
  have hRawRev := q_inv_rev_raw_pack (m := mN0) hR0Len hwsLen (by omega) hdenR0 hdRevDom
    (by framecalc using msLen)
  refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st, R0, rlenNat, dRev, _, hwfSt, by framecalc using hRawRev, fun mN1 hmN1 => ?_⟩
  dsimp only
  fjoin_vars (inv := fun okP mP => UPost okP mP)
  · intro hP; wp_unfold; exact hRevExit okP mP hP
  have hPrimExit := hJ
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hmN1), ?_⟩
  refine q_inv_prim_step hPrim hwfSt hwfAr hwfAr1 hExtAr1 hcovRev hR0Len hzxEq
    hPxNe hPxEv hConX hUniqX hdRes hdX (by framecalc using hmN1)
    (fun rcP st1 mP _ hwf1 hExt1 => ⟨fun h1P hmP => ?_, fun h0P hFailP => ?_⟩)
  rotate_left
  · subst h0P; dsimp only; fbranch hpNz hp0
    · exact absurd hpNz (by decide)
    wp_unfold; exact ⟨hFailP.1, hPrimExit 0#64 _ hFailP.2⟩
  subst h1P; dsimp only; fbranch hpNz hp0; rotate_left
  · exact absurd hp0 (by decide)
  let Rev := zPolyPrimitivePart (zPolyNormalise R0)
  obtain ⟨hRevNe, hRevRoot⟩ := q_inv_poly_root hPxEv hzxNe0 hshLtN hshPref hshNz
  wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmP), ?_⟩
  obtain ⟨hc240, hs240, hfit240, hAcbP⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hmP :
    (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mP)
  unfold AcbCtxPtrs at hAcbP
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, Rev, rlenNat, dRev, _, hwf1, by framecalc using hAcbP, fun _ => ?_⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenRev, _, _⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (by framecalc using hAcbP :
      (WithDom (FmpzPolyAtCap st1 revPtr Rev rlenNat) dRev ⋆ _) mP))
  wp_unfold; refine ⟨BitVec.ofNat 64 Rev.length, hldLenRev, ?_⟩
  have hZx1 := acbCtxPtrs_to_arbCtx hc240 hs240 hfit240
    (by unfold AcbCtxPtrs; framecalc using hAcbP :
      (AcbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mP)
  fjoin_vars (inv := fun precE cert mE =>
    ∃ (stE : PoolState) (vInv : AcbVal), (cert = 0#64 ∨ cert = 1#64) ∧ stE.Wf ∧ st1.Extends stE ∧
      (cert = 1#64 → vInv.contains (caComplexInv zx) ∧
        (∀ w, vInv.contains w → evalZPolyC Rev w = (0, 0) → w = caComplexInv zx)) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stE (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
       AcbSlot zxPtr ⋆
       (if cert = 1#64 then AcbAt stE (zxPtr + 80#64) vInv else AcbSlot (zxPtr + 80#64)) ⋆
       AcbSlot (zxPtr + 160#64) ⋆
       FmpzPolyUnaryCapPre stE resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stE (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stE (xPtr + 24#64) encX) dEX) ⋆
       WithDom (FmpzPolyAtCap stE revPtr Rev rlenNat) dRev ⋆ R) mE)
  · rintro ⟨stE, vInv, hcert01, hwfE, hExt1E, hCertOk, hmE⟩
    have hExt0E := PoolState.Extends.trans hExt1 hExt1E
    fjoin_vars (inv := fun okI mI => UPost okI mI)
    · intro hI; wp_unfold; exact hPrimExit okI mI hI
    have hCommitExit := hJ
    refine wp_join0 (fun mRel => ∃ (arF : ArenaState) (dDead : BitVec 64 → Prop),
        arF.Wf ∧ ar.clearRetired.Extends arF ∧
        (∀ j, (dDead j ∨ arF.retired j) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) j) ∧
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arF ⋆ MemDom ar.retired ⋆
         MemDom dDead ⋆ ArbCtxPtrs arbPtr poolPtr stE (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
         region s0 240 ⋆ FmpzPolyUnaryCapFail stE resPtr xPtr Px allocR allocX dPR dPX ⋆
         (if resPtr = xPtr then WithDom (AcbAt stE (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt stE (xPtr + 24#64) encX) dEX) ⋆ R) mRel)
      (fun _ mRel ⟨arF, dDead, hwfArF, hExtArF, hcovF, hmRel⟩ => by
        obtain ⟨hokRel, hFailR⟩ := q_unary_release_frame_fail (m := mRel) (zr := caComplexInv zx)
          hwfE hExt0E hwfAr hwfArF hExtArF hcovF hPxNe hPxEv hConX hUniqX hdRes hdX hmRel
        wp_unfold; refine ⟨hokRel, hCommitExit 0#64 _ hFailR⟩)
      (fun _ hElse => ?_)
    fbranch hcNz hc0; rotate_left
    · have hrc0 : cert = 0#64 := hcert01.resolve_right
        (fun h => by rw [h] at hc0; exact absurd hc0 (by decide))
      subst hrc0; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmE
      have hRel0 := q_unary_cert0_release_pack (m := mE) hzxEq (by framecalc using hmE)
      wp_unfold; exact hElse mE ⟨ar1, dRev, hwfAr1, hExtAr1, hcovRev, by framecalc using hRel0⟩
    have hrc1 : cert = 1#64 := hcert01.resolve_left hcNz
    subst hrc1; simp only [↓reduceIte] at hmE
    obtain ⟨hConR, hUniqR⟩ := hCertOk rfl
    have hAtT := withDom_mono_pred (P' := FmpzPolyAt stE revPtr Rev)
      (fun _ h => fmpzPolyAtCap_to_at h)
      (by framecalc using hmE : (WithDom (FmpzPolyAtCap stE revPtr Rev rlenNat) dRev ⋆ _) mE)
    have hctx1 := qqbarCtxPtrs_of_arbCtx (by framecalc using hAtT :
      (ArbCtxPtrs arbPtr poolPtr stE (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mE)
    have hmEmp := q_memDom_false_intro hctx1
    wp_unfold
    refine q_unary_commit_step (dFrame := fun _ => False) hCommit hwfE hwfAr1 hwfAr hExtAr1
      (fun j => by simp only [false_or]; exact hcovRev j) (by framecalc using hmEmp)
      (fun rcC arOut allocR' dPR' m1 _ => ⟨fun h1C hwfO hExtO hConsO hm1 => ?_, fun h0C hm1 => ?_⟩)
    · subst h1C; dsimp only; fbranch hcmNz hcm0; rotate_left
      · exact absurd hcm0 (by decide)
      wp_unfold
      rw [show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
      have hSlotE := q_unary_acb_to_slot (by framecalc using hm1 :
        ((if resPtr = xPtr then WithDom (AcbAt stE (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt stE (xPtr + 24#64) encX) dEX) ⋆ _) m1)
      refine q_unary_acb_set_res hAcbSet hwfE (by framecalc using hSlotE) (fun m2 hm2 => ?_)
      wp_unfold; exact hCommitExit 1#64 m2 (q_unary_commit_pack_ok hzxEq hwfE hExt0E hwfO hExtO
        hConsO hPxNe hPxEv hConX hUniqX hRevNe hRevRoot hConR hUniqR hdRes hdX
        (by framecalc using hm2))
    · subst h0C; dsimp only; fbranch hcmNz hcm0
      · exact absurd hcmNz (by decide)
      have hRel0 := q_unary_commit0_release_pack (m := m1) hzxEq (by framecalc using hm1)
      wp_unfold; exact hElse m1 ⟨ar.clearRetired, fun _ => False, ArenaState.Wf.clearRetired hwfAr,
        ArenaState.Extends.refl _, fun j => by simp [ArenaState.clearRetired, inRange],
        by framecalc using hRel0⟩
  have hLoopExit := hJ
  fwhile_vars (μ := fun pr => 8192 - pr.toNat)
    (inv := fun pr mL => ∃ (stL : PoolState) (encL : AcbVal),
      stL.Wf ∧ st1.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
      encL.contains zx ∧ (∀ w, encL.contains w → evalZPolyC Px w = (0, 0) → w = zx) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
       AcbAt stL zxPtr encL ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
       FmpzPolyUnaryCapPre stL resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆
       WithDom (FmpzPolyAtCap stL revPtr Rev rlenNat) dRev ⋆ R) mL)
  rotate_left
  · exact hJ 128#64 mP ⟨st1, encX, hwf1, PoolState.Extends.refl st1, by decide, by decide,
      hConX, hUniqX, by framecalc using hZx1⟩
  rintro ⟨stL, encL, hwfL, hExt1L, hpr128, hprLe, hConL, hUniqL, hmL⟩
  fbranch hprOk hprDone; rotate_left
  · have hZ0S := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL zxPtr encL ⋆ _) mL)
    wp_unfold; exact hLoopExit pr 0#64 mL ⟨stL, (.indet, .indet), Or.inl rfl, hwfL, hExt1L,
      fun h => absurd h (by decide),
      (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hZ0S)⟩
  have hpr4096 : pr.toNat ≤ 4096 := hprOk
  refine wp_join0 (fun mRef => ∃ (stR : PoolState), stR.Wf ∧ stL.Extends stR ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stR (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
       AcbAt stR zxPtr encL ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
       FmpzPolyUnaryCapPre stR resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stR (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stR (xPtr + 24#64) encX) dEX) ⋆
       WithDom (FmpzPolyAtCap stR revPtr Rev rlenNat) dRev ⋆ R) mRef)
    (fun _ mRef ⟨stR, hwfR, hExtLR, hmRef⟩ => by
      wp_unfold
      refine q_unary_refine_zx_step hRefine hwfR hPxNe hPxEv hConL hUniqL
        (by framecalc using hmRef)
        (fun rcR stR2 encR2 mR2 _ hwfR2 hExtR2 =>
          ⟨fun h1R hConR2 hUniqR2 hmR2 => ?_, fun h0R hmR2 => ?_⟩)
      · subst h1R; dsimp only; fbranch hrf0 hrfNz
        · exact absurd hrf0 (by decide)
        have hRevR2 := q_unary_refine_post_mono (m := mR2) hExtR2 (by framecalc using hmR2)
        have hpr2 : (pr * 2#64).toNat = pr.toNat * 2 := by
          rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        wp_unfold; exact hBack (pr * 2#64) mR2 (by omega) ⟨stR2, encR2, hwfR2,
          PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLR hExtR2),
          by omega, by omega, hConR2, hUniqR2, by framecalc using hRevR2⟩
      · subst h0R; dsimp only; fbranch hrf0 hrfNz; rotate_left
        · exact absurd rfl hrfNz
        have hRevR2 := q_unary_refine_post_mono (m := mR2) hExtR2 (by framecalc using hmR2)
        wp_unfold; exact hLoopExit pr 0#64 mR2 ⟨stR2, (.indet, .indet), Or.inl rfl, hwfR2,
          PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLR hExtR2),
          fun h => absurd h (by decide),
          (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte];
              framecalc using hRevR2)⟩)
    (fun _ hGoRef => ?_)
  wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmL), ?_⟩
  refine q_unary_acb_zero_step hAcbZero hwfL (by framecalc using hmL) (fun rcZ hZ0 hmZ => ?_)
  fbranch hz0 hzNz; rotate_left
  · wp_unfold; exact hGoRef mL ⟨stL, hwfL, PoolState.Extends.refl stL, by framecalc using hmZ⟩
  wp_unfold
  refine q_unary_acb_op_step hAcbInv hwfL (by framecalc using hmZ)
    (fun rcI stI vInv mI _ hwfI hExtLI => ⟨fun h1I hvInv hmI => ?_, fun h0I hmI => ?_⟩)
  rotate_left
  · subst h0I; dsimp only; fbranch hiNz hi0
    · exact absurd hiNz (by decide)
    have hRevI := q_unary_loop_post_mono (m := mI) hExtLI (by framecalc using hmI)
    wp_unfold; exact hGoRef mI ⟨stI, hwfI, hExtLI, by framecalc using hRevI⟩
  subst h1I; dsimp only; fbranch hiNz hi0; rotate_left
  · exact absurd hi0 (by decide)
  have hRevI := sep_mono (P' := WithDom (FmpzPolyAtCap stI revPtr Rev rlenNat) dRev)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLI h)
    (by framecalc using hmI : (WithDom (FmpzPolyAtCap stL revPtr Rev rlenNat) dRev ⋆ _) mI)
  wp_unfold; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  refine q_unary_eval_deriv_step hEvalD hwfI (by framecalc using hRevI)
    (fun rcD stD vD mD _ hwfD hExtID => ⟨fun h1D hvD hmD => ?_, fun h0D hmD => ?_⟩)
  rotate_left
  · subst h0D; dsimp only; fbranch hdNz hd0
    · exact absurd hdNz (by decide)
    have hD0 := q_unary_loop_d0_pack (m := mD) hExtLI hExtID (by framecalc using hmD)
    wp_unfold; exact hGoRef mD ⟨stD, hwfD, PoolState.Extends.trans hExtLI hExtID,
      by framecalc using hD0⟩
  subst h1D; dsimp only; fbranch hdNz hd0; rotate_left
  · exact absurd hd0 (by decide)
  have hExtLD := PoolState.Extends.trans hExtLI hExtID
  wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmD), ?_⟩
  rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide]
  refine q_unary_acb_zero_step hAcbZero hwfD (by framecalc using hmD) (fun rcDZ hDZ0 hmDZ => ?_)
  have hZ2S := q_acbAt_to_slot_sep
    (by framecalc using hmDZ : (AcbAt stD (zxPtr + 160#64) vD ⋆ _) mD)
  fbranch hdz0 hdzNz
  · have hPD := q_fmpzPolyUnaryCapPre_mono (m := mD) hExtLD (by framecalc using hZ2S)
    have hAcbD := q_unary_acb_ite_mono hExtLD (by framecalc using hPD :
      ((if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ _) mD)
    have hZ0S := q_acbAt_to_slot_sep (by framecalc using hAcbD : (AcbAt stI zxPtr encL ⋆ _) mD)
    have hConInv : vInv.contains (caComplexInv zx) := by
      rw [caComplexInv_eq_cComplexInv]; exact hvInv zx hConL hzxNe0
    have hUniqInv : ∀ w, vInv.contains w → evalZPolyC Rev w = (0, 0) → w = caComplexInv zx :=
      fun w hw hwr => by
        rw [evalZPolyC_eq_evalZPolyComplex] at hwr
        exact qqbar_unique_root_of_any_deriv_encl
          (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
          (hDZ0 hdz0) w (caComplexInv zx) hw hConInv hwr
          (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hRevRoot)
    wp_unfold; exact hLoopExit pr 1#64 mD ⟨stD, vInv, Or.inr rfl, hwfD,
      PoolState.Extends.trans hExt1L hExtLD, fun _ => ⟨hConInv, hUniqInv⟩,
      (by simp only [↓reduceIte]; framecalc using hZ0S)⟩
  · have hD0 := q_unary_loop_d0_pack (m := mD) hExtLI hExtID (by framecalc using hZ2S)
    wp_unfold; exact hGoRef mD ⟨stD, hwfD, hExtLD, by framecalc using hD0⟩

/-! ## 54. `qqbar_sqrt_wp` -/

private theorem q_caComplexSqrt_zero : caComplexSqrt (0, 0) = (0, 0) := by
  rw [caComplexSqrt_eq_cComplexSqrt]; unfold cComplexSqrt cComplexAbs
  have h0 : (0 : CReal) * 0 + 0 * 0 = 0 := by grind
  have hs0 : cSqrt 0 = 0 := CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
    (by rw [cSqrt_mul_self (CReal.le_refl 0)]; grind)
  have hh0 : CReal.ofRat (1 / 2) * ((0 : CReal) + 0) = 0 := by grind
  have hh1 : CReal.ofRat (1 / 2) * ((0 : CReal) - 0) = 0 := by grind
  simp only [CReal.le_refl, ↓reduceIte, h0, hs0, hh0, hh1]

private theorem q_caComplexSqrt_one : caComplexSqrt (1, 0) = (1, 0) := by
  rw [caComplexSqrt_eq_cComplexSqrt]; unfold cComplexSqrt cComplexAbs
  have h1 : (1 : CReal) * 1 + 0 * 0 = 1 := by grind
  have h01 : (0 : CReal) ≤ 1 := (CReal.ofRat_le_iff 0 1).mpr (by decide)
  have hs1 : cSqrt 1 = 1 := CReal.eq_of_sq_eq (cSqrt_nonneg 1) h01
    (by rw [cSqrt_mul_self h01]; grind)
  have hs0 : cSqrt 0 = 0 := CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
    (by rw [cSqrt_mul_self (CReal.le_refl 0)]; grind)
  have hh2 : CReal.ofRat (1 / 2) * ((1 : CReal) + 1) = 1 := by
    change CReal.ofRat (1 / 2) * (CReal.ofRat 1 + CReal.ofRat 1) = CReal.ofRat 1
    rw [← CReal.ofRat_add, ← CReal.ofRat_mul]; congr 1; grind
  have hh0 : CReal.ofRat (1 / 2) * ((1 : CReal) - 1) = 0 := by grind
  simp only [CReal.le_refl, ↓reduceIte, h1, hs1, hh2, hh0, hs0]

private theorem q_zPolyInflate2_ne_nil {P : FmpzPoly} (hnorm : zPolyIsNormal P) (hne : P ≠ []) :
    zPolyInflate P 2 ≠ [] := by
  have haux : ∀ Q : FmpzPoly, Q ≠ [] →
      zPolyInflateAux 1 Q ≠ [] ∧ polyLastD (zPolyInflateAux 1 Q) 0 = polyLastD Q 0 := by
    intro Q; induction Q with
    | nil => intro h; exact absurd rfl h
    | cons c cs ih =>
      intro _
      cases cs with
      | nil => simp [zPolyInflateAux, polyLastD]
      | cons d ds =>
        obtain ⟨hne1, hlast1⟩ := ih (by simp)
        have hlen : 1 ≤ (zPolyInflateAux 1 (d :: ds)).length := by
          cases h : zPolyInflateAux 1 (d :: ds) with
          | nil => exact absurd h hne1
          | cons _ _ => simp
        refine ⟨by simp [zPolyInflateAux], ?_⟩
        simp only [zPolyInflateAux, List.replicate, List.cons_append, List.nil_append, polyLastD]
        cases h : zPolyInflateAux 1 (d :: ds) with
        | nil => exact absurd h hne1
        | cons u us => rw [h] at hlast1; exact hlast1
  change zPolyNormalise (zPolyInflateAux 1 (zPolyNormalise P)) ≠ []
  rw [← hnorm]
  obtain ⟨hne1, hlast1⟩ := haux P hne
  have hGetLast : ∀ (L : FmpzPoly), L ≠ [] → L.getD (L.length - 1) 0 = polyLastD L 0 := by
    intro L; induction L with
    | nil => intro h; exact absurd rfl h
    | cons c cs ih =>
      intro _; cases cs with
      | nil => rfl
      | cons d ds =>
        change (d :: ds).getD ((d :: ds).length - 1) 0 = polyLastD (d :: ds) 0
        exact ih (fun h => by cases h)
  have hPnz : polyLastD P 0 ≠ 0 := by
    have h := zPolyIsNormal_last_ne_zero hnorm hne
    rwa [← hGetLast P hne]
  have hnorm1 : zPolyIsNormal (zPolyInflateAux 1 P) := by
    apply zPolyIsNormal_of_last_ne_zero (Or.inr ?_)
    rw [hGetLast _ hne1, hlast1]; exact hPnz
  rw [← hnorm1]; exact hne1

private theorem q_unary_inflate_step {rs : List Ty} {Γ : Env}
    {arenaPtr infPtr resPtr xPtr : BitVec 64} {allocI allocR allocX : Nat}
    {st : PoolState} {ar : ArenaState} {Px : FmpzPoly} {dI dPR dPX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hInflate : Γ.Has "fmpz_poly_inflate" fmpzPolyInflateCapSpec)
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hAlloc : 2 * Px.length ≤ allocI)
    (hm : (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzPolySlotCap infPtr allocI) dI ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        (FlintArenaAt arenaPtr ar ⋆
          WithDom (FmpzPolyAtCap st infPtr (zPolyInflate Px 2) allocI) dI ⋆
          FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzPolySlotCap infPtr allocI) dI ⋆
          FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_inflate"
      (Arg.var arenaPtr, Arg.var infPtr, Arg.var xPtr, Arg.imm 2#64, ()) k) m := by
  have hNe : ∀ (a : Nat) (d : BitVec 64 → Prop) (F : Mem 64 → Prop),
      (WithDom (FmpzPolySlotCap infPtr allocI) dI ⋆ WithDom (FmpzPolyAtCap st xPtr Px a) d ⋆ F) m →
      infPtr ≠ xPtr := fun a d F h heq => by
    subst heq
    obtain ⟨_, _, _, hB⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
      (by framecalc using h : (WithDom (FmpzPolySlotCap infPtr allocI) dI ⋆ _) m)
    obtain ⟨c1, _, _, _, hu1⟩ := q_fmpzPolyBufAt_withDom_unpack
      (by framecalc using hB : (WithDom (FmpzPolyBufAt infPtr _ _) dI ⋆ _) m)
    obtain ⟨c2, _, _, _, _, _, _, _, _, hu2⟩ := q_fmpzPolyAtCap_withDom_unpack
      (by framecalc using hu1 : (WithDom (FmpzPolyAtCap st infPtr Px a) d ⋆ _) m)
    exact cell64_sep_ne (by framecalc using hu2 : (cell64 infPtr c1 ⋆ cell64 infPtr c2 ⋆ _) m) rfl
  have hNeed :
      (if Px = [] then 0 else (Px.length - 1) * (2#64 : BitVec 64).toNat + 1) ≤ allocI := by
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl]
    cases Px with
    | nil => simp
    | cons _ _ => simp at hAlloc ⊢; omega
  by_cases heq : resPtr = xPtr
  · subst heq; unfold FmpzPolyUnaryCapPre at hm; simp only [↓reduceIte] at hm
    have hne : infPtr ≠ resPtr :=
      hNe allocR dPR (FlintArenaAt arenaPtr ar ⋆ R) (by framecalc using hm)
    refine wp_call_spec hInflate ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, Px, allocI, allocR, dI, dPR, R, hwfSt, hwfAr, by decide,
      by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm,
      fun rc ar' alloc' dI' m' h01 _ _ _ hNoRe => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNeed
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hK 1#64 m' h01).1 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm')
    · subst h0; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNeed
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hK 0#64 m' h01).2 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm')
  · unfold FmpzPolyUnaryCapPre at hm; simp only [heq, ↓reduceIte] at hm
    have hne : infPtr ≠ xPtr := hNe allocX dPX
      (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ R)
      (by framecalc using hm)
    refine wp_call_spec hInflate ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, Px, allocI, allocX, dI, dPX, WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ R,
      hwfSt, hwfAr, by decide,
      by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm,
      fun rc ar' alloc' dI' m' h01 _ _ _ hNoRe => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNeed
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hK 1#64 m' h01).1 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; framecalc using hm')
    · subst h0; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNeed
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hK 0#64 m' h01).2 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; framecalc using hm')

private theorem q_unary_cert_real_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr zxPtr resPtr xPtr : BitVec 64} {scrCap allocR allocX : Nat}
    {st : PoolState} {Px : FmpzPoly} {zx : CComplex} {vz : AcbVal} {dPR dPX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hCert : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hwf : st.Wf) (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0))
    (hCon : vz.contains zx) (hUniq : ∀ w, vz.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zxPtr vz ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      vz'.contains zx → (∀ w, vz'.contains w → evalZPolyC Px w = (0, 0) → w = zx) →
      (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zxPtr vz' ⋆
        FmpzPolyUnaryCapPre st' resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_poly_cert_real"
      (Arg.var arbPtr, Arg.var zxPtr, Arg.var xPtr, ()) k) m := by
  by_cases heq : resPtr = xPtr
  · subst heq; unfold FmpzPolyUnaryCapPre at hm; simp only [↓reduceIte] at hm
    refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocR, dPR, vz, zx, R,
      hwf, hPxNe, hPxEv, hCon, hUniq, by framecalc using hm,
      fun rc st' vz' m' h01 hwf' hExt hc hu _ hm' =>
        hK rc st' vz' m' h01 hwf' hExt hc hu
          (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm')⟩
  · unfold FmpzPolyUnaryCapPre at hm; simp only [heq, ↓reduceIte] at hm
    refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocX, dPX, vz, zx,
      WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ R,
      hwf, hPxNe, hPxEv, hCon, hUniq, by framecalc using hm,
      fun rc st' vz' m' h01 hwf' hExt hc hu _ hm' =>
        hK rc st' vz' m' h01 hwf' hExt hc hu
          (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; framecalc using hm')⟩

private theorem q_unary_arb_zero_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr zPtr : BitVec 64} {scrCap : Nat} {st : PoolState} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} {isIm : Bool} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hArbZero : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr v ⋆ R) m)
    (hK : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zPtr v ⋆ R) m →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_contains_zero"
      (Arg.var poolPtr, Arg.var (if isIm then zPtr + 40#64 else zPtr), ()) k) m := by
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  have hUnp := q_acbAt_unpack (by framecalc using hAcb : (AcbAt st zPtr v ⋆ _) m)
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, v.1, _, hwf,
      q_arbReads_of_arbAt (by framecalc using hUnp : (ArbAt st zPtr v.1 ⋆ _) m),
      by framecalc using hAcb, fun rc h01 _ => hK rc h01 hm⟩
  · simp only [↓reduceIte]
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, v.2, _, hwf,
      q_arbReads_of_arbAt (by framecalc using hUnp : (ArbAt st (zPtr + 40#64) v.2 ⋆ _) m),
      by framecalc using hAcb, fun rc h01 _ => hK rc h01 hm⟩

theorem qqbar_sqrt_wp (Γ : Env)
    (hIsZero : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hZero : Γ.Has "qqbar_zero" qqbarZeroFullSpec)
    (hIsOne : Γ.Has "qqbar_is_one" qqbarIsOneSpec)
    (hOne : Γ.Has "qqbar_one" qqbarOneFullSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpec)
    (hInflate : Γ.Has "fmpz_poly_inflate" fmpzPolyInflateCapSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hCertReal : Γ.Has "qqbar_poly_cert_real" qqbarPolyCertRealSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hArbZero : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hAcbSqrt : Γ.Has "acb_sqrt" acbSqrtFullSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec) :
    ∀ xs m Q X, qqbarSqrtFullSpec xs m Q X → Func.wp Γ qqbar_sqrt.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, R,
     hwfSt, hwfAr, _, hm, hQ⟩
  dsimp only [Func.wp, qqbar_sqrt, qqbar_sqrt_body]
  obtain ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hPxNe, hPxEv, hConX, hUniqX, hdRes, hdX,
    hmSp⟩ := q_qqbarUnaryDom_split (by framecalc using hm :
      (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  obtain ⟨_, _, _, hPxNorm, _, _, hltX, _, _, hldLenX, _, _⟩ :=
    q_fmpzPolyUnaryCapPre_x_reads (m := m) (by framecalc using hmSp)
  have hPxGe2 : 2 ≤ Px.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPxLenNat : (BitVec.ofNat 64 Px.length).toNat = Px.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLenX, ?_⟩
  fbranch hle1 hgt1
  · exfalso; rw [hPxLenNat] at hle1; change Px.length ≤ 1 at hle1; omega
  obtain ⟨Rx, hmIsoX⟩ := q_qqbarUnaryDom_x_iso (by framecalc using hm :
    (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIsoX, fun rcZ h01Z hZ1 => ?_⟩
  dsimp only; fbranch hzNz hz0
  · have hzx0 : zx = (0, 0) := hZ1 (h01Z.resolve_left hzNz)
    subst hzx0; rw [q_caComplexSqrt_zero] at hQ
    exact q_unary_const_call hZero hwfSt hwfAr hm hQ
  refine wp_call_spec hIsOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIsoX, fun rcO h01O hO1 => ?_⟩
  dsimp only; fbranch hoNz ho0
  · have hzx1 : zx = (1, 0) := hO1 (h01O.resolve_left hoNz)
    subst hzx1; rw [q_caComplexSqrt_one] at hQ
    exact q_unary_const_call hOne hwfSt hwfAr hm hQ
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (by framecalc using hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  have hmEnt := arena_enter_frame (by framecalc using hctxU : (FlintArenaAt arenaPtr ar ⋆ _) m)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hmEnt; dsimp only [ArenaState.clearRetired] at hmEnt
    exact loadVal_cell64 (by framecalc using hmEnt)
  wp_unfold
  refine ⟨arbPtr, q_qqbarCtxPtrs_load_arb (by framecalc using hm),
    polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm),
    arenaPtr, q_qqbarCtxPtrs_load_arena (by framecalc using hm),
    s0, q_qqbarCtxPtrs_load_scr (by framecalc using hm),
    BitVec.ofNat 64 c0, q_qqbarCtxPtrs_load_cap (by framecalc using hm),
    BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  let Rf0 : Mem 64 → Prop := cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar.clearRetired ⋆ MemDom ar.retired ⋆
    FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
    (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
     else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
          WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R
  have hmArb0 : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 0) (c0 - 0) ⋆
      region s0 0 ⋆ Rf0) m := by
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
      Nat.sub_zero, region_zero]
    have h0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hmSp :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    have h1 := arena_enter_frame (by framecalc using h0 : (FlintArenaAt arenaPtr ar ⋆ _) m)
    dsimp only [Rf0]; framecalc using h1
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 240) (Nat.zero_le c0) hc0 hs0 hfit
    (by decide) hmArb0 (fun zxPtr u1 mA hu1 hmA hZxOk => ?_)
  dsimp only [Rf0] at hmA
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenA, _, _⟩ :=
    q_fmpzPolyUnaryCapPre_x_reads (m := mA) (by framecalc using hmA)
  wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldLenA, ?_⟩
  have h2Len : ((2 : BitVec 64) * BitVec.ofNat 64 Px.length).toNat = 2 * Px.length := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, hPxLenNat,
      Nat.mod_eq_of_lt (by omega)]
  have h2LenLt : ((2 : BitVec 64) * BitVec.ofNat 64 Px.length).toNat < 2 ^ 60 := by omega
  refine q_unary_alloc_zp_step hAllocZp (ArenaState.Wf.clearRetired hwfAr) h2LenLt
    (by framecalc using hmA)
    (fun infPtr ar1 dInf PInf mB hwfAr1 hExtAr1 hConsInf hInfNz hInfDom hmB => ?_)
  let UPost := UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 u1
    st ar Px zx (caComplexSqrt zx) dRes dX R
  fjoin_vars (inv := fun ok mF => UPost ok mF)
  · rintro ⟨stF, arF, dResF, hok01, hwfF, hExt0F, hwfArF, hExtArF, hConsF, hOk1, hOk0⟩
    rcases hok01 with rfl | rfl
    · have hmF0 := hOk0 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu1 hc0 hs0 hfit
        (by framecalc using hmF0 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr arF ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
          region s0 u1 ⋆ _) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; wp_unfold; exact hqf
      fbranch hokNz hokZ
      · exact absurd rfl hokNz
      wp_unfold
      exact hJ 0#64 mR0 ((hQ 0#64 stF arF dResF mR0 (Or.inl rfl) hwfF hExt0F hwfArF hExtArF
        hConsF).2 rfl (by framecalc using hmR))
    · obtain ⟨Pr, encF, allocR', dPR', dER', _, _, hPrNe, hPrEv, hConF, hUniqF, hdResF, _,
        hmF1⟩ := hOk1 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu1 hc0 hs0 hfit
        (by framecalc using hmF1 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr arF ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
          region s0 u1 ⋆ _) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; wp_unfold; exact hqf
      fbranch hokNz hokZ; rotate_left
      · exact absurd hokZ (by decide)
      wp_unfold
      exact q_unary_tail_simplify hSimplify hwfF hExt0F hwfArF hExtArF hConsF
        hPrNe hPrEv hConF hUniqF hdResF (by framecalc using hmR)
        (fun rc m' h => by wp_unfold; exact hJ rc m' h) hQ
  have hTopExit := hJ
  have hcovB : ∀ j, (dInf j ∨ ar1.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) j := fun j => by
    have hc := hConsInf j; simp only [ArenaState.Delta, ArenaState.clearRetired, false_or] at hc
    exact hc
  refine wp_join0 (fun mFail =>
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       MemDom dInf ⋆ ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
       region s0 u1 ⋆ FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) mFail)
    (fun _ mFail hmFail => by
      have hSlotP := q_fmpzPolyUnaryCapPre_to_slot (by framecalc using hmFail :
        (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) mFail)
      obtain ⟨hokRel, hFailR⟩ := q_unary_release_frame_fail (m := mFail) (zr := caComplexSqrt zx)
        hwfSt (PoolState.Extends.refl st) hwfAr hwfAr1 hExtAr1 hcovB hPxNe hPxEv hConX hUniqX
        hdRes hdX (by unfold FmpzPolyUnaryCapFail; framecalc using hSlotP)
      wp_unfold; refine ⟨hokRel, hTopExit 0#64 _ hFailR⟩)
    (fun _ hGoFail => ?_)
  have hmFailB : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      MemDom dInf ⋆ ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
      region s0 u1 ⋆ FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) mB := by
    have hD := sep_mono (P' := MemDom dInf) hInfDom (by framecalc using hmB : (PInf ⋆ _) mB)
    framecalc using hD
  fbranch hzxNz hzx0; rotate_left
  · wp_unfold; exact hGoFail mB hmFailB
  fbranch hinfNz hinf0; rotate_left
  · wp_unfold; exact hGoFail mB hmFailB
  obtain ⟨hzxEq0, hu1Eq⟩ := hZxOk hzxNz
  have hzxEq : zxPtr = s0 := by
    rw [hzxEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu1Val : u1 = 240 := by omega
  subst hu1Val
  obtain ⟨wsInf, hwsInfLen0, rfl⟩ := hInfNz hinfNz
  have hwsInfLen : wsInf.length = 2 * Px.length := by
    simp only [Arg.val, h2Len] at hwsInfLen0; rw [hwsInfLen0]; split <;> omega
  have hmBSlot := withDom_mono_pred (P' := FmpzPolySlotCap infPtr (2 * Px.length))
    (fun _ hb => ⟨0, wsInf, hwsInfLen, hb⟩)
    (by framecalc using hmB : (WithDom (FmpzPolyBufAt infPtr 0 wsInf) dInf ⋆ _) mB)
  wp_unfold
  refine q_unary_inflate_step hInflate hwfSt hwfAr1 (Nat.le_refl _) (by framecalc using hmBSlot)
    (fun rcI mI _ => ⟨fun h1I hmI => ?_, fun h0I hmI => ?_⟩)
  rotate_left
  · subst h0I; dsimp only; fbranch hiNz hi0
    · exact absurd hiNz (by decide)
    have hD := sep_mono (P' := MemDom dInf) (fun _ h => h.2)
      (by framecalc using hmI : (WithDom (FmpzPolySlotCap infPtr (2 * Px.length)) dInf ⋆ _) mI)
    wp_unfold; exact hGoFail mI (by framecalc using hD)
  subst h1I; dsimp only; fbranch hiNz hi0; rotate_left
  · exact absurd hi0 (by decide)
  let InfP := zPolyInflate Px 2
  have hInfNe : InfP ≠ [] := q_zPolyInflate2_ne_nil hPxNorm hPxNe
  have hInfRoot : evalZPolyC InfP (caComplexSqrt zx) = (0, 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex, caComplexSqrt_eq_cComplexSqrt]
    exact qqbar_sqrt_poly (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hPxEv)
  have hmCarve := q_carve_acb3 (p := zxPtr) (m := mI) (by rw [hzxEq]; framecalc using hmI)
  wp_unfold
  refine q_unary_acb_set_zx hAcbSet hwfSt (by framecalc using hmCarve) (fun m1 hm1 => ?_)
  refine q_unary_cert_real_step hCertReal hwfSt hPxNe hPxEv hConX hUniqX (by framecalc using hm1)
    (fun isR st1 enc1 m2 _ hwf1 hExt1 hCon1 hUniq1 hm2 => ?_)
  have hAcb1 := q_unary_acb_ite_mono hExt1 (by framecalc using hm2 :
    ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) m2)
  have hInf1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 infPtr InfP (2 * Px.length)) dInf)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (by framecalc using hAcb1 :
      (WithDom (FmpzPolyAtCap st infPtr InfP (2 * Px.length)) dInf ⋆ _) m2)
  wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hInf1), ?_⟩
  obtain ⟨hc240, hs240, hfit240, hAcb2⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hInf1 :
    (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) m2)
  unfold AcbCtxPtrs at hAcb2
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, InfP, 2 * Px.length, dInf, _, hwf1, by framecalc using hAcb2, fun _ => ?_⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenInf, _, _⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (by framecalc using hAcb2 :
      (WithDom (FmpzPolyAtCap st1 infPtr InfP (2 * Px.length)) dInf ⋆ _) m2))
  wp_unfold; refine ⟨BitVec.ofNat 64 InfP.length, hldLenInf, ?_⟩
  have hArb2 := acbCtxPtrs_to_arbCtx hc240 hs240 hfit240
    (by unfold AcbCtxPtrs; framecalc using hAcb2 :
      (AcbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) m2)
  fjoin_vars (inv := fun precE cert mE =>
    ∃ (stE : PoolState) (vSq : AcbVal), (cert = 0#64 ∨ cert = 1#64) ∧ stE.Wf ∧ st1.Extends stE ∧
      (cert = 1#64 → vSq.contains (caComplexSqrt zx) ∧
        (∀ w, vSq.contains w → evalZPolyC InfP w = (0, 0) → w = caComplexSqrt zx)) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stE (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
       AcbSlot zxPtr ⋆
       (if cert = 1#64 then AcbAt stE (zxPtr + 80#64) vSq else AcbSlot (zxPtr + 80#64)) ⋆
       AcbSlot (zxPtr + 160#64) ⋆
       FmpzPolyUnaryCapPre stE resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stE (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stE (xPtr + 24#64) encX) dEX) ⋆
       WithDom (FmpzPolyAtCap stE infPtr InfP (2 * Px.length)) dInf ⋆ R) mE)
  · rintro ⟨stE, vSq, hcert01, hwfE, hExt1E, hCertOk, hmE⟩
    have hExt0E := PoolState.Extends.trans hExt1 hExt1E
    fjoin_vars (inv := fun okI mI => UPost okI mI)
    · intro hI; wp_unfold; exact hTopExit okI mI hI
    have hCommitExit := hJ
    refine wp_join0 (fun mRel => ∃ (arF : ArenaState) (dDead : BitVec 64 → Prop),
        arF.Wf ∧ ar.clearRetired.Extends arF ∧
        (∀ j, (dDead j ∨ arF.retired j) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) j) ∧
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr arF ⋆ MemDom ar.retired ⋆
         MemDom dDead ⋆ ArbCtxPtrs arbPtr poolPtr stE (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
         region s0 240 ⋆ FmpzPolyUnaryCapFail stE resPtr xPtr Px allocR allocX dPR dPX ⋆
         (if resPtr = xPtr then WithDom (AcbAt stE (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt stE (xPtr + 24#64) encX) dEX) ⋆ R) mRel)
      (fun _ mRel ⟨arF, dDead, hwfArF, hExtArF, hcovF, hmRel⟩ => by
        obtain ⟨hokRel, hFailR⟩ := q_unary_release_frame_fail (m := mRel) (zr := caComplexSqrt zx)
          hwfE hExt0E hwfAr hwfArF hExtArF hcovF hPxNe hPxEv hConX hUniqX hdRes hdX hmRel
        wp_unfold; refine ⟨hokRel, hCommitExit 0#64 _ hFailR⟩)
      (fun _ hElse => ?_)
    fbranch hcNz hc0; rotate_left
    · have hrc0 : cert = 0#64 := hcert01.resolve_right
        (fun h => by rw [h] at hc0; exact absurd hc0 (by decide))
      subst hrc0; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmE
      have hRel0 := q_unary_cert0_release_pack (m := mE) hzxEq (by framecalc using hmE)
      wp_unfold; exact hElse mE ⟨ar1, dInf, hwfAr1, hExtAr1, hcovB, by framecalc using hRel0⟩
    have hrc1 : cert = 1#64 := hcert01.resolve_left hcNz
    subst hrc1; simp only [↓reduceIte] at hmE
    obtain ⟨hConR, hUniqR⟩ := hCertOk rfl
    have hAtT := withDom_mono_pred (P' := FmpzPolyAt stE infPtr InfP)
      (fun _ h => fmpzPolyAtCap_to_at h)
      (by framecalc using hmE :
        (WithDom (FmpzPolyAtCap stE infPtr InfP (2 * Px.length)) dInf ⋆ _) mE)
    have hctx1 := qqbarCtxPtrs_of_arbCtx (by framecalc using hAtT :
      (ArbCtxPtrs arbPtr poolPtr stE (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mE)
    have hmEmp := q_memDom_false_intro hctx1
    wp_unfold
    refine q_unary_commit_step (dFrame := fun _ => False) hCommit hwfE hwfAr1 hwfAr hExtAr1
      (fun j => by simp only [false_or]; exact hcovB j) (by framecalc using hmEmp)
      (fun rcC arOut allocR' dPR' m1 _ => ⟨fun h1C hwfO hExtO hConsO hm1 => ?_, fun h0C hm1 => ?_⟩)
    · subst h1C; dsimp only; fbranch hcmNz hcm0; rotate_left
      · exact absurd hcm0 (by decide)
      wp_unfold
      rw [show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
      have hSlotE := q_unary_acb_to_slot (by framecalc using hm1 :
        ((if resPtr = xPtr then WithDom (AcbAt stE (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt stE (xPtr + 24#64) encX) dEX) ⋆ _) m1)
      refine q_unary_acb_set_res hAcbSet hwfE (by framecalc using hSlotE) (fun m2 hm2 => ?_)
      wp_unfold; exact hCommitExit 1#64 m2 (q_unary_commit_pack_ok hzxEq hwfE hExt0E hwfO hExtO
        hConsO hPxNe hPxEv hConX hUniqX hInfNe hInfRoot hConR hUniqR hdRes hdX
        (by framecalc using hm2))
    · subst h0C; dsimp only; fbranch hcmNz hcm0
      · exact absurd hcmNz (by decide)
      have hRel0 := q_unary_commit0_release_pack (m := m1) hzxEq (by framecalc using hm1)
      wp_unfold; exact hElse m1 ⟨ar.clearRetired, fun _ => False, ArenaState.Wf.clearRetired hwfAr,
        ArenaState.Extends.refl _, fun j => by simp [ArenaState.clearRetired, inRange],
        by framecalc using hRel0⟩
  have hLoopExit := hJ
  fwhile_vars (μ := fun pr => 8192 - pr.toNat)
    (inv := fun pr mL => ∃ (stL : PoolState) (encL : AcbVal),
      stL.Wf ∧ st1.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
      encL.contains zx ∧ (∀ w, encL.contains w → evalZPolyC Px w = (0, 0) → w = zx) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
       AcbAt stL zxPtr encL ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
       FmpzPolyUnaryCapPre stL resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆
       WithDom (FmpzPolyAtCap stL infPtr InfP (2 * Px.length)) dInf ⋆ R) mL)
  rotate_left
  · exact hJ 128#64 m2 ⟨st1, enc1, hwf1, PoolState.Extends.refl st1, by decide, by decide,
      hCon1, hUniq1, by framecalc using hArb2⟩
  rintro ⟨stL, encL, hwfL, hExt1L, hpr128, hprLe, hConL, hUniqL, hmL⟩
  fbranch hprOk hprDone; rotate_left
  · have hZ0S := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL zxPtr encL ⋆ _) mL)
    wp_unfold; exact hLoopExit pr 0#64 mL ⟨stL, (.indet, .indet), Or.inl rfl, hwfL, hExt1L,
      fun h => absurd h (by decide),
      (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hZ0S)⟩
  have hpr4096 : pr.toNat ≤ 4096 := hprOk
  fjoin_vars (inv := fun bad mBad => mL = mBad ∧ (bad = 0#64 ∨ bad = 1#64))
  rotate_left
  · fbranch hisRNz hisR0
    · wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmL), ?_⟩
      refine q_unary_arb_zero_step (isIm := false) hArbZero hwfL (by framecalc using hmL)
        (fun rc h01 _ => by wp_unfold; exact hJ rc mL ⟨rfl, h01⟩)
    · wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmL), ?_⟩
      refine q_unary_arb_zero_step (isIm := true) hArbZero hwfL (by framecalc using hmL)
        (fun rc h01 _ => by wp_unfold; exact hJ rc mL ⟨rfl, h01⟩)
  rintro ⟨rfl, _⟩
  refine wp_join0 (fun mRef => ∃ (stR : PoolState), stR.Wf ∧ stL.Extends stR ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stR (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆
       AcbAt stR zxPtr encL ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
       FmpzPolyUnaryCapPre stR resPtr xPtr Px allocR allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt stR (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stR (xPtr + 24#64) encX) dEX) ⋆
       WithDom (FmpzPolyAtCap stR infPtr InfP (2 * Px.length)) dInf ⋆ R) mRef)
    (fun _ mRef ⟨stR, hwfR, hExtLR, hmRef⟩ => by
      wp_unfold
      refine q_unary_refine_zx_step hRefine hwfR hPxNe hPxEv hConL hUniqL
        (by framecalc using hmRef)
        (fun rcR stR2 encR2 mR2 _ hwfR2 hExtR2 =>
          ⟨fun h1R hConR2 hUniqR2 hmR2 => ?_, fun h0R hmR2 => ?_⟩)
      · subst h1R; dsimp only; fbranch hrf0 hrfNz
        · exact absurd hrf0 (by decide)
        have hInfR2 := q_unary_refine_post_mono (m := mR2) hExtR2 (by framecalc using hmR2)
        have hpr2 : (pr * 2#64).toNat = pr.toNat * 2 := by
          rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        wp_unfold; exact hBack (pr * 2#64) mR2 (by omega) ⟨stR2, encR2, hwfR2,
          PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLR hExtR2),
          by omega, by omega, hConR2, hUniqR2, by framecalc using hInfR2⟩
      · subst h0R; dsimp only; fbranch hrf0 hrfNz; rotate_left
        · exact absurd rfl hrfNz
        have hInfR2 := q_unary_refine_post_mono (m := mR2) hExtR2 (by framecalc using hmR2)
        wp_unfold; exact hLoopExit pr 0#64 mR2 ⟨stR2, (.indet, .indet), Or.inl rfl, hwfR2,
          PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLR hExtR2),
          fun h => absurd h (by decide),
          (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte];
              framecalc using hInfR2)⟩)
    (fun _ hGoRef => ?_)
  fbranch hbad0 hbadNz; rotate_left
  · wp_unfold; exact hGoRef mL ⟨stL, hwfL, PoolState.Extends.refl stL, by framecalc using hmL⟩
  wp_unfold
  refine q_unary_acb_op_step hAcbSqrt hwfL (by framecalc using hmL)
    (fun rcS stS vSq mS _ hwfS hExtLS => ⟨fun h1S hvSq hmS => ?_, fun h0S hmS => ?_⟩)
  rotate_left
  · subst h0S; dsimp only; fbranch hsNz hs0
    · exact absurd hsNz (by decide)
    have hInfS := q_unary_loop_post_mono (m := mS) hExtLS (by framecalc using hmS)
    wp_unfold; exact hGoRef mS ⟨stS, hwfS, hExtLS, by framecalc using hInfS⟩
  subst h1S; dsimp only; fbranch hsNz hs0; rotate_left
  · exact absurd hs0 (by decide)
  have hInfS := sep_mono (P' := WithDom (FmpzPolyAtCap stS infPtr InfP (2 * Px.length)) dInf)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLS h)
    (by framecalc using hmS :
      (WithDom (FmpzPolyAtCap stL infPtr InfP (2 * Px.length)) dInf ⋆ _) mS)
  wp_unfold; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  refine q_unary_eval_deriv_step hEvalD hwfS (by framecalc using hInfS)
    (fun rcD stD vD mD _ hwfD hExtSD => ⟨fun h1D hvD hmD => ?_, fun h0D hmD => ?_⟩)
  rotate_left
  · subst h0D; dsimp only; fbranch hdNz hd0
    · exact absurd hdNz (by decide)
    have hD0 := q_unary_loop_d0_pack (m := mD) hExtLS hExtSD (by framecalc using hmD)
    wp_unfold; exact hGoRef mD ⟨stD, hwfD, PoolState.Extends.trans hExtLS hExtSD,
      by framecalc using hD0⟩
  subst h1D; dsimp only; fbranch hdNz hd0; rotate_left
  · exact absurd hd0 (by decide)
  have hExtLD := PoolState.Extends.trans hExtLS hExtSD
  wp_unfold; refine ⟨poolPtr, arbCtxPtrs_load_pool (by framecalc using hmD), ?_⟩
  rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide]
  refine q_unary_acb_zero_step hAcbZero hwfD (by framecalc using hmD) (fun rcDZ hDZ0 hmDZ => ?_)
  have hZ2S := q_acbAt_to_slot_sep
    (by framecalc using hmDZ : (AcbAt stD (zxPtr + 160#64) vD ⋆ _) mD)
  fbranch hdz0 hdzNz
  · have hPD := q_fmpzPolyUnaryCapPre_mono (m := mD) hExtLD (by framecalc using hZ2S)
    have hAcbD := q_unary_acb_ite_mono hExtLD (by framecalc using hPD :
      ((if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ _) mD)
    have hZ0S := q_acbAt_to_slot_sep (by framecalc using hAcbD : (AcbAt stS zxPtr encL ⋆ _) mD)
    have hConSq : vSq.contains (caComplexSqrt zx) := by
      rw [caComplexSqrt_eq_cComplexSqrt]; exact hvSq zx hConL trivial
    have hUniqSq : ∀ w, vSq.contains w → evalZPolyC InfP w = (0, 0) → w = caComplexSqrt zx :=
      fun w hw hwr => by
        rw [evalZPolyC_eq_evalZPolyComplex] at hwr
        exact qqbar_unique_root_of_any_deriv_encl
          (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
          (hDZ0 hdz0) w (caComplexSqrt zx) hw hConSq hwr
          (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hInfRoot)
    wp_unfold; exact hLoopExit pr 1#64 mD ⟨stD, vSq, Or.inr rfl, hwfD,
      PoolState.Extends.trans hExt1L hExtLD, fun _ => ⟨hConSq, hUniqSq⟩,
      (by simp only [↓reduceIte]; framecalc using hZ0S)⟩
  · have hD0 := q_unary_loop_d0_pack (m := mD) hExtLS hExtSD (by framecalc using hZ2S)
    wp_unfold; exact hGoRef mD ⟨stD, hwfD, hExtLD, by framecalc using hD0⟩

end

#assert_std3 qqbar_neg_wp
#assert_std3 qqbar_conj_wp
#assert_std3 qqbar_inv_wp
#assert_std3 qqbar_sqrt_wp

end LeanQbe.T.Examples.Flint.Proofs
