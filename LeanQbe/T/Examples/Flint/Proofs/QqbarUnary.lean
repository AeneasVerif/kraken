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

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩
private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
private theorem qu_bv64_lt58 {n : Nat} (h : n < 2 ^ 58) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
private theorem qu_add1_lt58 {x : BitVec 64} {n : Nat} (hle : x.toNat ≤ n) (hn : n < 2 ^ 58) :
    (x + 1#64).toNat = x.toNat + 1 :=
  q_bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hle hn)) (by decide))
private theorem qu_nat_lt_of_lt_succ_ne {j k : Nat} (h1 : j < k + 1) (h2 : j ≠ k) : j < k :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem qu_nat_sub_succ_lt {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)
private theorem qu_creal_neg_neg (x : CReal) : -(-x) = x := by
  have h := congrArg (· + x) (CReal.neg_add_cancel (-x))
  rw [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero, CReal.zero_add] at h; exact h
private theorem qu_creal_neg_inj {a b : CReal} (h : -a = -b) : a = b := by
  rw [← qu_creal_neg_neg a, ← qu_creal_neg_neg b, h]
private theorem qu_creal_mul_zero (c : CReal) : c * (0 : CReal) = 0 := by
  have hz : c * 0 + c * 0 = c * 0 := by rw [← CReal.mul_add, CReal.add_zero]
  simpa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] using congrArg (· + -(c * 0)) hz
private theorem qu_creal_zero_mul (c : CReal) : (0 : CReal) * c = 0 := by
  rw [CReal.mul_comm]; exact qu_creal_mul_zero c
private theorem qu_creal_sub_self (x : CReal) : x - x = 0 := by
  rw [CReal.sub_eq_add_neg, CReal.add_neg_cancel]
private theorem qu_cc_one_mul (z : CComplex) : (1 : CComplex) * z = z := by
  apply Prod.ext
  · change (1 : CReal) * z.1 - 0 * z.2 = z.1
    rw [CReal.one_mul, qu_creal_zero_mul, CReal.sub_eq_add_neg]
    have h0 : -(0 : CReal) = 0 := by
      have h := CReal.zero_add (-(0 : CReal)); rw [CReal.add_neg_cancel] at h; exact h.symm
    rw [h0, CReal.add_zero]
  · change (1 : CReal) * z.2 + 0 * z.1 = z.2
    rw [CReal.one_mul, qu_creal_zero_mul, CReal.add_zero]
private theorem qu_cc_zero_add (z : CComplex) : (0 : CComplex) + z = z :=
  Prod.ext (CReal.zero_add z.1) (CReal.zero_add z.2)
private theorem qu_cc_mul_assoc (a b c : CComplex) : a * (b * c) = (a * b) * c :=
  (CComplex.cMul_assoc a b c).symm
private theorem qu_pr_double {pr : BitVec 64} (h128 : 128 ≤ pr.toNat) (h4096 : pr.toNat ≤ 4096) :
    (pr * 2#64).toNat = pr.toNat * 2 ∧ 8192 - (pr * 2#64).toNat < 8192 - pr.toNat ∧
    128 ≤ (pr * 2#64).toNat ∧ (pr * 2#64).toNat ≤ 8192 := by
  have h2 : (pr * 2#64).toNat = pr.toNat * 2 := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 2 h4096) (by decide))]
  rw [h2]
  exact ⟨rfl, Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt h4096 (by decide))
      (Nat.mul_two pr.toNat ▸ Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) h128)),
    Nat.le_trans h128 (Nat.le_mul_of_pos_right _ (by decide)), Nat.mul_le_mul_right 2 h4096⟩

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
      (fperm% hm : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m)
    fperm h'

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
  have hslot := q_fmpzPolyUnaryCapPre_to_slot (fperm% hm :
    (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  have htopNat : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans hwfAr.1 (Nat.le_add_left _ _)) hwfAr.2.2.2.2)]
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
    Or.inl ⟨dSrc, fun j => by rw [hbufEq, htopNat]; exact hcov j, fperm% hslot⟩,
    fun rc ar1 alloc1 dPR1 m1 h01 hwf1 hExt1 hCons1 _ =>
      ⟨fun h1 hm1 => ?_, fun h0 hEq1 hEqD hm1 => ?_⟩⟩
  · subst h1; rw [harSavedEq] at hExt1 hCons1
    obtain ⟨arOut, hwfO, hExtO, hConsO, hmO⟩ := q_qqbarCtxPtrs_reattach_retired hwf1 hExt1 hCons1
      (fperm% hm1 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
          MemDom ar.retired ⋆ _) m1)
    exact (hK 1#64 arOut alloc1 dPR1 m1 h01).1 rfl hwfO hExtO hConsO
      (by unfold FmpzPolyUnaryCapPost; fperm hmO)
  · subst h0; rw [harSavedEq] at hEq1 hm1
    exact (hK 0#64 ar.clearRetired allocR dPR m1 h01).2 rfl
      (by unfold FmpzPolyUnaryCapFail; fperm hm1)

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
  have hctx1 := qqbarCtxPtrs_pack hc0 hs0 hfit (fperm% hm1 :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m1)
  have hE := q_unary_acb_to_slot (fperm% hctx1 :
    ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) m1)
  have hF := q_qqbarUnaryDom_pack_fail (m := m1) (allocR := alloc1) (allocX := allocX)
    (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) hPxNe hPxEv hConX hUniqX hdX
    (fperm% hE)
  fperm hF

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
      (fperm% hmL : (WithDom (AcbAt stL (resPtr + 24#64) encX) dER ⋆ _) mL)
    refine wp_call_spec hCall ?_; dsimp only [vals, Arg.val]
    refine Or.inr ⟨stL, encX, _, rfl, hwfL, fperm% hflat,
      fun rc st2 vres m2 _ hwf2 hExtL2 => ⟨fun h1 hvEq hm2 => ?_, fun h0 hm2 => ?_⟩⟩
    · subst h1; subst hvEq
      fsep_apply [q_fmpzPolyAtCap_withDom_mono hExtL2, q_acbAt_to_withDom hdER,
        qqbarCtxPtrs_pack hc0 hs0 hfit] at hm2
      have hPost := q_qqbarUnaryDom_pack_post (m := m2) (allocR := alloc1) (allocX := allocX)
        (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) (dX := dX)
        hPrNe hPrEv hConR hUniqR hPxNe hPxEv hConX hUniqX hdX
        (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest; simp only [↓reduceIte]
            fperm hm2)
      exact (hQ 1#64 st2 ar1 (fun k => dPR1 k ∨ dER k) m2 (Or.inr rfl) hwf2
        (PoolState.Extends.trans hExtL hExtL2) hwfAr1 hExtAr1 hCons1).1 rfl Pr
        (fperm% hPost)
    · subst h0
      have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc1)
        (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
        (fperm% hm2 : (WithDom (FmpzPolyAtCap stL resPtr Pr alloc1) dPR1 ⋆ _) m2)
      fsep_apply [q_acbSlot_to_withDom hdER, qqbarCtxPtrs_pack hc0 hs0 hfit] at hPslot
      have hFail := q_qqbarUnaryDom_pack_fail (st := st2) (m := m2) (allocR := alloc1)
        (allocX := allocX) (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) (dX := dX)
        hPxNe hPxEv hConX hUniqX hdX
        (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest; simp only [↓reduceIte]
            fperm hPslot)
      exact (hQ 0#64 st2 ar1 (fun k => dPR1 k ∨ dER k) m2 (Or.inl rfl) hwf2
        (PoolState.Extends.trans hExtL hExtL2) hwfAr1 hExtAr1 hCons1).2 rfl
        (fperm% hFail)
  · simp only [heq, ↓reduceIte] at hmL
    obtain ⟨hdER, hflat1⟩ := q_withDom_acbSlot_dom
      (fperm% hmL : (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) mL)
    obtain ⟨hdEX, hflat2⟩ := q_withDom_acbAt_dom
      (fperm% hflat1 : (WithDom (AcbAt stL (xPtr + 24#64) encX) dEX ⋆ _) mL)
    refine wp_call_spec hCall ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨stL, encX, _, hwfL, fperm% hflat2,
      fun rc st2 vres m2 _ hwf2 hExtL2 => ⟨fun h1 hvEq hm2 => ?_, fun h0 hm2 => ?_⟩⟩
    · subst h1; subst hvEq
      fsep_apply [q_fmpzPolyAtCap_withDom_mono hExtL2, FmpzPolyUnaryCapRest.monoQ hExtL2,
        q_acbAt_to_withDom hdER (p := resPtr + 24#64),
        q_acbAt_to_withDom hdEX (p := xPtr + 24#64),
        qqbarCtxPtrs_pack hc0 hs0 hfit] at hm2
      have hPost := q_qqbarUnaryDom_pack_post (m := m2) (allocR := alloc1) (allocX := allocX)
        (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) (dX := dX)
        hPrNe hPrEv hConR hUniqR hPxNe hPxEv hConX hUniqX hdX
        (by unfold FmpzPolyUnaryCapPost; simp only [heq, ↓reduceIte]; fperm hm2)
      exact (hQ 1#64 st2 ar1 (fun k => dPR1 k ∨ dER k) m2 (Or.inr rfl) hwf2
        (PoolState.Extends.trans hExtL hExtL2) hwfAr1 hExtAr1 hCons1).1 rfl Pr
        (fperm% hPost)
    · subst h0
      have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc1)
        (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
        (fperm% hm2 : (WithDom (FmpzPolyAtCap stL resPtr Pr alloc1) dPR1 ⋆ _) m2)
      fsep_apply [FmpzPolyUnaryCapRest.monoQ hExtL2, q_acbSlot_to_withDom hdER,
        q_acbAt_to_withDom hdEX, qqbarCtxPtrs_pack hc0 hs0 hfit] at hPslot
      have hFail := q_qqbarUnaryDom_pack_fail (st := st2) (m := m2) (allocR := alloc1)
        (allocX := allocX) (dPR := dPR1) (dER := dER) (dPX := dPX) (dEX := dEX) (dX := dX)
        hPxNe hPxEv hConX hUniqX hdX
        (by unfold FmpzPolyUnaryCapFail; simp only [heq, ↓reduceIte]; fperm hPslot)
      exact (hQ 0#64 st2 ar1 (fun k => dPR1 k ∨ dER k) m2 (Or.inl rfl) hwf2
        (PoolState.Extends.trans hExtL hExtL2) hwfAr1 hExtAr1 hCons1).2 rfl
        (fperm% hFail)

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
    (fperm% hm : (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  obtain ⟨_, _, _, hPxNorm, _, hlePx, hltPx, _, _, hldLenX, _, _⟩ :=
    q_fmpzPolyUnaryCapPre_x_reads (m := m) (fperm% hmSp)
  have hPxGe2 : 2 ≤ Px.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPx1 : 1 ≤ Px.length := Nat.le_trans (by decide) hPxGe2
  have hPx58 : Px.length < 2 ^ 58 := Nat.lt_of_le_of_lt hlePx hltPx
  have hPxLenNat : (BitVec.ofNat 64 Px.length).toNat = Px.length := qu_bv64_lt58 hPx58
  fsteps_straight; refine wp_ld hldLenX ?_
  fbranch hle1 hgt1
  · exfalso; rw [hPxLenNat] at hle1; exact Nat.not_le.mpr hPxGe2 hle1
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_poly (fperm% hmSp)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arena (fperm% hmSp)) ?_
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (fperm% hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hPolySet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, Px, allocR, allocX, dPR, dPX, _, hwfSt, hwfAr, fperm% hctxU,
    fun rcS ar1 alloc1 dPR1 m1 _ hwfAr1 hExtAr1 hConsP1 _ =>
      ⟨fun h1S hm1 => ?_, fun h0S hm1 => ?_⟩⟩
  rotate_left
  · subst h0S; fguard; fsteps_straight
    have hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k) :=
      ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
        (q_conserves_or_right hConsP1)
    exact (hQ 0#64 st ar1 (fun k => dPR1 k ∨ dER k) m1 (Or.inl rfl) hwfSt
      (PoolState.Extends.refl st) hwfAr1 hExtAr1 hCons1).2 rfl
      (q_unary_poly_set_fail hc0 hs0 hfit hPxNe hPxEv hConX hUniqX hdX (fperm% hm1))
  subst h1S; fguard
  have hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k) :=
    ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsP1)
  unfold FmpzPolyUnaryCapPost at hm1
  obtain ⟨cRes, hsR, tailR, _, hhsRLen, hleR, hltR, hdenR, hdPR1Eq, hflatR⟩ :=
    q_fmpzPolyAtCap_withDom_unpack (fperm% hm1 :
      (WithDom (FmpzPolyAtCap st resPtr Px alloc1) dPR1 ⋆ _) m1)
  let degNat := Px.length - 1
  have hdegLt : degNat < Px.length := Nat.sub_lt hPx1 (by decide)
  have hdegBv : (BitVec.ofNat 64 Px.length - 1#64).toNat = degNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPxLenNat]; exact hPx1), hPxLenNat]; rfl
  let prCoeff (j : Nat) : Int := if (degNat - j) % 2 = 1 then -Px.getD j 0 else Px.getD j 0
  let Pr : FmpzPoly := List.ofFn (fun j : Fin Px.length => prCoeff j.val)
  have hPrLen : Pr.length = Px.length := by simp [Pr]
  have hPrGet : ∀ (j : Nat) (hj : j < Px.length),
      Pr[j]'(by rw [hPrLen]; exact hj) = prCoeff j := fun j hj => by simp [Pr]
  have hPrNe : Pr ≠ [] := fun h0 => by
    have := congrArg List.length h0; rw [hPrLen, List.length_nil] at this
    exact Nat.ne_of_gt hPx1 this
  have hPrNorm : zPolyIsNormal Pr := by
    apply zPolyIsNormal_of_last_ne_zero (Or.inr ?_)
    rw [hPrLen, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hPrLen.symm ▸ hdegLt), hPrGet degNat hdegLt]
    dsimp only [Option.getD, prCoeff]; rw [Nat.sub_self]
    simp only [Nat.zero_mod, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    exact zPolyIsNormal_last_ne_zero hPxNorm hPxNe
  have hPrRootIff : ∀ w : CComplex, evalZPolyC Pr w = (0, 0) ↔ evalZPolyC Px (-w) = (0, 0) :=
    q_neg_poly_root_iff hPrLen fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hPrLen]; exact hi)]
      exact hPrGet i hi
  fsteps_straight
  fwhile_vars (μ := fun i => Px.length - i.toNat)
    (inv := fun iL mL =>
      ∃ (stL : PoolState) (wsL : List (BitVec 64)) (hwsLLen : wsL.length = Px.length),
        stL.Wf ∧ st.Extends stL ∧ iL.toNat ≤ Px.length ∧
        (∀ j : Nat, j < iL.toNat → ∀ hj : j < Px.length,
          BigInt.Denotes stL (wsL[j]'(hwsLLen.symm ▸ hj)) (prCoeff j)) ∧
        (∀ j : Nat, iL.toNat ≤ j → ∀ hj : j < Px.length,
          BigInt.Denotes stL (wsL[j]'(hwsLLen.symm ▸ hj)) (Px.getD j 0)) ∧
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
      fun _ hj _ => absurd hj (Nat.not_lt_zero _),
      fun j _ hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        exact BigIntListDenotes.getElem hdenR j (hhsRLen.symm ▸ hj) hj,
      fperm% hflatR⟩
  rintro ⟨stL, wsL, hwsLLen, hwfL, hExtL, hiLe, hPref, hSuf, hmL⟩
  fbranch hiLt hiGe; rotate_left
  · have hiEq : iL.toNat = Px.length := Nat.le_antisymm hiLe (hPxLenNat ▸ hiGe)
    have hdenPr : BigIntListDenotes stL wsL Pr :=
      BigIntListDenotes.of_getElem (hwsLLen.trans hPrLen.symm) fun j hj _ => by
        have hjP : j < Px.length := hwsLLen ▸ hj
        rw [hPrGet j hjP]; exact hPref j (hiEq.symm ▸ hjP) hjP
    have hpackPr := q_fmpzPolyAtCap_withDom_pack (P := Pr) (hs := wsL) (tail := tailR)
      (alloc := alloc1) hPrNorm (hwsLLen.trans hPrLen.symm)
      (by rw [hwsLLen]; exact hleR) hltR hdenPr hdPR1Eq
      (by rw [hPrLen]; fperm hmL :
        (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 Pr.length) ⋆
          cell64 (resPtr + 16#64) (BitVec.ofNat 64 alloc1) ⋆ array64 cRes (wsL ++ tailR) ⋆ _) mL)
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hpackPr)) ?_
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hpackPr)) ?_
    fsteps_straight; dsimp only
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
      Prod.ext (qu_creal_neg_neg zx.1) (qu_creal_neg_neg zx.2)
    exact q_unary_exact_acb_finish (fZ := fun z => (-z.1, -z.2))
      (fV := fun v => (Spec.ArbVal.neg v.1, Spec.ArbVal.neg v.2))
      hCallNeg hc0 hs0 hfit hwfL hExtL hwfAr1 hExtAr1 hCons1
      hPrNe ((hPrRootIff (-zx.1, -zx.2)).mpr (by rw [hnnZx]; exact hPxEv))
      (q_acbVal_neg_contains_iff.mpr
        (by have h1 : (- -zx.1, - -zx.2) = zx := hnnZx; rw [h1]; exact hConX))
      (fun w hw hwr => by
        have hnw := hUniqX (-w.1, -w.2) (q_acbVal_neg_contains_iff.mp hw) ((hPrRootIff w).mp hwr)
        have h1 := congrArg Prod.fst hnw; have h2 := congrArg Prod.snd hnw
        exact Prod.ext (qu_creal_neg_inj (h1.trans (qu_creal_neg_neg _).symm))
          (qu_creal_neg_inj (h2.trans (qu_creal_neg_neg _).symm)))
      hPxNe hPxEv hConX hUniqX hdX (fperm% hpackPr) hQ
  have hiLtN : iL.toNat < Px.length := by rw [hPxLenNat] at hiLt; exact hiLt
  have hparBv : ((BitVec.ofNat 64 Px.length - 1#64 - iL) &&& 1#64).toNat =
      (degNat - iL.toNat) % 2 := by
    have hsub : (BitVec.ofNat 64 Px.length - 1#64 - iL).toNat = degNat - iL.toNat := by
      rw [BitVec.toNat_sub_of_le
        (by rw [BitVec.le_def, hdegBv]; exact Nat.le_sub_one_of_lt hiLtN), hdegBv]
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
      have hi1Nat := qu_add1_lt58 hiLe hPx58
      fsteps_straight
      refine hBack (iL + 1#64) mStep (hi1Nat ▸ qu_nat_sub_succ_lt hiLtN)
        ⟨stS, wsL.set iL.toNat wNew, by simp [hwsLLen], hwfS,
          PoolState.Extends.trans hExtL hExtLS, hi1Nat ▸ hiLtN,
          fun j hj hjP => ?_, fun j hjLo hjHi => ?_, hmStep⟩
      · rw [hi1Nat] at hj
        by_cases hji : j = iL.toNat
        · subst hji; simp only [List.getElem_set_self]; exact hwNewD
        · rw [List.getElem_set_ne (Ne.symm hji)]
          exact BigInt.Denotes.mono hExtLS (hPref j (qu_nat_lt_of_lt_succ_ne hj hji) hjP)
      · rw [hi1Nat] at hjLo; rw [List.getElem_set_ne (Nat.ne_of_lt hjLo)]
        exact BigInt.Denotes.mono hExtLS (hSuf j (Nat.le_of_lt hjLo) hjHi))
    (fun _ hStep => ?_)
  fbranch hodd heven; rotate_left
  · have hevN : (degNat - iL.toNat) % 2 ≠ 1 := by
      rw [← hparBv, show (BitVec.ofNat 64 Px.length - 1#64 - iL &&& 1#64) = 0#64 from heven]
      decide
    have hprEq : prCoeff iL.toNat = Px.getD iL.toNat 0 := by
      dsimp only [prCoeff]; simp only [hevN, ↓reduceIte]
    have hiWs : iL.toNat < wsL.length := hwsLLen.symm ▸ hiLtN
    fsteps_straight; exact hStep mL ⟨stL, wsL[iL.toNat]'hiWs, hwfL,
      PoolState.Extends.refl stL, by rw [hprEq]; exact hSuf iL.toNat (Nat.le_refl _) hiLtN,
      by rw [List.set_getElem_self hiWs]; exact hmL⟩
  have hoddN : (degNat - iL.toNat) % 2 = 1 := by
    have hnz : (degNat - iL.toNat) % 2 ≠ 0 :=
      fun h0 => hodd (BitVec.eq_of_toNat_eq (hparBv.trans h0))
    have hlt2 := Nat.mod_lt (degNat - iL.toNat) (by decide : 0 < 2)
    exact Nat.le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.pos_of_ne_zero hnz)
  have hiWs : iL.toNat < wsL.length := hwsLLen.symm ▸ hiLtN
  have hiApp : iL.toNat < (wsL ++ tailR).length :=
    List.length_append ▸ Nat.lt_of_lt_of_le hiWs (Nat.le_add_right _ _)
  have hldC : loadVal mL i64 resPtr = some cRes := loadVal_cell64 (fperm% hmL)
  have hmul8 : iL * (8 : BitVec 64) = BitVec.ofNat 64 (8 * iL.toNat) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm])
  have hldW : loadVal mL i64 (cRes + iL * 8#64) = some (wsL[iL.toNat]'hiWs) := by
    have h0 := loadVal_array64 (i := iL.toNat) hiApp
      (fperm% hmL : (array64 cRes (wsL ++ tailR) ⋆ _) mL)
    rw [List.getElem_append_left hiWs] at h0
    rw [show (8#64 : BitVec 64) = (8 : BitVec 64) from rfl, hmul8]; exact h0
  fsteps_straight; refine wp_ld hldC ?_; fsteps_straight; refine wp_ld hldW ?_
  fbranch hwNz hw0; rotate_left
  · have hwZ : Px.getD iL.toNat 0 = 0 :=
      (BigInt.Denotes.eq_one_iff (hSuf iL.toNat (Nat.le_refl _) hiLtN)).mp hw0
    have hpr0 : prCoeff iL.toNat = 0 := by dsimp only [prCoeff]; rw [hwZ, Int.neg_zero, ite_self]
    exact hStep mL ⟨stL, wsL[iL.toNat]'hiWs, hwfL, PoolState.Extends.refl stL,
      by rw [hpr0, ← hwZ]; exact hSuf iL.toNat (Nat.le_refl _) hiLtN,
      by rw [List.set_getElem_self hiWs]; exact hmL⟩
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmL)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hmL)) ?_; fsteps_straight; refine wp_ld hldC ?_
  fsteps_straight; refine wp_ld hldW ?_
  refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, Px.getD iL.toNat 0, _, hwfL, hSuf iL.toNat (Nat.le_refl _) hiLtN,
    fperm% hmL, fun nc st1 mN hwf1 hExtL1 hncRes hmN => ?_⟩
  dsimp only
  have hRest1 := sep_mono (P' := FmpzPolyUnaryCapRest st1 resPtr xPtr Px allocX dPX)
    (fun _ h => FmpzPolyUnaryCapRest.monoQ hExtL1 h)
    (fperm% hmN : (FmpzPolyUnaryCapRest stL resPtr xPtr Px allocX dPX ⋆ _) mN)
  have hAcb1 := q_unary_acb_ite_mono hExtL1 (fperm% hRest1 :
    ((if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ _) mN)
  fbranch hnc0 hncNz
  · fsteps_straight
    have hPslot := q_fmpzPoly_raw_to_slotCap (m := mN) (ws := wsL ++ tailR)
      (len := Px.length) (alloc := alloc1)
      (by rw [List.length_append, hwsLLen]; exact hleR)
      (hleR ▸ Nat.le_add_right _ _) hltR hdPR1Eq (fperm% hAcb1)
    have hFail := q_unary_poly_set_fail (m1 := mN) hc0 hs0 hfit hPxNe hPxEv hConX hUniqX hdX
      (by unfold FmpzPolyUnaryCapFail; fperm hPslot)
    exact (hQ 0#64 st1 ar1 (fun j => dPR1 j ∨ dER j) mN (Or.inl rfl) hwf1
      (PoolState.Extends.trans hExtL hExtL1) hwfAr1 hExtAr1 hCons1).2 rfl hFail
  have hncD : BigInt.Denotes st1 nc (prCoeff iL.toNat) := by
    dsimp only [prCoeff]; simp only [hoddN, ↓reduceIte]; exact hncRes.resolve_left hncNz
  obtain ⟨hokS, msN⟩ := store_array64 (i := iL.toNat) nc hiApp
    (fperm% hAcb1 : (array64 cRes (wsL ++ tailR) ⋆ _) mN)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hAcb1)) ?_; fsteps_straight
  refine wp_st (by rw [hmul8]; exact hokS) ?_
  rw [List.set_append_left (h := hiWs)] at msN
  exact hStep _ ⟨st1, nc, hwf1, hExtL1, hncD, by rw [hmul8]; fperm msN⟩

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
    (fperm% hm : (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_poly (fperm% hmSp)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arena (fperm% hmSp)) ?_
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (fperm% hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hPolySet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, Px, allocR, allocX, dPR, dPX, _, hwfSt, hwfAr, fperm% hctxU,
    fun rcS ar1 alloc1 dPR1 m1 _ hwfAr1 hExtAr1 hConsP1 _ =>
      ⟨fun h1S hm1 => ?_, fun h0S hm1 => ?_⟩⟩
  rotate_left
  · subst h0S; fguard; fsteps_straight
    have hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k) :=
      ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
        (q_conserves_or_right hConsP1)
    exact (hQ 0#64 st ar1 (fun k => dPR1 k ∨ dER k) m1 (Or.inl rfl) hwfSt
      (PoolState.Extends.refl st) hwfAr1 hExtAr1 hCons1).2 rfl
      (q_unary_poly_set_fail hc0 hs0 hfit hPxNe hPxEv hConX hUniqX hdX (fperm% hm1))
  subst h1S; fguard
  have hCons1 : ar.Conserves ar1 dRes (fun k => dPR1 k ∨ dER k) :=
    ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsP1)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm1)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm1)) ?_
  fsteps_straight; dsimp only
  have hConjRoot : ∀ w : CComplex, evalZPolyC Px w = (0, 0) ↔ evalZPolyC Px (w.1, -w.2) = (0, 0) :=
    fun w => by
      rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex]
      refine ⟨fun h => qqbar_conj_poly h, fun h => ?_⟩
      have h2 := qqbar_conj_poly h
      rwa [show CComplex.cConj (w.1, -w.2) = w from
        Prod.ext rfl (qu_creal_neg_neg w.2)] at h2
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
    (q_acbVal_conj_contains_iff.mpr (by simpa [qu_creal_neg_neg zx.2] using hConX))
    (fun w hw hwr => by
      have hcw := hUniqX (w.1, -w.2) (q_acbVal_conj_contains_iff.mp hw) ((hConjRoot w).mp hwr)
      have h1 := congrArg Prod.fst hcw; have h2 := congrArg Prod.snd hcw
      exact Prod.ext h1 (qu_creal_neg_inj (h2.trans (qu_creal_neg_neg _).symm)))
    hPxNe hPxEv hConX hUniqX hdX (fperm% hm1) hQ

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
    have hPpos : 1 ≤ Px.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hshiftLt
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hPpos (by decide)))]
    dsimp only [Option.getD]; congr 1
    rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_sub_assoc (Nat.add_comm 1 i ▸ hi),
      Nat.add_sub_cancel' (Nat.le_of_lt hshiftLt)]
  have hDropNe : Px.drop shift ≠ [] := fun h0 => by
    have := congrArg List.length h0; rw [List.length_drop, List.length_nil] at this
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt hshiftLt) this
  have hPxDecomp : Px = List.replicate shift 0 ++ Px.drop shift := by
    apply List.ext_getElem (by
      rw [List.length_append, List.length_replicate, List.length_drop,
        Nat.add_sub_cancel' (Nat.le_of_lt hshiftLt)])
    intro j hj1 _
    by_cases hjs : j < shift
    · rw [List.getElem_append_left (by simp; exact hjs), List.getElem_replicate]
      have h0 := hzeroPref j hjs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1] at h0; exact h0
    · have hge : (List.replicate shift (0 : Int)).length ≤ j :=
        (List.length_replicate ..).symm ▸ Nat.not_lt.mp hjs
      rw [List.getElem_append_right hge, List.getElem_drop]
      congr 1; rw [List.length_replicate, Nat.add_sub_cancel' (Nat.not_lt.mp hjs)]
  have hEvalRep : ∀ (n : Nat) (Q : FmpzPoly),
      evalZPolyComplex (List.replicate n 0 ++ Q) zx = zx ^ n * evalZPolyComplex Q zx := by
    intro n Q; induction n with
    | zero => exact (qu_cc_one_mul _).symm
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      change (0 : CComplex) + zx * evalZPolyComplex (List.replicate k 0 ++ Q) zx =
        (zx * zx ^ k) * evalZPolyComplex Q zx
      rw [ih, qu_cc_zero_add, qu_cc_mul_assoc]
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
    have hPos : 0 < Px.length - shift := Nat.sub_pos_of_lt hshiftLt
    rw [hR0Len, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hR0Len.symm ▸ Nat.sub_lt hPos (by decide))]
    dsimp only [Option.getD, R0]; simp only [List.getElem_ofFn]
    have heq : Px.length - 1 - (Px.length - shift - 1) = shift := by
      rw [Nat.sub_right_comm Px.length shift 1, Nat.sub_sub_self (Nat.le_sub_one_of_lt hshiftLt)]
    rwa [heq]
  have hR0Ne : R0 ≠ [] := fun h0 => by
    have := congrArg List.length h0; simp [R0] at this
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt hshiftLt) this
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
    (fperm% hm)
  exact ⟨stF, ar0, fun k => dPR k ∨ dER k, Or.inl rfl, hwfF, hExtF, hwfAr,
    ArenaState.Extends.refl ar0,
    ArenaState.Conserves.congr (fun k => (hdRes k).symm) (fun _ => Iff.rfl)
      (ArenaState.Conserves.refl ar0 (fun k => dPR k ∨ dER k)),
    fun h => absurd h (by decide), fun _ => fperm% hF⟩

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
  have hctxF := hm
  fsep_apply [qqbarCtxPtrs_of_arbCtx] at hctxF
  obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) (m := m) hwfArF hExtArF.1
    hExtArF.2.1 hExtArF.2.2.1 hcov (fperm% hctxF)
  refine ⟨hokRel, ?_⟩
  generalize hmR : storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mR at hmRel ⊢
  have hArbR := qqbarCtxPtrs_to_arbCtx (fperm% hmRel :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
      (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ _) mR)
  have hSlotE := q_unary_acb_to_slot (fperm% hArbR :
    ((if resPtr = xPtr then WithDom (AcbAt stF (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stF (xPtr + 24#64) encX) dEX) ⋆ _) mR)
  exact q_unary_ok_fail_of_parts hwfF hExt0F hwfAr hPxNe hPxEv hConX hUniqX hdRes hdX
    (fperm% hSlotE)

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
  have hZ1S := q_acbAt_to_slot_sep (fperm% hm : (AcbAt stL (zxPtr + 80#64) vRes ⋆ _) m)
  have hreg := q_rejoin_acb3 (p := zxPtr) (m := m) (fperm% hZ1S)
  rw [hzxEq] at hreg
  have hArb := qqbarCtxPtrs_to_arbCtx (fperm% hreg :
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
    · subst heq; simp only [↓reduceIte] at hArb ⊢; fperm hArb
    · simp only [heq, ↓reduceIte] at hArb ⊢
      have hx := qqbarIsoAt_withDom_pack hPxNe hPxEv hConX hUniqX (fperm% hArb :
        (WithDom (FmpzPolyAtCap stL xPtr Px allocX) dPX ⋆
          WithDom (AcbAt stL (xPtr + 24#64) encX) dEX ⋆ _) m)
      have hx' := q_withDom_congr (fun j => (hdX heq j).symm) hx
      fperm hx'
  have hConsRes : ar.Conserves arOut dRes (fun j => dPR' j ∨ dER j) :=
    ArenaState.Conserves.congr (fun j => (hdRes j).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsO)
  exact ⟨stL, arOut, fun j => dPR' j ∨ dER j, Or.inr rfl, hwfL, hExt0L, hwfO, hExtO, hConsRes,
    fun _ => ⟨Pr, vRes, allocR', dPR', dER, dPX, dEX,
      hPrNe, hPrEv, hConR, hUniqR, fun _ => Iff.rfl, hdX, fperm% hRest⟩,
    fun h => absurd h (by decide)⟩

theorem q_memDom_false_intro {P : Mem 64 → Prop} {m : Mem 64} (hm : P m) :
    (MemDom (fun _ => False) ⋆ P) m := by
  rw [memDom_empty]; fperm hm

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
  have hmArb := qqbarCtxPtrs_to_arbCtx (fperm% hmR :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆ _) mR0)
  obtain ⟨hdER, hmFlat⟩ := q_withDom_acbAt_dom (fperm% hmArb :
    (WithDom (AcbAt stF (resPtr + 24#64) encF) dER ⋆ _) mR0)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, stF, Pr, allocR', dPR', encF, zr, _,
    hwfF, hPrNe, hPrEv, hConF, hUniqF, fperm% hmFlat,
    fun rcR stR encR mR _ hwfR hExtFR => ⟨fun h1R hConR hUniqR hmR' => ?_, fun h0R hmR' => ?_⟩⟩
  · subst h1R
    fsep_apply [qqbarCtxPtrs_of_arbCtx, QqbarUnaryDomRest.mono hExtFR] at hmR'
    have hE' := q_acbAt_to_withDom hdER (fperm% hmR' :
      (AcbAt stR (resPtr + 24#64) encR ⋆ _) mR)
    have hiso := q_withDom_congr (fun j => (hdResF j).symm)
      (qqbarIsoAt_withDom_pack hPrNe hPrEv hConR hUniqR (fperm% hE' :
        (WithDom (FmpzPolyAtCap stR resPtr Pr allocR') dPR' ⋆
          WithDom (AcbAt stR (resPtr + 24#64) encR) dER ⋆ _) mR))
    exact hK 1#64 mR ((hQ 1#64 stR arF dResF mR (Or.inr rfl) hwfR
      (PoolState.Extends.trans hExt0F hExtFR) hwfArF hExtArF hConsF).1 rfl Pr
      (by unfold QqbarUnaryDomPost; fperm hiso))
  · subst h0R
    fsep_apply [qqbarCtxPtrs_of_arbCtx, QqbarUnaryDomRest.mono hExtFR] at hmR'
    have hE' := q_acbSlot_to_withDom hdER (fperm% hmR' :
      (AcbSlot (resPtr + 24#64) ⋆ _) mR)
    have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr allocR')
      (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
      (fperm% hE' : (WithDom (FmpzPolyAtCap stR resPtr Pr allocR') dPR' ⋆ _) mR)
    have hQslot := q_withDom_congr (fun j => (hdResF j).symm)
      (qqbarSlot_withDom_pack (fperm% hPslot :
        (WithDom (FmpzPolySlotCap resPtr allocR') dPR' ⋆
          WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) mR))
    exact hK 0#64 mR ((hQ 0#64 stR arF dResF mR (Or.inl rfl) hwfR
      (PoolState.Extends.trans hExt0F hExtFR) hwfArF hExtArF hConsF).2 rfl
      (by unfold QqbarUnaryDomFail; fperm hQslot))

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
    (qqbarIsoAt_withDom_pack hPrNe hPrEv hConF hUniqF (fperm% hmR :
      (WithDom (FmpzPolyAtCap stF resPtr Pr allocR') dPR' ⋆
        WithDom (AcbAt stF (resPtr + 24#64) encF) dER ⋆ _) mR0))
  refine wp_call_spec hSimp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, stF, arF, Pr, zr, dResF,
    QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ R, hwfF, hwfArF, fperm% hiso,
    fun rcS stS arS dResS mS _ hwfS hExtFS hwfArS hExtArS hConsS =>
      ⟨fun h1S PrS hmS => ?_, fun h0S hmS => ?_⟩⟩
  · subst h1S
    have hRestS := sep_mono (P' := QqbarUnaryDomRest stS resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFS h)
      (fperm% hmS : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mS)
    exact hK 1#64 mS ((hQ 1#64 stS arS dResS mS (Or.inr rfl) hwfS
      (PoolState.Extends.trans hExt0F hExtFS) hwfArS
      (ArenaState.Extends.trans hExtArF hExtArS)
      (ArenaState.Conserves.trans hExtArF hExtArS hwfArS hConsF hConsS)).1 rfl PrS
      (by unfold QqbarUnaryDomPost; fperm hRestS))
  · subst h0S
    have hRestS := sep_mono (P' := QqbarUnaryDomRest stS resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExtFS h)
      (fperm% hmS : (QqbarUnaryDomRest stF resPtr xPtr Px zx dX ⋆ _) mS)
    exact hK 0#64 mS ((hQ 0#64 stS arS dResS mS (Or.inl rfl) hwfS
      (PoolState.Extends.trans hExt0F hExtFS) hwfArS
      (ArenaState.Extends.trans hExtArF hExtArS)
      (ArenaState.Conserves.trans hExtArF hExtArS hwfArS hConsF hConsS)).2 rfl
      (by unfold QqbarUnaryDomFail; fperm hRestS))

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
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (fperm% hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec (hOp.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, vz, R, hwf, hc, hs, hfit,
    by rw [hse8]; fperm hAcb,
    fun rc st' vRes m' h01 hwf' hExt => ⟨fun h1 hv hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; rw [hse8] at hm'
    have hArb' := acbCtxPtrs_to_arbCtx hc hs hfit (fperm% hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vRes m' h01 hwf' hExt).1 rfl hv (fperm% hArb')
  · subst h0; rw [hse8] at hm'
    have hArb' := acbCtxPtrs_to_arbCtx hc hs hfit (fperm% hm' :
      (AcbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vRes m' h01 hwf' hExt).2 rfl (fperm% hArb')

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
    by rw [hse1, hse2]; fperm hm,
    fun rc st' vD m' h01 hwf' hExt => ⟨fun h1 hv hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1; rw [hse1, hse2] at hm'
    exact (hK 1#64 st' vD m' h01 hwf' hExt).1 rfl hv (fperm% hm')
  · subst h0; rw [hse1, hse2] at hm'
    exact (hK 0#64 st' vD m' h01 hwf' hExt).2 rfl (fperm% hm')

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
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (fperm% hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, v, _, hwf, fperm% hAcb, fun rcZ _ hZ0 => ?_⟩
  have hArb := acbCtxPtrs_to_arbCtx hc hs hfit (by unfold AcbCtxPtrs; fperm hAcb :
    (AcbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  exact hK rcZ hZ0 (fperm% hArb)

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
    rw [List.append_nil]; fperm hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨m1, m2, hu, hd,
    ⟨⟨cRev, wsL, [], hwsLen.trans hR0Len.symm, by simp [hwsLen], hlt, hden, hm1⟩, ?_⟩, hm2⟩
  obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp (fperm% hm1 :
    ((cell64 revPtr cRev ⋆ cell64 (revPtr + 8#64) (BitVec.ofNat 64 R0.length) ⋆
      cell64 (revPtr + 16#64) (BitVec.ofNat 64 rlenNat)) ⋆ array64 cRev (wsL ++ [])) m1)
  have hHreg : region revPtr 24 mH := by
    have h3 : array64 revPtr [cRev, BitVec.ofNat 64 R0.length, BitVec.ofNat 64 rlenNat] mH := by
      simp only [array64]; fperm! hH
    simpa using array64_to_region (by simp) h3
  have h8le : 8 * rlenNat ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hlt (by decide)) (by decide))
  have hAreg : region cRev (8 * rlenNat) mArr := by
    have := array64_to_region (by simp [hwsLen]; exact h8le) hArr
    simpa [hwsLen] using this
  intro j; rw [hdRevDom j, union_eq, mem_union_iff,
    region_to_memDom (by decide) hHreg j, region_to_memDom h8le hAreg j]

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
  fsep_apply [q_fmpzPolyUnaryCapPre_mono hExt, q_unary_acb_ite_mono hExt,
    q_fmpzPolyAtCap_withDom_mono hExt] at hm
  fperm hm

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
  fsep_apply [q_unary_acb_ite_mono hExt, q_fmpzPolyAtCap_withDom_mono hExt] at hm
  fperm hm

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
  have hS := q_fmpzPolyUnaryCapPre_to_slot (fperm% hm :
    (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  have hE := q_unary_acb_to_slot (fperm% hS :
    ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) m)
  exact q_unary_ok_fail_of_parts hwfSt (PoolState.Extends.refl st) hwfAr
    hPxNe hPxEv hConX hUniqX hdRes hdX (by unfold FmpzPolyUnaryCapFail; fperm hE)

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
  have hZ0 := q_acbAt_to_slot_sep (fperm% hm : (AcbAt st zxPtr encX ⋆ _) m)
  have hreg := q_rejoin_acb3 (p := zxPtr) (m := m) (fperm% hZ0); rw [hzxEq] at hreg
  have hD := sep_mono (P' := MemDom dRev) hDom (fperm% hreg : (PRev ⋆ _) m)
  have hS := q_fmpzPolyUnaryCapPre_to_slot (fperm% hD :
    (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  exact q_unary_release_frame_fail (m := m) (zr := zr)
    hwfSt (PoolState.Extends.refl st) hwfAr hwfAr1 hExtAr1 hcov
    hPxNe hPxEv hConX hUniqX hdRes hdX (by unfold FmpzPolyUnaryCapFail; fperm hS)

theorem q_unary_cert0_release_pack {st : PoolState}
    {zxPtr s0 resPtr xPtr tmpPtr : BitVec 64} {allocR allocX allocT : Nat}
    {Px P : FmpzPoly} {dPR dPX dT : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hzxEq : zxPtr = s0)
    (hm : (AcbSlot zxPtr ⋆ AcbSlot (zxPtr + 80#64) ⋆ AcbSlot (zxPtr + 160#64) ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ R) m) :
    (region s0 240 ⋆ MemDom dT ⋆
      FmpzPolyUnaryCapFail st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m := by
  have hreg := q_rejoin_acb3 (p := zxPtr) (m := m) (fperm% hm); rw [hzxEq] at hreg
  have hD := sep_mono (P' := MemDom dT) (fun _ h => h.2)
    (fperm% hreg : (WithDom (FmpzPolyAtCap st tmpPtr P allocT) dT ⋆ _) m)
  have hS := q_fmpzPolyUnaryCapPre_to_slot (fperm% hD :
    (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) m)
  unfold FmpzPolyUnaryCapFail; fperm hS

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
  have hZ1 := q_acbAt_to_slot_sep (fperm% hm : (AcbAt st (zxPtr + 80#64) v ⋆ _) m)
  have hreg := q_rejoin_acb3 (p := zxPtr) (m := m) (fperm% hZ1); rw [hzxEq] at hreg
  have hArb := qqbarCtxPtrs_to_arbCtx (fperm% hreg :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired
      (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) m)
  have hEmp := q_memDom_false_intro hArb; fperm hEmp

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
  have hZ1 := q_acbAt_to_slot_sep (fperm% hm : (AcbAt stD (zxPtr + 80#64) vOp ⋆ _) m)
  have hZx := sep_mono (P' := AcbAt stD zxPtr encL) (fun _ h => q_acbAt_mono hExtID h)
    (fperm% hZ1 : (AcbAt stI zxPtr encL ⋆ _) m)
  have hP := q_fmpzPolyUnaryCapPre_mono (m := m) hExtLD (fperm% hZx)
  have hA := q_unary_acb_ite_mono hExtLD (fperm% hP :
    ((if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ _) m)
  fperm hA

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
  obtain ⟨hc240, hs240, hfit240, hAcb⟩ := arbCtxPtrs_to_acbCtx (fperm% hm :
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
    fperm hAcb
  have hNo : (zPolyNormalise R0).length ≤ rlenNat :=
    Nat.le_trans (zPolyNormalise_length_le R0) (Nat.le_of_eq hR0Len)
  refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar1, zPolyNormalise R0, rlenNat, rlenNat, dRev, dRev, RfP,
    hwfSt, hwfAr1, hmPoly,
    fun rcP st1 arP allocP dRevP mP h01 hwf1 hExt1 _ _ _ hNoRe =>
      ⟨fun h1P hmP => ?_, fun h0P hmP => ?_⟩⟩
  · subst h1P; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNo
    unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmP
    simp only [↓reduceIte] at hmP; dsimp only [RfP] at hmP
    have hArbP := acbCtxPtrs_to_arbCtx hc240 hs240 hfit240
      (by unfold AcbCtxPtrs; fperm hmP :
        (AcbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mP)
    have hP1 := q_fmpzPolyUnaryCapPre_mono (m := mP) hExt1 (fperm% hArbP)
    have hAcb1 := q_unary_acb_ite_mono hExt1 (fperm% hP1 :
      ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) mP)
    have hZx1 := sep_mono (P' := AcbAt st1 zxPtr encX) (fun _ h => q_acbAt_mono hExt1 h)
      (fperm% hAcb1 : (AcbAt st zxPtr encX ⋆ _) mP)
    exact (hK 1#64 st1 mP h01 hwf1 hExt1).1 rfl (fperm% hZx1)
  · subst h0P; obtain ⟨hArE, hDE, hAlE⟩ := hNoRe hNo
    subst hArE; rw [hDE, hAlE] at hmP
    unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmP
    simp only [↓reduceIte] at hmP; dsimp only [RfP] at hmP
    have hArbP := acbCtxPtrs_to_arbCtx hc240 hs240 hfit240
      (by unfold AcbCtxPtrs; fperm hmP :
        (AcbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mP)
    have hP1 := q_fmpzPolyUnaryCapPre_mono (m := mP) hExt1 (fperm% hArbP)
    have hAcb1 := q_unary_acb_ite_mono hExt1 (fperm% hP1 :
      ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) mP)
    have hZ0S := q_acbAt_to_slot_sep (fperm% hAcb1 : (AcbAt st zxPtr encX ⋆ _) mP)
    have hregP := q_rejoin_acb3 (p := zxPtr) (m := mP) (fperm% hZ0S)
    rw [hzxEq] at hregP
    have hD := sep_mono (P' := MemDom dRev) (fun _ h => h.2)
      (fperm% hregP : (WithDom (FmpzPolySlotCap revPtr rlenNat) dRev ⋆ _) mP)
    have hSlotP := q_fmpzPolyUnaryCapPre_to_slot (fperm% hD :
      (FmpzPolyUnaryCapPre st1 resPtr xPtr Px allocR allocX dPR dPX ⋆ _) mP)
    exact (hK 0#64 st1 mP h01 hwf1 hExt1).2 rfl
      (q_unary_release_frame_fail (m := mP) (zr := caComplexInv zx) hwf1 hExt1 hwfAr hwfAr1
        hExtAr1 hcovRev hPxNe hPxEv hConX hUniqX hdRes hdX
        (by unfold FmpzPolyUnaryCapFail; fperm hSlotP))

theorem q_poly_coeff_load {st : PoolState} {xPtr idx : BitVec 64} {Px : FmpzPoly}
    {m : Mem 64} (hr : FmpzPolyReads st m xPtr Px) (hLt : idx.toNat < Px.length) :
    ∃ cX w : BitVec 64, loadVal m i64 xPtr = some cX ∧
      loadVal m i64 (cX + idx * 8#64) = some w ∧
      BigInt.Denotes st w (Px.getD idx.toNat 0) := by
  obtain ⟨cX, hs, _, _, hlen, _, _, hden, hldC, _, _, hldArr⟩ := hr
  have hHs : idx.toNat < hs.length := hlen.symm ▸ hLt
  refine ⟨cX, hs[idx.toNat]'hHs, hldC, ?_, ?_⟩
  · rw [show (8#64 : BitVec 64) = (8 : BitVec 64) from rfl, q_bv64_mul8]
    exact hldArr idx.toNat hHs
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]
    exact BigIntListDenotes.getElem hden idx.toNat hHs hLt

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
    hmSp⟩ := q_qqbarUnaryDom_split (fperm% hm :
      (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  obtain ⟨cX, hsX, allocX', hPxNorm, hhsXLen, hleX, hltX, hdenX, hldCX, hldLenX, _, hldArrX⟩ :=
    q_fmpzPolyUnaryCapPre_x_reads (m := m) (fperm% hmSp)
  have hPxGe2 : 2 ≤ Px.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPx1 : 1 ≤ Px.length := Nat.le_trans (by decide) hPxGe2
  have hPx58 : Px.length < 2 ^ 58 := Nat.lt_of_le_of_lt hleX hltX
  have hPxLenNat : (BitVec.ofNat 64 Px.length).toNat = Px.length := qu_bv64_lt58 hPx58
  obtain ⟨Rx, hmIsoX⟩ := q_qqbarUnaryDom_x_iso (fperm% hm :
    (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIsoX, fun rcZ h01Z hZ1 => ?_⟩; dsimp only
  fbranch hrcNz hrcZ
  · exfalso; exact hzxNe0 (hZ1 (h01Z.resolve_left hrcNz))
  fsteps_straight; refine wp_ld hldLenX ?_
  fbranch hle1 hgt1
  · exfalso; rw [hPxLenNat] at hle1; exact Nat.not_le.mpr hPxGe2 hle1
  obtain ⟨hc0, hs0, hfit, _⟩ := qqbarCtxPtrs_unpack (fperm% hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arb (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_poly (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arena (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_scr (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_cap (fperm% hm)) ?_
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
    have h0 := qqbarCtxPtrs_to_arbCtx (fperm% hmSp :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    dsimp only [Rf0]; fperm h0
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 240) (Nat.zero_le c0) hc0 hs0 hfit
    (by decide) hmArb0 (fun zxPtr u1 mA hu1 hmA hZxOk => ?_)
  let UPost := UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 u1
    st ar Px zx (caComplexInv zx) dRes dX R
  fjoin_vars (inv := fun ok mF => UPost ok mF)
  · rintro ⟨stF, arF, dResF, hok01, hwfF, hExt0F, hwfArF, hExtArF, hConsF, hOk1, hOk0⟩
    rcases hok01 with rfl | rfl
    · have hmF0 := hOk0 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr (m := mF) hu1 hc0 hs0 hfit
        (fperm% hmF0)
      fsteps_straight; refine wp_st hok1 ?_; fsteps_straight; refine wp_st hok2 ?_
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fguard; fsteps_straight
      exact hJ 0#64 mR0 ((hQ 0#64 stF arF dResF mR0 (Or.inl rfl) hwfF hExt0F hwfArF
        hExtArF hConsF).2 rfl (fperm% hmR))
    · obtain ⟨Pr, encF, allocR', dPR', dER', _, _, hPrNe, hPrEv, hConF, hUniqF, hdResF, _,
        hmF1⟩ := hOk1 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr (m := mF) hu1 hc0 hs0 hfit
        (fperm% hmF1)
      fsteps_straight; refine wp_st hok1 ?_; fsteps_straight; refine wp_st hok2 ?_
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fguard; fsteps_straight
      exact q_unary_tail_refine hRefine hwfF hExt0F hwfArF hExtArF hConsF
        hPrNe hPrEv hConF hUniqF hdResF (fperm% hmR)
        (fun rc m' h => by fsteps_straight; exact hJ rc m' h) hQ
  have hTopExit := hJ
  dsimp only [Rf0] at hmA
  fbranch hzxNz hzx0; rotate_left
  · fsteps_straight
    exact hTopExit 0#64 mA (q_unary_zx_null_fail (zr := caComplexInv zx) hwfSt hwfAr
      hPxNe hPxEv hConX hUniqX hdRes hdX (fperm% hmA))
  obtain ⟨hzxEq0, hu1Eq⟩ := hZxOk hzxNz
  have hzxEq : zxPtr = s0 := by
    rw [hzxEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu1Val : u1 = 240 := hu1Eq
  subst hu1Val
  have hmCarve := q_carve_acb3 (p := zxPtr) (m := mA) (by rw [hzxEq]; fperm hmA)
  fsteps_straight
  refine q_unary_acb_set_zx hAcbSet hwfSt (fperm% hmCarve) (fun mB hmB => ?_)
  have hmEnt := arena_enter_frame (fperm% hmB : (FlintArenaAt arenaPtr ar ⋆ _) mB)
  have hldTopB : loadVal mB i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hmEnt; dsimp only [ArenaState.clearRetired] at hmEnt
    exact loadVal_cell64 (fperm% hmEnt)
  have hrdB := q_fmpzPolyUnaryCapPre_x_reads (m := mB) (fperm% hmEnt)
  have ⟨_, _, _, _, _, _, _, _, _, hldLenXB, _, _⟩ := hrdB
  fsteps_straight; refine wp_ld hldTopB ?_; fsteps_straight; refine wp_ld hldLenXB ?_
  fwhile_vars (μ := fun sh => Px.length - sh.toNat)
    (inv := fun sh mS => mB = mS ∧ sh.toNat ≤ Px.length ∧
      ∀ j, j < sh.toNat → Px.getD j 0 = 0)
  rotate_left
  · exact hJ 0#64 mB ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro ⟨rfl, hshLe, hshPref⟩
  refine wp_join0 (fun mAfter => mB = mAfter ∧ sh.toNat < Px.length ∧ Px.getD sh.toNat 0 ≠ 0)
    (fun _ mAfter ⟨hEq, hshLtN, hshNz⟩ => ?_) (fun _ hShiftDone => ?_)
  rotate_left
  · fbranch hshLt hshGe; rotate_left
    · exfalso; have hshEq := Nat.le_antisymm hshLe (hPxLenNat ▸ hshGe)
      exact zPolyIsNormal_last_ne_zero hPxNorm hPxNe
        (hshPref (Px.length - 1) (hshEq.symm ▸ Nat.sub_lt hPx1 (by decide)))
    have hshLtN : sh.toNat < Px.length := by rw [hPxLenNat] at hshLt; exact hshLt
    obtain ⟨cXB, wSh, hldCXB, hldW, hdenSh⟩ := q_poly_coeff_load hrdB hshLtN
    fsteps_straight; refine wp_ld hldCXB ?_; fsteps_straight; refine wp_ld hldW ?_
    fbranch hwEq1 hwNe1
    · have hsh0 : Px.getD sh.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hdenSh).mp hwEq1
      have hsh1 : (sh + 1#64).toNat = sh.toNat + 1 := qu_add1_lt58 hshLe hPx58
      exact hBack (sh + 1#64) mB (hsh1 ▸ qu_nat_sub_succ_lt hshLtN) ⟨rfl, hsh1 ▸ hshLtN,
        fun j hj => by
          rw [hsh1] at hj; by_cases hje : j = sh.toNat
          · subst hje; exact hsh0
          · exact hshPref j (qu_nat_lt_of_lt_succ_ne hj hje)⟩
    · exact hShiftDone mB ⟨rfl, hshLtN, fun h0 => hwNe1 ((BigInt.Denotes.eq_one_iff hdenSh).mpr h0)⟩
  subst hEq
  let rlenNat := Px.length - sh.toNat
  have hrlen58 : rlenNat < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hPx58
  have hrlenBv : (BitVec.ofNat 64 Px.length - sh).toNat = rlenNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPxLenNat]; exact Nat.le_of_lt hshLtN),
      hPxLenNat]
  fsteps_straight
  refine q_unary_alloc_zp_step hAllocZp (ArenaState.Wf.clearRetired hwfAr)
    (by dsimp only [Arg.val]; rw [hrlenBv]; exact Nat.lt_trans hrlen58 (by decide))
    (fperm% hmEnt)
    (fun revPtr ar1 dRev PRev mC hwfAr1 hExtAr1 hConsRev hRevNz hRevDom hmC => ?_)
  have hcovRev : ∀ j, (dRev j ∨ ar1.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) j := fun j => by
    simpa [ArenaState.Delta, ArenaState.clearRetired] using hConsRev j
  fjoin_vars (inv := fun okR mR => UPost okR mR)
  · intro hR; fsteps_straight; exact hTopExit okR mR hR
  have hRevExit := hJ
  fbranch hrevNz hrev0; rotate_left
  · obtain ⟨hokRel, hFailR⟩ := q_unary_alloc_null_release (m := mC) (zr := caComplexInv zx)
      hwfSt hwfAr hwfAr1 hExtAr1 hcovRev hzxEq hRevDom hPxNe hPxEv hConX hUniqX hdRes hdX
      (fperm% hmC)
    fsteps_straight; refine wp_st hokRel ?_; fsteps_straight; exact hRevExit 0#64 _ hFailR
  obtain ⟨wsRev0, hwsRev0Len0, rfl⟩ := hRevNz hrevNz
  have hwsRev0Len : wsRev0.length = rlenNat := by
    have hrnz : rlenNat ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hshLtN)
    simp only [Arg.val, hrlenBv, hrnz, ↓reduceIte] at hwsRev0Len0; exact hwsRev0Len0
  obtain ⟨cRev, _, hwsRev0Lt, hdRevDom0, hflatRev⟩ := q_fmpzPolyBufAt_withDom_unpack
    (fperm% hmC : (WithDom (FmpzPolyBufAt revPtr 0 wsRev0) dRev ⋆ _) mC)
  have hdRevDom : ∀ j, dRev j ↔ inRange revPtr 24 j ∨ inRange cRev (8 * rlenNat) j := by
    intro j; rw [hdRevDom0 j, hwsRev0Len]
  let R0 : FmpzPoly := List.ofFn fun i : Fin rlenNat => Px.getD (Px.length - 1 - i.val) 0
  have hR0Len : R0.length = rlenNat := by simp [R0]
  have hR0Get : ∀ (i : Nat) (hi : i < rlenNat),
      R0[i]'(by rw [hR0Len]; exact hi) = Px.getD (Px.length - 1 - i) 0 := fun i hi => by simp [R0]
  fsteps_straight
  fwhile_vars (μ := fun i => rlenNat - i.toNat)
    (inv := fun iL mL => ∃ (wsL : List (BitVec 64)) (hwsLen : wsL.length = rlenNat),
      iL.toNat ≤ rlenNat ∧
      (∀ j, j < iL.toNat → ∀ hj : j < rlenNat,
        BigInt.Denotes st (wsL[j]'(hwsLen.symm ▸ hj)) (Px.getD (Px.length - 1 - j) 0)) ∧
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
      fun _ h _ => absurd h (Nat.not_lt_zero _),
      by rw [hwsRev0Len] at hflatRev; fperm hflatRev⟩
  rintro ⟨wsL, hwsLen, hiLe, hPref, hmL⟩
  fbranch hiLt hiGe
  · have hiLtN : iL.toNat < rlenNat := by rw [hrlenBv] at hiLt; exact hiLt
    have hsrcBv : (BitVec.ofNat 64 Px.length - 1#64 - iL).toNat = Px.length - 1 - iL.toNat := by
      have h1 : (BitVec.ofNat 64 Px.length - 1#64).toNat = Px.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPxLenNat]; exact hPx1), hPxLenNat]; rfl
      have hiLeP1 : iL.toNat ≤ Px.length - 1 :=
        Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le hiLtN (Nat.sub_le _ _))
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; exact hiLeP1), h1]
    obtain ⟨cXL, wSrc, hldCXL, hldSrc, hdenSrc⟩ := q_poly_coeff_load
      (q_fmpzPolyUnaryCapPre_x_reads (m := mL) (fperm% hmL))
      (hsrcBv.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hPx1 (by decide)))
    rw [hsrcBv] at hdenSrc
    obtain ⟨hokS, msL⟩ := store_array64 (i := iL.toNat) wSrc (hwsLen.symm ▸ hiLtN)
      (fperm% hmL : (array64 cRev wsL ⋆ _) mL)
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmL)) ?_; fsteps_straight
    refine wp_ld hldCXL ?_; fsteps_straight; refine wp_ld hldSrc ?_; fsteps_straight
    refine wp_st (by rw [q_bv64_mul8]; exact hokS) ?_; fsteps_straight
    have hi1 := qu_add1_lt58 hiLe hrlen58
    exact hBack (iL + 1#64) _ (hi1 ▸ qu_nat_sub_succ_lt hiLtN) ⟨wsL.set iL.toNat wSrc,
      by simp [hwsLen], hi1 ▸ hiLtN, fun j hj hjR => by
        rw [hi1] at hj; by_cases hje : j = iL.toNat
        · subst hje; simp only [List.getElem_set_self]; exact hdenSrc
        · rw [List.getElem_set_ne (Ne.symm hje)]
          exact hPref j (qu_nat_lt_of_lt_succ_ne hj hje) hjR,
      by rw [q_bv64_mul8]; fperm msL⟩
  have hiEq : iL.toNat = rlenNat := Nat.le_antisymm hiLe (hrlenBv ▸ hiGe)
  obtain ⟨hokLen, msLen⟩ := store_cell64 (BitVec.ofNat 64 Px.length - sh)
    (fperm% hmL : (cell64 (revPtr + 8#64) 0#64 ⋆ _) mL)
  fsteps_straight; refine wp_st hokLen ?_
  generalize hmN0 : storeMem mL i64 (revPtr + 8#64)
      (BitVec.ofNat 64 Px.length - sh) = mN0 at msLen ⊢
  have hrlenBvEq : BitVec.ofNat 64 Px.length - sh = BitVec.ofNat 64 R0.length :=
    BitVec.eq_of_toNat_eq (by rw [hrlenBv, hR0Len, qu_bv64_lt58 hrlen58])
  rw [hrlenBvEq] at msLen
  have hdenR0 : BigIntListDenotes st wsL R0 :=
    BigIntListDenotes.of_getElem (hwsLen.trans hR0Len.symm) fun j hj _ => by
      have hjR : j < rlenNat := hwsLen ▸ hj
      rw [hR0Get j hjR]; exact hPref j (hiEq.symm ▸ hjR) hjR
  have hRawRev := q_inv_rev_raw_pack (m := mN0) hR0Len hwsLen hrlen58 hdenR0 hdRevDom
    (fperm% msLen)
  refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st, R0, rlenNat, dRev, _, hwfSt, fperm% hRawRev, fun mN1 hmN1 => ?_⟩
  dsimp only
  fjoin_vars (inv := fun okP mP => UPost okP mP)
  · intro hP; fsteps_straight; exact hRevExit okP mP hP
  have hPrimExit := hJ
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmN1)) ?_
  refine q_inv_prim_step hPrim hwfSt hwfAr hwfAr1 hExtAr1 hcovRev hR0Len hzxEq
    hPxNe hPxEv hConX hUniqX hdRes hdX (fperm% hmN1)
    (fun rcP st1 mP _ hwf1 hExt1 => ⟨fun h1P hmP => ?_, fun h0P hFailP => ?_⟩)
  rotate_left
  · subst h0P; fguard; fsteps_straight; exact ⟨hFailP.1, hPrimExit 0#64 _ hFailP.2⟩
  subst h1P; fguard
  let Rev := zPolyPrimitivePart (zPolyNormalise R0)
  obtain ⟨hRevNe, hRevRoot⟩ := q_inv_poly_root hPxEv hzxNe0 hshLtN hshPref hshNz
  fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmP)) ?_
  obtain ⟨hc240, hs240, hfit240, hAcbP⟩ := arbCtxPtrs_to_acbCtx (fperm% hmP :
    (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) mP)
  unfold AcbCtxPtrs at hAcbP
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, Rev, rlenNat, dRev, _, hwf1, fperm% hAcbP, fun _ => ?_⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenRev, _, _⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (fperm% hAcbP :
      (WithDom (FmpzPolyAtCap st1 revPtr Rev rlenNat) dRev ⋆ _) mP))
  fsteps_straight; refine wp_ld hldLenRev ?_; fsteps_straight
  have hZx1 := acbCtxPtrs_to_arbCtx hc240 hs240 hfit240
    (by unfold AcbCtxPtrs; fperm hAcbP :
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
    · intro hI; fsteps_straight; exact hPrimExit okI mI hI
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
        fsteps_straight; refine wp_st hokRel ?_; fsteps_straight; exact hCommitExit 0#64 _ hFailR)
      (fun _ hElse => ?_)
    fbranch hcNz hc0; rotate_left
    · have hrc0 : cert = 0#64 := hcert01.resolve_right
        (fun h => by rw [h] at hc0; exact absurd hc0 (by decide))
      subst hrc0; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmE
      have hRel0 := q_unary_cert0_release_pack (m := mE) hzxEq (fperm% hmE)
      fsteps_straight; exact hElse mE ⟨ar1, dRev, hwfAr1, hExtAr1, hcovRev, fperm% hRel0⟩
    have hrc1 : cert = 1#64 := hcert01.resolve_left hcNz
    subst hrc1; simp only [↓reduceIte] at hmE
    obtain ⟨hConR, hUniqR⟩ := hCertOk rfl
    have hAtT := withDom_mono_pred (P' := FmpzPolyAt stE revPtr Rev)
      (fun _ h => fmpzPolyAtCap_to_at h)
      (fperm% hmE : (WithDom (FmpzPolyAtCap stE revPtr Rev rlenNat) dRev ⋆ _) mE)
    fsep_apply [qqbarCtxPtrs_of_arbCtx] at hAtT
    have hmEmp := q_memDom_false_intro hAtT
    fsteps_straight
    refine q_unary_commit_step (dFrame := fun _ => False) hCommit hwfE hwfAr1 hwfAr hExtAr1
      (fun j => by simp only [false_or]; exact hcovRev j) (fperm% hmEmp)
      (fun rcC arOut allocR' dPR' m1 _ => ⟨fun h1C hwfO hExtO hConsO hm1 => ?_, fun h0C hm1 => ?_⟩)
    · subst h1C; fguard; fsteps_straight; dsimp only
      rw [show (1#64 : BitVec 64) * 80 = 80#64 from rfl]
      have hSlotE := q_unary_acb_to_slot (fperm% hm1 :
        ((if resPtr = xPtr then WithDom (AcbAt stE (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt stE (xPtr + 24#64) encX) dEX) ⋆ _) m1)
      refine q_unary_acb_set_res hAcbSet hwfE (fperm% hSlotE) (fun m2 hm2 => ?_)
      fsteps_straight
      exact hCommitExit 1#64 m2 (q_unary_commit_pack_ok hzxEq hwfE hExt0E hwfO hExtO
        hConsO hPxNe hPxEv hConX hUniqX hRevNe hRevRoot hConR hUniqR hdRes hdX
        (fperm% hm2))
    · subst h0C; fguard
      have hRel0 := q_unary_commit0_release_pack (m := m1) hzxEq (fperm% hm1)
      fsteps_straight
      exact hElse m1 ⟨ar.clearRetired, fun _ => False, ArenaState.Wf.clearRetired hwfAr,
        ArenaState.Extends.refl _, fun j => by simp [ArenaState.clearRetired, inRange],
        fperm% hRel0⟩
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
      hConX, hUniqX, fperm% hZx1⟩
  rintro ⟨stL, encL, hwfL, hExt1L, hpr128, hprLe, hConL, hUniqL, hmL⟩
  fbranch hprOk hprDone; rotate_left
  · have hZ0S := q_acbAt_to_slot_sep (fperm% hmL : (AcbAt stL zxPtr encL ⋆ _) mL)
    fsteps_straight; exact hLoopExit pr 0#64 mL ⟨stL, (.indet, .indet), Or.inl rfl, hwfL, hExt1L,
      fun h => absurd h (by decide),
      (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; fperm hZ0S)⟩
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
      fsteps_straight
      refine q_unary_refine_zx_step hRefine hwfR hPxNe hPxEv hConL hUniqL
        (fperm% hmRef)
        (fun rcR stR2 encR2 mR2 _ hwfR2 hExtR2 =>
          ⟨fun h1R hConR2 hUniqR2 hmR2 => ?_, fun h0R hmR2 => ?_⟩)
      · subst h1R; fguard; fsteps_straight
        have hRevR2 := q_unary_refine_post_mono (m := mR2) hExtR2 (fperm% hmR2)
        obtain ⟨_, hdec, hlo, hhi⟩ := qu_pr_double hpr128 hpr4096
        exact hBack (pr * 2#64) mR2 hdec ⟨stR2, encR2, hwfR2,
          PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLR hExtR2),
          hlo, hhi, hConR2, hUniqR2, fperm% hRevR2⟩
      · subst h0R; fguard
        have hRevR2 := q_unary_refine_post_mono (m := mR2) hExtR2 (fperm% hmR2)
        fsteps_straight; exact hLoopExit pr 0#64 mR2 ⟨stR2, (.indet, .indet), Or.inl rfl, hwfR2,
          PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLR hExtR2),
          fun h => absurd h (by decide),
          (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte];
              fperm hRevR2)⟩)
    (fun _ hGoRef => ?_)
  fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmL)) ?_
  refine q_unary_acb_zero_step hAcbZero hwfL (fperm% hmL) (fun rcZ hZ0 hmZ => ?_)
  fbranch hz0 hzNz; rotate_left
  · fsteps_straight; exact hGoRef mL ⟨stL, hwfL, PoolState.Extends.refl stL, fperm% hmZ⟩
  fsteps_straight
  refine q_unary_acb_op_step hAcbInv hwfL (fperm% hmZ)
    (fun rcI stI vInv mI _ hwfI hExtLI => ⟨fun h1I hvInv hmI => ?_, fun h0I hmI => ?_⟩)
  rotate_left
  · subst h0I; fguard; fsteps_straight
    have hRevI := q_unary_loop_post_mono (m := mI) hExtLI (fperm% hmI)
    exact hGoRef mI ⟨stI, hwfI, hExtLI, fperm% hRevI⟩
  subst h1I; fguard
  have hRevI := sep_mono (P' := WithDom (FmpzPolyAtCap stI revPtr Rev rlenNat) dRev)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLI h)
    (fperm% hmI : (WithDom (FmpzPolyAtCap stL revPtr Rev rlenNat) dRev ⋆ _) mI)
  fsteps_straight; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  refine q_unary_eval_deriv_step hEvalD hwfI (fperm% hRevI)
    (fun rcD stD vD mD _ hwfD hExtID => ⟨fun h1D hvD hmD => ?_, fun h0D hmD => ?_⟩)
  rotate_left
  · subst h0D; fguard; fsteps_straight
    have hD0 := q_unary_loop_d0_pack (m := mD) hExtLI hExtID (fperm% hmD)
    exact hGoRef mD ⟨stD, hwfD, PoolState.Extends.trans hExtLI hExtID, fperm% hD0⟩
  subst h1D; fguard
  have hExtLD := PoolState.Extends.trans hExtLI hExtID
  fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmD)) ?_; fsteps_straight; dsimp only
  rw [show (2#64 : BitVec 64) * 80 = 160#64 from rfl]
  refine q_unary_acb_zero_step hAcbZero hwfD (fperm% hmD) (fun rcDZ hDZ0 hmDZ => ?_)
  have hZ2S := q_acbAt_to_slot_sep
    (fperm% hmDZ : (AcbAt stD (zxPtr + 160#64) vD ⋆ _) mD)
  fbranch hdz0 hdzNz
  · have hPD := q_fmpzPolyUnaryCapPre_mono (m := mD) hExtLD (fperm% hZ2S)
    have hAcbD := q_unary_acb_ite_mono hExtLD (fperm% hPD :
      ((if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ _) mD)
    have hZ0S := q_acbAt_to_slot_sep (fperm% hAcbD : (AcbAt stI zxPtr encL ⋆ _) mD)
    have hConInv : vInv.contains (caComplexInv zx) := by
      rw [caComplexInv_eq_cComplexInv]; exact hvInv zx hConL hzxNe0
    have hUniqInv : ∀ w, vInv.contains w → evalZPolyC Rev w = (0, 0) → w = caComplexInv zx :=
      fun w hw hwr => by
        rw [evalZPolyC_eq_evalZPolyComplex] at hwr
        exact qqbar_unique_root_of_any_deriv_encl
          (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
          (hDZ0 hdz0) w (caComplexInv zx) hw hConInv hwr
          (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hRevRoot)
    fsteps_straight; exact hLoopExit pr 1#64 mD ⟨stD, vInv, Or.inr rfl, hwfD,
      PoolState.Extends.trans hExt1L hExtLD, fun _ => ⟨hConInv, hUniqInv⟩,
      (by simp only [↓reduceIte]; fperm hZ0S)⟩
  · have hD0 := q_unary_loop_d0_pack (m := mD) hExtLI hExtID (fperm% hZ2S)
    fsteps_straight; exact hGoRef mD ⟨stD, hwfD, hExtLD, fperm% hD0⟩

/-! ## 54. `qqbar_sqrt_wp` -/

private theorem q_caComplexSqrt_zero : caComplexSqrt (0, 0) = (0, 0) := by
  rw [caComplexSqrt_eq_cComplexSqrt]; unfold cComplexSqrt cComplexAbs
  have h0 : (0 : CReal) * 0 + 0 * 0 = 0 := by rw [qu_creal_mul_zero, CReal.add_zero]
  have hs0 : cSqrt 0 = 0 := CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
    (by rw [cSqrt_mul_self (CReal.le_refl 0), qu_creal_mul_zero])
  have hh0 : CReal.ofRat (1 / 2) * ((0 : CReal) + 0) = 0 := by
    rw [CReal.add_zero, qu_creal_mul_zero]
  have hh1 : CReal.ofRat (1 / 2) * ((0 : CReal) - 0) = 0 := by
    rw [qu_creal_sub_self, qu_creal_mul_zero]
  simp only [CReal.le_refl, ↓reduceIte, h0, hs0, hh0, hh1]

private theorem q_caComplexSqrt_one : caComplexSqrt (1, 0) = (1, 0) := by
  rw [caComplexSqrt_eq_cComplexSqrt]; unfold cComplexSqrt cComplexAbs
  have h1 : (1 : CReal) * 1 + 0 * 0 = 1 := by
    rw [CReal.one_mul, qu_creal_mul_zero, CReal.add_zero]
  have h01 : (0 : CReal) ≤ 1 := (CReal.ofRat_le_iff 0 1).mpr (by decide)
  have hs1 : cSqrt 1 = 1 := CReal.eq_of_sq_eq (cSqrt_nonneg 1) h01
    (by rw [cSqrt_mul_self h01, CReal.one_mul])
  have hs0 : cSqrt 0 = 0 := CReal.eq_of_sq_eq (cSqrt_nonneg 0) (CReal.le_refl 0)
    (by rw [cSqrt_mul_self (CReal.le_refl 0), qu_creal_mul_zero])
  have hh2 : CReal.ofRat (1 / 2) * ((1 : CReal) + 1) = 1 := by
    change CReal.ofRat (1 / 2) * (CReal.ofRat 1 + CReal.ofRat 1) = CReal.ofRat 1
    rw [← CReal.ofRat_add, ← CReal.ofRat_mul]; congr 1
    rw [show (1 : Rat) + 1 = 2 from (Rat.natCast_add 1 1).symm,
      Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ (by decide)]
  have hh0 : CReal.ofRat (1 / 2) * ((1 : CReal) - 1) = 0 := by
    rw [qu_creal_sub_self, qu_creal_mul_zero]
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
      (fperm% h : (WithDom (FmpzPolySlotCap infPtr allocI) dI ⋆ _) m)
    obtain ⟨c1, _, _, _, hu1⟩ := q_fmpzPolyBufAt_withDom_unpack
      (fperm% hB : (WithDom (FmpzPolyBufAt infPtr _ _) dI ⋆ _) m)
    obtain ⟨c2, _, _, _, _, _, _, _, _, hu2⟩ := q_fmpzPolyAtCap_withDom_unpack
      (fperm% hu1 : (WithDom (FmpzPolyAtCap st infPtr Px a) d ⋆ _) m)
    exact cell64_sep_ne (fperm% hu2 : (cell64 infPtr c1 ⋆ cell64 infPtr c2 ⋆ _) m) rfl
  have hNeed :
      (if Px = [] then 0 else (Px.length - 1) * (2#64 : BitVec 64).toNat + 1) ≤ allocI := by
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl]
    cases Px with
    | nil => simp
    | cons _ xs =>
      simp only [List.length_cons, Nat.add_sub_cancel, reduceCtorEq, ↓reduceIte] at hAlloc ⊢
      rw [Nat.mul_add, Nat.mul_one] at hAlloc; rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) (2 * xs.length)) hAlloc
  by_cases heq : resPtr = xPtr
  · subst heq; unfold FmpzPolyUnaryCapPre at hm; simp only [↓reduceIte] at hm
    have hne : infPtr ≠ resPtr :=
      hNe allocR dPR (FlintArenaAt arenaPtr ar ⋆ R) (fperm% hm)
    refine wp_call_spec hInflate ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, Px, allocI, allocR, dI, dPR, R, hwfSt, hwfAr, by decide,
      by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; fperm hm,
      fun rc ar' alloc' dI' m' h01 _ _ _ hNoRe => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNeed
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hK 1#64 m' h01).1 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm')
    · subst h0; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNeed
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hK 0#64 m' h01).2 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm')
  · unfold FmpzPolyUnaryCapPre at hm; simp only [heq, ↓reduceIte] at hm
    have hne : infPtr ≠ xPtr := hNe allocX dPX
      (FlintArenaAt arenaPtr ar ⋆ WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ R)
      (fperm% hm)
    refine wp_call_spec hInflate ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, Px, allocI, allocX, dI, dPX, WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ R,
      hwfSt, hwfAr, by decide,
      by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; fperm hm,
      fun rc ar' alloc' dI' m' h01 _ _ _ hNoRe => ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNeed
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hK 1#64 m' h01).1 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm')
    · subst h0; obtain ⟨rfl, rfl, rfl⟩ := hNoRe hNeed
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hK 0#64 m' h01).2 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm')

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
      hwf, hPxNe, hPxEv, hCon, hUniq, fperm% hm,
      fun rc st' vz' m' h01 hwf' hExt hc hu _ hm' =>
        hK rc st' vz' m' h01 hwf' hExt hc hu
          (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm')⟩
  · unfold FmpzPolyUnaryCapPre at hm; simp only [heq, ↓reduceIte] at hm
    refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocX, dPX, vz, zx,
      WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ R,
      hwf, hPxNe, hPxEv, hCon, hUniq, fperm% hm,
      fun rc st' vz' m' h01 hwf' hExt hc hu _ hm' =>
        hK rc st' vz' m' h01 hwf' hExt hc hu
          (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm')⟩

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
  obtain ⟨hc, hs, hfit, hAcb⟩ := arbCtxPtrs_to_acbCtx (fperm% hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  have hUnp := q_acbAt_unpack (fperm% hAcb : (AcbAt st zPtr v ⋆ _) m)
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, v.1, _, hwf,
      q_arbReads_of_arbAt (fperm% hUnp : (ArbAt st zPtr v.1 ⋆ _) m),
      fperm% hAcb, fun rc h01 _ => hK rc h01 hm⟩
  · simp only [↓reduceIte]
    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, v.2, _, hwf,
      q_arbReads_of_arbAt (fperm% hUnp : (ArbAt st (zPtr + 40#64) v.2 ⋆ _) m),
      fperm% hAcb, fun rc h01 _ => hK rc h01 hm⟩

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
    hmSp⟩ := q_qqbarUnaryDom_split (fperm% hm :
      (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  obtain ⟨_, _, _, hPxNorm, _, hleX, hltX, _, _, hldLenX, _, _⟩ :=
    q_fmpzPolyUnaryCapPre_x_reads (m := m) (fperm% hmSp)
  have hPxGe2 : 2 ≤ Px.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPx58 : Px.length < 2 ^ 58 := Nat.lt_of_le_of_lt hleX hltX
  have hPxLenNat : (BitVec.ofNat 64 Px.length).toNat = Px.length := qu_bv64_lt58 hPx58
  fsteps_straight; refine wp_ld hldLenX ?_
  fbranch hle1 hgt1
  · exfalso; rw [hPxLenNat] at hle1; exact Nat.not_le.mpr hPxGe2 hle1
  obtain ⟨Rx, hmIsoX⟩ := q_qqbarUnaryDom_x_iso (fperm% hm :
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
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (fperm% hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  have hmEnt := arena_enter_frame (fperm% hctxU : (FlintArenaAt arenaPtr ar ⋆ _) m)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at hmEnt; dsimp only [ArenaState.clearRetired] at hmEnt
    exact loadVal_cell64 (fperm% hmEnt)
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arb (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_poly (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arena (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_scr (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_cap (fperm% hm)) ?_
  fsteps_straight; refine wp_ld hldTop ?_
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
    have h0 := qqbarCtxPtrs_to_arbCtx (fperm% hmSp :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
    have h1 := arena_enter_frame (fperm% h0 : (FlintArenaAt arenaPtr ar ⋆ _) m)
    dsimp only [Rf0]; fperm h1
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 240) (Nat.zero_le c0) hc0 hs0 hfit
    (by decide) hmArb0 (fun zxPtr u1 mA hu1 hmA hZxOk => ?_)
  dsimp only [Rf0] at hmA
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenA, _, _⟩ :=
    q_fmpzPolyUnaryCapPre_x_reads (m := mA) (fperm% hmA)
  fsteps_straight; refine wp_ld hldLenA ?_
  have h2Px60 : 2 * Px.length < 2 ^ 60 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hPx58 (by decide)) (by decide)
  have h2Len : ((2 : BitVec 64) * BitVec.ofNat 64 Px.length).toNat = 2 * Px.length := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, hPxLenNat,
      Nat.mod_eq_of_lt (Nat.lt_trans h2Px60 (by decide))]
  have h2LenLt : ((2 : BitVec 64) * BitVec.ofNat 64 Px.length).toNat < 2 ^ 60 :=
    h2Len.symm ▸ h2Px60
  refine q_unary_alloc_zp_step hAllocZp (ArenaState.Wf.clearRetired hwfAr) h2LenLt
    (fperm% hmA)
    (fun infPtr ar1 dInf PInf mB hwfAr1 hExtAr1 hConsInf hInfNz hInfDom hmB => ?_)
  let UPost := UnaryOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr c0 u1
    st ar Px zx (caComplexSqrt zx) dRes dX R
  fjoin_vars (inv := fun ok mF => UPost ok mF)
  · rintro ⟨stF, arF, dResF, hok01, hwfF, hExt0F, hwfArF, hExtArF, hConsF, hOk1, hOk0⟩
    rcases hok01 with rfl | rfl
    · have hmF0 := hOk0 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu1 hc0 hs0 hfit
        (fperm% hmF0 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr arF ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
          region s0 u1 ⋆ _) mF)
      fsteps_straight; refine wp_st hok1 ?_; fsteps_straight; refine wp_st hok2 ?_
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fguard; fsteps_straight
      exact hJ 0#64 mR0 ((hQ 0#64 stF arF dResF mR0 (Or.inl rfl) hwfF hExt0F hwfArF hExtArF
        hConsF).2 rfl (fperm% hmR))
    · obtain ⟨Pr, encF, allocR', dPR', dER', _, _, hPrNe, hPrEv, hConF, hUniqF, hdResF, _,
        hmF1⟩ := hOk1 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu1 hc0 hs0 hfit
        (fperm% hmF1 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr arF ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
          region s0 u1 ⋆ _) mF)
      fsteps_straight; refine wp_st hok1 ?_; fsteps_straight; refine wp_st hok2 ?_
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fguard; fsteps_straight
      exact q_unary_tail_simplify hSimplify hwfF hExt0F hwfArF hExtArF hConsF
        hPrNe hPrEv hConF hUniqF hdResF (fperm% hmR)
        (fun rc m' h => by fsteps_straight; exact hJ rc m' h) hQ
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
      have hSlotP := q_fmpzPolyUnaryCapPre_to_slot (fperm% hmFail :
        (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ _) mFail)
      obtain ⟨hokRel, hFailR⟩ := q_unary_release_frame_fail (m := mFail) (zr := caComplexSqrt zx)
        hwfSt (PoolState.Extends.refl st) hwfAr hwfAr1 hExtAr1 hcovB hPxNe hPxEv hConX hUniqX
        hdRes hdX (by unfold FmpzPolyUnaryCapFail; fperm hSlotP)
      fsteps_straight; refine wp_st hokRel ?_; fsteps_straight; exact hTopExit 0#64 _ hFailR)
    (fun _ hGoFail => ?_)
  have hmFailB : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ MemDom ar.retired ⋆
      MemDom dInf ⋆ ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
      region s0 u1 ⋆ FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) mB := by
    have hD := sep_mono (P' := MemDom dInf) hInfDom (fperm% hmB : (PInf ⋆ _) mB)
    fperm hD
  fbranch hzxNz hzx0; rotate_left
  · fsteps_straight; exact hGoFail mB hmFailB
  fbranch hinfNz hinf0; rotate_left
  · fsteps_straight; exact hGoFail mB hmFailB
  obtain ⟨hzxEq0, hu1Eq⟩ := hZxOk hzxNz
  have hzxEq : zxPtr = s0 := by
    rw [hzxEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu1Val : u1 = 240 := hu1Eq
  subst hu1Val
  obtain ⟨wsInf, hwsInfLen0, rfl⟩ := hInfNz hinfNz
  have hwsInfLen : wsInf.length = 2 * Px.length := by
    have h2nz : 2 * Px.length ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hPxGe2))
    simp only [Arg.val, lift2] at hwsInfLen0
    simp only [h2Len, h2nz, ↓reduceIte] at hwsInfLen0; exact hwsInfLen0
  have hmBSlot := withDom_mono_pred (P' := FmpzPolySlotCap infPtr (2 * Px.length))
    (fun _ hb => ⟨0, wsInf, hwsInfLen, hb⟩)
    (fperm% hmB : (WithDom (FmpzPolyBufAt infPtr 0 wsInf) dInf ⋆ _) mB)
  fsteps_straight
  refine q_unary_inflate_step hInflate hwfSt hwfAr1 (Nat.le_refl _) (fperm% hmBSlot)
    (fun rcI mI _ => ⟨fun h1I hmI => ?_, fun h0I hmI => ?_⟩)
  rotate_left
  · subst h0I; fguard; fsteps_straight
    have hD := sep_mono (P' := MemDom dInf) (fun _ h => h.2)
      (fperm% hmI : (WithDom (FmpzPolySlotCap infPtr (2 * Px.length)) dInf ⋆ _) mI)
    exact hGoFail mI (fperm% hD)
  subst h1I; fguard
  let InfP := zPolyInflate Px 2
  have hInfNe : InfP ≠ [] := q_zPolyInflate2_ne_nil hPxNorm hPxNe
  have hInfRoot : evalZPolyC InfP (caComplexSqrt zx) = (0, 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex, caComplexSqrt_eq_cComplexSqrt]
    exact qqbar_sqrt_poly (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hPxEv)
  have hmCarve := q_carve_acb3 (p := zxPtr) (m := mI) (by rw [hzxEq]; fperm hmI)
  fsteps_straight
  refine q_unary_acb_set_zx hAcbSet hwfSt (fperm% hmCarve) (fun m1 hm1 => ?_)
  refine q_unary_cert_real_step hCertReal hwfSt hPxNe hPxEv hConX hUniqX (fperm% hm1)
    (fun isR st1 enc1 m2 _ hwf1 hExt1 hCon1 hUniq1 hm2 => ?_)
  have hAcb1 := q_unary_acb_ite_mono hExt1 (fperm% hm2 :
    ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ _) m2)
  have hInf1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 infPtr InfP (2 * Px.length)) dInf)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
    (fperm% hAcb1 :
      (WithDom (FmpzPolyAtCap st infPtr InfP (2 * Px.length)) dInf ⋆ _) m2)
  fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hInf1)) ?_
  obtain ⟨hc240, hs240, hfit240, hAcb2⟩ := arbCtxPtrs_to_acbCtx (fperm% hInf1 :
    (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 240) (c0 - 240) ⋆ _) m2)
  unfold AcbCtxPtrs at hAcb2
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, InfP, 2 * Px.length, dInf, _, hwf1, fperm% hAcb2, fun _ => ?_⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenInf, _, _⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (fperm% hAcb2 :
      (WithDom (FmpzPolyAtCap st1 infPtr InfP (2 * Px.length)) dInf ⋆ _) m2))
  fsteps_straight; refine wp_ld hldLenInf ?_; fsteps_straight
  have hArb2 := acbCtxPtrs_to_arbCtx hc240 hs240 hfit240
    (by unfold AcbCtxPtrs; fperm hAcb2 :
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
    · intro hI; fsteps_straight; exact hTopExit okI mI hI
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
        fsteps_straight; refine wp_st hokRel ?_; fsteps_straight; exact hCommitExit 0#64 _ hFailR)
      (fun _ hElse => ?_)
    fbranch hcNz hc0; rotate_left
    · have hrc0 : cert = 0#64 := hcert01.resolve_right
        (fun h => by rw [h] at hc0; exact absurd hc0 (by decide))
      subst hrc0; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmE
      have hRel0 := q_unary_cert0_release_pack (m := mE) hzxEq (fperm% hmE)
      fsteps_straight; exact hElse mE ⟨ar1, dInf, hwfAr1, hExtAr1, hcovB, fperm% hRel0⟩
    have hrc1 : cert = 1#64 := hcert01.resolve_left hcNz
    subst hrc1; simp only [↓reduceIte] at hmE
    obtain ⟨hConR, hUniqR⟩ := hCertOk rfl
    have hAtT := withDom_mono_pred (P' := FmpzPolyAt stE infPtr InfP)
      (fun _ h => fmpzPolyAtCap_to_at h)
      (fperm% hmE :
        (WithDom (FmpzPolyAtCap stE infPtr InfP (2 * Px.length)) dInf ⋆ _) mE)
    fsep_apply [qqbarCtxPtrs_of_arbCtx] at hAtT
    have hmEmp := q_memDom_false_intro hAtT
    fsteps_straight
    refine q_unary_commit_step (dFrame := fun _ => False) hCommit hwfE hwfAr1 hwfAr hExtAr1
      (fun j => by simp only [false_or]; exact hcovB j) (fperm% hmEmp)
      (fun rcC arOut allocR' dPR' m1 _ => ⟨fun h1C hwfO hExtO hConsO hm1 => ?_, fun h0C hm1 => ?_⟩)
    · subst h1C; fguard; fsteps_straight; dsimp only
      rw [show (1#64 : BitVec 64) * 80 = 80#64 from rfl]
      have hSlotE := q_unary_acb_to_slot (fperm% hm1 :
        ((if resPtr = xPtr then WithDom (AcbAt stE (resPtr + 24#64) encX) dER
          else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
               WithDom (AcbAt stE (xPtr + 24#64) encX) dEX) ⋆ _) m1)
      refine q_unary_acb_set_res hAcbSet hwfE (fperm% hSlotE) (fun m2 hm2 => ?_)
      fsteps_straight
      exact hCommitExit 1#64 m2 (q_unary_commit_pack_ok hzxEq hwfE hExt0E hwfO hExtO
        hConsO hPxNe hPxEv hConX hUniqX hInfNe hInfRoot hConR hUniqR hdRes hdX
        (fperm% hm2))
    · subst h0C; fguard
      have hRel0 := q_unary_commit0_release_pack (m := m1) hzxEq (fperm% hm1)
      fsteps_straight
      exact hElse m1 ⟨ar.clearRetired, fun _ => False, ArenaState.Wf.clearRetired hwfAr,
        ArenaState.Extends.refl _, fun j => by simp [ArenaState.clearRetired, inRange],
        fperm% hRel0⟩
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
      hCon1, hUniq1, fperm% hArb2⟩
  rintro ⟨stL, encL, hwfL, hExt1L, hpr128, hprLe, hConL, hUniqL, hmL⟩
  fbranch hprOk hprDone; rotate_left
  · have hZ0S := q_acbAt_to_slot_sep (fperm% hmL : (AcbAt stL zxPtr encL ⋆ _) mL)
    fsteps_straight; exact hLoopExit pr 0#64 mL ⟨stL, (.indet, .indet), Or.inl rfl, hwfL, hExt1L,
      fun h => absurd h (by decide),
      (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; fperm hZ0S)⟩
  have hpr4096 : pr.toNat ≤ 4096 := hprOk
  fjoin_vars (inv := fun bad mBad => mL = mBad ∧ (bad = 0#64 ∨ bad = 1#64))
  rotate_left
  · fbranch hisRNz hisR0
    · fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmL)) ?_
      refine q_unary_arb_zero_step (isIm := false) hArbZero hwfL (fperm% hmL)
        (fun rc h01 _ => by fsteps_straight; exact hJ rc mL ⟨rfl, h01⟩)
    · fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmL)) ?_
      fsteps_straight; dsimp only
      refine q_unary_arb_zero_step (isIm := true) hArbZero hwfL (fperm% hmL)
        (fun rc h01 _ => by fsteps_straight; exact hJ rc mL ⟨rfl, h01⟩)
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
      fsteps_straight
      refine q_unary_refine_zx_step hRefine hwfR hPxNe hPxEv hConL hUniqL
        (fperm% hmRef)
        (fun rcR stR2 encR2 mR2 _ hwfR2 hExtR2 =>
          ⟨fun h1R hConR2 hUniqR2 hmR2 => ?_, fun h0R hmR2 => ?_⟩)
      · subst h1R; fguard; fsteps_straight
        have hInfR2 := q_unary_refine_post_mono (m := mR2) hExtR2 (fperm% hmR2)
        obtain ⟨_, hdec, hlo, hhi⟩ := qu_pr_double hpr128 hpr4096
        exact hBack (pr * 2#64) mR2 hdec ⟨stR2, encR2, hwfR2,
          PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLR hExtR2),
          hlo, hhi, hConR2, hUniqR2, fperm% hInfR2⟩
      · subst h0R; fguard
        have hInfR2 := q_unary_refine_post_mono (m := mR2) hExtR2 (fperm% hmR2)
        fsteps_straight; exact hLoopExit pr 0#64 mR2 ⟨stR2, (.indet, .indet), Or.inl rfl, hwfR2,
          PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLR hExtR2),
          fun h => absurd h (by decide),
          (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte];
              fperm hInfR2)⟩)
    (fun _ hGoRef => ?_)
  fbranch hbad0 hbadNz; rotate_left
  · fsteps_straight; exact hGoRef mL ⟨stL, hwfL, PoolState.Extends.refl stL, fperm% hmL⟩
  fsteps_straight
  refine q_unary_acb_op_step hAcbSqrt hwfL (fperm% hmL)
    (fun rcS stS vSq mS _ hwfS hExtLS => ⟨fun h1S hvSq hmS => ?_, fun h0S hmS => ?_⟩)
  rotate_left
  · subst h0S; fguard; fsteps_straight
    have hInfS := q_unary_loop_post_mono (m := mS) hExtLS (fperm% hmS)
    exact hGoRef mS ⟨stS, hwfS, hExtLS, fperm% hInfS⟩
  subst h1S; fguard
  have hInfS := sep_mono (P' := WithDom (FmpzPolyAtCap stS infPtr InfP (2 * Px.length)) dInf)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLS h)
    (fperm% hmS :
      (WithDom (FmpzPolyAtCap stL infPtr InfP (2 * Px.length)) dInf ⋆ _) mS)
  fsteps_straight; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  refine q_unary_eval_deriv_step hEvalD hwfS (fperm% hInfS)
    (fun rcD stD vD mD _ hwfD hExtSD => ⟨fun h1D hvD hmD => ?_, fun h0D hmD => ?_⟩)
  rotate_left
  · subst h0D; fguard; fsteps_straight
    have hD0 := q_unary_loop_d0_pack (m := mD) hExtLS hExtSD (fperm% hmD)
    exact hGoRef mD ⟨stD, hwfD, PoolState.Extends.trans hExtLS hExtSD, fperm% hD0⟩
  subst h1D; fguard
  have hExtLD := PoolState.Extends.trans hExtLS hExtSD
  fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmD)) ?_; fsteps_straight; dsimp only
  rw [show (2#64 : BitVec 64) * 80 = 160#64 from rfl]
  refine q_unary_acb_zero_step hAcbZero hwfD (fperm% hmD) (fun rcDZ hDZ0 hmDZ => ?_)
  have hZ2S := q_acbAt_to_slot_sep
    (fperm% hmDZ : (AcbAt stD (zxPtr + 160#64) vD ⋆ _) mD)
  fbranch hdz0 hdzNz
  · have hPD := q_fmpzPolyUnaryCapPre_mono (m := mD) hExtLD (fperm% hZ2S)
    have hAcbD := q_unary_acb_ite_mono hExtLD (fperm% hPD :
      ((if resPtr = xPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (xPtr + 24#64) encX) dEX) ⋆ _) mD)
    have hZ0S := q_acbAt_to_slot_sep (fperm% hAcbD : (AcbAt stS zxPtr encL ⋆ _) mD)
    have hConSq : vSq.contains (caComplexSqrt zx) := by
      rw [caComplexSqrt_eq_cComplexSqrt]; exact hvSq zx hConL trivial
    have hUniqSq : ∀ w, vSq.contains w → evalZPolyC InfP w = (0, 0) → w = caComplexSqrt zx :=
      fun w hw hwr => by
        rw [evalZPolyC_eq_evalZPolyComplex] at hwr
        exact qqbar_unique_root_of_any_deriv_encl
          (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
          (hDZ0 hdz0) w (caComplexSqrt zx) hw hConSq hwr
          (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hInfRoot)
    fsteps_straight; exact hLoopExit pr 1#64 mD ⟨stD, vSq, Or.inr rfl, hwfD,
      PoolState.Extends.trans hExt1L hExtLD, fun _ => ⟨hConSq, hUniqSq⟩,
      (by simp only [↓reduceIte]; fperm hZ0S)⟩
  · have hD0 := q_unary_loop_d0_pack (m := mD) hExtLS hExtSD (fperm% hZ2S)
    fsteps_straight; exact hGoRef mD ⟨stD, hwfD, hExtLD, fperm% hD0⟩

end

#assert_std3 qqbar_neg_wp
#assert_std3 qqbar_conj_wp
#assert_std3 qqbar_inv_wp
#assert_std3 qqbar_sqrt_wp

end LeanQbe.T.Examples.Flint.Proofs
