/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.Iv64Norm`: Vectorized Cauchy–Schwarz FMA Dot & Fused Dot+Norm WP Proofs (`<= std3`)

Verifies `iv_dot_norm_f64`, `iv_dot_and_norm_f64`, `iv_norm_dot_err_hi`, and
`iv_norm_enclose_pair` (`iv64.h`) with 3-tier `v8f64`/`v4f64`/scalar vectorization
using `VecF64LoopKit`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Iv64

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Arithmetic & Direct Memory Stepping Helpers -/

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_zero_fma_err_le :
    ((0 : Rat) - 0).abs ≤ (1 - 1) * 0 + 0 * eta64 := by
  rw [Rat.sub_self, Rat.sub_self, Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
  exact Rat.le_refl

private theorem fma_c_eta_step {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have h1u : (1 : Rat) ≤ 1 + u := by
    have := Rat.add_le_add_left (c := (1 : Rat)).mpr hu
    rwa [Rat.add_zero] at this
  have h0u : (0 : Rat) ≤ 1 + u := Rat.le_trans (by decide) h1u
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one h1u (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc h0u
  have h3 : (1 + u) * ((k : Rat) * ratPow (1 + u) d) =
      (k : Rat) * ratPow (1 + u) (d + 1) := by
    rw [ratPow_succ, ← Rat.mul_assoc, Rat.mul_comm (1 + u) (k : Rat), Rat.mul_assoc]
  rw [h3] at h2
  have h4 : (1 + u) * c + 1 ≤
      (k : Rat) * ratPow (1 + u) (d + 1) + 1 * ratPow (1 + u) (d + 1) := by
    rw [Rat.one_mul]; exact rat_add_le_add h2 h1
  rw [← Rat.add_mul] at h4
  rwa [Rat.natCast_add]

private theorem f64Nonneg_of_finite {b : BitVec 64}
    (h : f64IsNonnegOrPosInfOrNaN b) (hf : f64IsFinite b = true) : 0 ≤ f64ValRat b := by
  rcases h with ⟨_, hnn⟩ | hinf | hnan
  · exact hnn
  · have h1 := (f64IsFinite_iff_isFinite b).symm.trans hf; rw [hinf] at h1; cases h1
  · have h1 := (f64IsFinite_iff_isFinite b).symm.trans hf; rw [hnan] at h1; cases h1

private theorem f64Fma_self_nonneg_rel {a sOld sNew : BitVec 64}
    (hsOld : f64IsNonnegOrPosInfOrNaN sOld)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d a) (unpackFloat .d a) (unpackFloat .d sOld)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  by_cases hnan : isFloatNaN .d sNew = true
  · right; right
    unfold isFloatNaN at hnan
    cases hu : unpackFloat .d sNew <;> simp [UnpackedFloat.isNaN, hu] at hnan ⊢
  · have hnot : isFloatNaN .d sNew = false := Bool.eq_false_iff.mpr hnan
    have heq : sNew = f64Fma a a sOld := (floatResultRel_eq_pack_of_not_nan hRel hnot).2
    rw [heq]; exact f64Fma_self_nonneg_closed a hsOld

private theorem finSum_eq_rangeFold_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n =
      dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) := by
  unfold dot rangeFold
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem finSum_eq_rangeFold_abs_prod {n : Nat} (as bs : List (BitVec 64)) :
    rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n =
      finSum (fun i : Fin n =>
        (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) := by
  unfold rangeFold
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem normSq_eq_abs_prod {n : Nat} (a : RVec n) :
    finSum (fun i : Fin n => (a i * a i).abs) = normSq a := by
  unfold normSq
  exact finSum_congr fun i => by rw [rat_abs_eq]; exact ite_eq_left (ratSq_nonneg (a i))

private theorem fmaTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : FmaTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    FmaTailInv as bs n s' (i + 1#64) := by
  have hi58 : i.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hiLt hn58) (by decide)
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i hi58
  refine ⟨hi1 ▸ hiLt, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hinv.2 hsf
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := VecF64LoopKit.rangeFold_abs_le_sum fa i.toNat
  have hS := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hB.1 hB.2 hbd
    (hsEq ▸ ffma_mixedRnErr haF hbF hsf (hsEq ▸ hsf'))
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, hi1 ▸ Nat.add_le_add_right hd 1,
    hi1 ▸ fma_c_eta_step (Rat.le_of_lt u64_pos) hc, ?_⟩
  · rw [hi1] at hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact hfinK k hlt
    · exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_succ, rangeFold_succ]; exact hS

private theorem sub_mod_mod_zero (n k : Nat) : (n - n % k) % k = 0 := by
  have h : n - n % k = k * (n / k) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod n k).symm
  rw [h, Nat.mul_mod_right]

private theorem sub_mod_double_le (n k : Nat) : n - n % (2 * k) ≤ n - n % k := by
  have h1 : n - n % (2 * k) = 2 * k * (n / (2 * k)) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod n (2 * k)).symm
  have h2 : n - n % k = k * (n / k) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod n k).symm
  have hdiv : 2 * (n / (2 * k)) ≤ n / k := by
    rw [Nat.mul_comm 2 k, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
    exact Nat.div_mul_le_self (n / k) 2
  rw [h1, h2]
  have h3 : 2 * k * (n / (2 * k)) = k * (2 * (n / (2 * k))) := by
    rw [Nat.mul_comm 2 k, Nat.mul_assoc]
  rw [h3]
  exact Nat.mul_le_mul_left k hdiv

private theorem add_step_le_of_lt_mod {i m k : Nat} (hi : i < m)
    (him : i % k = 0) (hmm : m % k = 0) : i + k ≤ m := by
  have h1 : k * (i / k) = i := by
    have := Nat.div_add_mod i k; rw [him, Nat.add_zero] at this; exact this
  have h2 : k * (m / k) = m := by
    have := Nat.div_add_mod m k; rw [hmm, Nat.add_zero] at this; exact this
  have hlt : i / k < m / k := by
    rcases Nat.lt_or_ge (i / k) (m / k) with h | h
    · exact h
    · exact absurd (h2 ▸ h1 ▸ Nat.mul_le_mul_left k h) (Nat.not_le_of_gt hi)
  have hle := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ, h1, h2] at hle
  exact hle

private theorem lt_pow64_of_le_pow58 {x n : Nat} (hx : x ≤ n) (hn : n < 2 ^ 58) :
    x < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hx hn) (by decide)

private theorem add_lt_pow64_of_lt_n {i n k : Nat} (hi : i + k ≤ n) (hn : n < 2 ^ 58) :
    i + k < 2 ^ 64 :=
  lt_pow64_of_le_pow58 hi hn

private theorem measure_sub_step {i m k : Nat} (hk : 0 < k) (hi : i < m) :
    m - (i + k) < m - i :=
  Nat.sub_lt_sub_left hi (Nat.lt_add_of_pos_right hk)

private theorem halve_depth_le (k : Nat) {n : Nat} (hk : 0 < k) (hn : 2 * k ≤ n) :
    (n - n % (2 * k)) / (2 * k) + 1 ≤ (n - n % (2 * k)) / k := by
  have hm : n - n % (2 * k) = 2 * k * (n / (2 * k)) :=
    Nat.sub_eq_of_eq_add (Nat.div_add_mod n (2 * k)).symm
  have h2k : 0 < 2 * k := Nat.mul_pos (by decide) hk
  have hq1 : 1 ≤ n / (2 * k) := (Nat.le_div_iff_mul_le h2k).mpr (Nat.one_mul _ ▸ hn)
  rw [hm]
  have hL : 2 * k * (n / (2 * k)) / (2 * k) = n / (2 * k) := Nat.mul_div_right _ h2k
  have hR : 2 * k * (n / (2 * k)) / k = 2 * (n / (2 * k)) := by
    rw [Nat.mul_comm 2 k, Nat.mul_assoc, Nat.mul_div_right _ hk]
  rw [hL, hR]
  have hsum : n / (2 * k) + 1 ≤ n / (2 * k) + n / (2 * k) :=
    Nat.add_le_add_left hq1 (n / (2 * k))
  rwa [← Nat.two_mul] at hsum

private theorem depth_add_three_le_of_mod8 {k : Nat} (hk8 : k % 8 = 0) (hkPos : 0 < k) :
    k / 8 + 3 ≤ k := by
  have hmul : 8 * (k / 8) = k := by
    have := Nat.div_add_mod k 8; rw [hk8, Nat.add_zero] at this; exact this
  have hq1 : 1 ≤ k / 8 := by
    rcases Nat.eq_zero_or_pos (k / 8) with h0 | hp
    · rw [h0] at hmul; exact absurd hmul.symm (Nat.ne_of_gt hkPos)
    · exact hp
  have h3 : 3 ≤ 7 * (k / 8) := Nat.le_trans (by decide : 3 ≤ 7 * 1) (Nat.mul_le_mul_left 7 hq1)
  have hstep : k / 8 + 3 ≤ k / 8 + 7 * (k / 8) := Nat.add_le_add_left h3 (k / 8)
  have h8 : k / 8 + 7 * (k / 8) = k := by
    calc k / 8 + 7 * (k / 8) = 1 * (k / 8) + 7 * (k / 8) := by rw [Nat.one_mul]
    _ = (1 + 7) * (k / 8) := (Nat.add_mul 1 7 _).symm
    _ = k := hmul
  exact Nat.le_trans hstep (Nat.le_of_eq h8)

private theorem depth_add_two_le_of_mod4 {k : Nat} (hk4 : k % 4 = 0) (hkPos : 0 < k) :
    k / 4 + 2 ≤ k := by
  have hmul : 4 * (k / 4) = k := by
    have := Nat.div_add_mod k 4; rw [hk4, Nat.add_zero] at this; exact this
  have hq1 : 1 ≤ k / 4 := by
    rcases Nat.eq_zero_or_pos (k / 4) with h0 | hp
    · rw [h0] at hmul; exact absurd hmul.symm (Nat.ne_of_gt hkPos)
    · exact hp
  have h2 : 2 ≤ 3 * (k / 4) := Nat.le_trans (by decide : 2 ≤ 3 * 1) (Nat.mul_le_mul_left 3 hq1)
  have hstep : k / 4 + 2 ≤ k / 4 + 3 * (k / 4) := Nat.add_le_add_left h2 (k / 4)
  have h4 : k / 4 + 3 * (k / 4) = k := by
    calc k / 4 + 3 * (k / 4) = 1 * (k / 4) + 3 * (k / 4) := by rw [Nat.one_mul]
    _ = (1 + 3) * (k / 4) := (Nat.add_mul 1 3 _).symm
    _ = k := hmul
  exact Nat.le_trans hstep (Nat.le_of_eq h4)

private abbrev zeroV4 : Val (Ty.vec 2 f64) := ((0#64, 0#64), (0#64, 0#64))
private abbrev zeroV8 : Val (Ty.vec 3 f64) := (zeroV4, zeroV4)

private theorem pairLane_zeroV8 : pairLane 3 zeroV8 zeroV8 = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hl => exact absurd hl (Nat.not_lt_of_ge (Nat.le_add_left 16 _))

private theorem pairLane_zeroV4 : pairLane 2 zeroV4 zeroV4 = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => exact absurd hl (Nat.not_lt_of_ge (Nat.le_add_left 8 _))

private theorem lane2_zeroV4 : (fun l : Fin 4 => lane 2 zeroV4 l.val) = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, hl => exact absurd hl (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

private theorem vecFmaNonneg_zeroV8 : VecFmaNonneg 3 zeroV8 := fun ⟨l, hl⟩ => by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact f64IsNonnegOrPosInfOrNaN_zero
  | _ + 8, hl => exact absurd hl (Nat.not_lt_of_ge (Nat.le_add_left 8 _))

private theorem vecFmaNonneg_zeroV4 : VecFmaNonneg 2 zeroV4 := fun ⟨l, hl⟩ => by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact f64IsNonnegOrPosInfOrNaN_zero
  | _ + 4, hl => exact absurd hl (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

private theorem vecFmaNonneg_unpair {k : Nat} {v : Val (Ty.vec (k + 1) f64)}
    (hv : VecFmaNonneg (k + 1) v) : VecFmaNonneg k v.1 ∧ VecFmaNonneg k v.2 :=
  ⟨fun l => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    simpa [lane, l.isLt] using hv ⟨l.val, hpow ▸ Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right _ _)⟩,
   fun l => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hnot : ¬(2 ^ k + l.val < 2 ^ k) := Nat.not_lt_of_ge (Nat.le_add_right _ _)
    simpa [lane, hnot, Nat.add_sub_cancel_left] using
      hv ⟨2 ^ k + l.val, hpow ▸ Nat.add_lt_add_left l.isLt _⟩⟩

private theorem vecFmaTreeInv_to_dotInv_nL {L depth nL nL2 : Nat}
    {as bs : List (BitVec 64)} {laneVal : Fin L → BitVec 64} {i : BitVec 64}
    (hnL : nL ≤ nL2) (hd : depth ≤ i.toNat / L)
    (h : VecFmaTreeInv L depth as bs nL laneVal i) :
    VecFmaDotInv L as bs nL2 laneVal i := by
  have h1 := vecFmaTreeInv_mono hd h
  exact ⟨h1.1, Nat.le_trans h1.2.1 hnL, h1.2.2⟩

private theorem lane2_quad (x0 x1 x2 x3 : BitVec 64) (f : Nat → BitVec 64)
    (h0 : x0 = f 0) (h1 : x1 = f 1) (h2 : x2 = f 2) (h3 : x3 = f 3) :
    ∀ l : Fin 4, lane (t := f64) 2 ((x0, x1), (x2, x3)) l.val = f l.val := by
  rintro ⟨l, hl⟩
  match l, hl with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | _ + 4, hl => exact absurd hl (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

private theorem sep3_assoc {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (P ⋆ (Q ⋆ R)) m := fperm% h

private theorem wp_st_cell64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a v0 : BitVec 64) {R : Mem 64 → Prop} {v : Arg Val f64} {pa : Arg Val i64}
    {cont : Expr Val Cont rs}
    (hm : (cell64 a v0 ⋆ R) m) (ha : pa.val = a)
    (hk : ∀ m', (cell64 a v.val ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v pa cont) m :=
  let ⟨hok, hst⟩ := store_cell (t := f64) v.val (by decide) hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_st_cell64_pair {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 v10 v20 : BitVec 64} {R : Mem 64 → Prop}
    {v1 v2 : Arg Val f64} {pa1 pa2 : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (cell64 a1 v10 ⋆ cell64 a2 v20 ⋆ R) m) (ha1 : pa1.val = a1) (ha2 : pa2.val = a2)
    (hk : ∀ m', (cell64 a1 v1.val ⋆ cell64 a2 v2.val ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v1 pa1 (.store (t := f64) v2 pa2 cont)) m :=
  wp_st_cell64 a1 v10 (sep3_assoc hm) ha1 fun _ hm1 =>
    wp_st_cell64 a2 v20 (fperm% hm1 : (cell64 a2 v20 ⋆ (cell64 a1 v1.val ⋆ R)) _) ha2 fun _ hm2 =>
      hk _ (fperm% hm2)

private theorem wp_ld {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs} (h : loadVal m t p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem loadVal_vecF64_slice {d : Nat} {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hi : i.toNat + 2 ^ d ≤ xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m (Ty.vec d f64) (a + i * 8#64) =
      some (vecF64OfList d ((xs.drop i.toNat).take (2 ^ d))) := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_slice_out a xs i.toNat (2 ^ d) hi] at h
  have hlen : ((xs.drop i.toNat).take (2 ^ d)).length = 2 ^ d := by
    rw [List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hi)]
  exact loadVal_vecF64_of_array64 (fperm% h) hlen hw

private theorem loadVal_vecF64_slice_off {d k : Nat} {a i : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hi : i.toNat + k + 2 ^ d ≤ xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m (Ty.vec d f64) (a + i * 8#64 + BitVec.ofNat 64 (8 * k)) =
      some (vecF64OfList d ((xs.drop (i.toNat + k)).take (2 ^ d))) := by
  have haddr : a + i * 8#64 + BitVec.ofNat 64 (8 * k) =
      a + BitVec.ofNat 64 (8 * (i.toNat + k)) := by
    rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  rw [haddr]
  rw [array64_slice_out a xs (i.toNat + k) (2 ^ d) hi] at h
  have hlen : ((xs.drop (i.toNat + k)).take (2 ^ d)).length = 2 ^ d := by
    rw [List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hi)]
  exact loadVal_vecF64_of_array64 (fperm% h) hlen hw

private theorem loadVal_f64_arr64_mul8 {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [show a + i * 8#64 = a + BitVec.ofNat 64 (8 * i.toNat) from addr_mul8 a i i.toNat rfl]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem loadVal_f64_arr64_add {k : Nat} {a i : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hk64 : i.toNat + k < 2 ^ 64)
    (hi : i.toNat + k < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m f64 (a + (i + BitVec.ofNat 64 k) * 8#64) = some xs[i.toNat + k] := by
  have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k i.toNat) hk64
  have hik : (i + BitVec.ofNat 64 k).toNat = i.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt64, Nat.mod_eq_of_lt hk64]
  rw [show a + (i + BitVec.ofNat 64 k) * 8#64 = a + BitVec.ofNat 64 (8 * (i.toNat + k)) from
    addr_mul8 a (i + BitVec.ofNat 64 k) (i.toNat + k) hik]
  rw [array64_focus a xs hi, sep_assoc] at h
  exact loadVal_cell (t := f64) (by decide) h

private theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

private theorem extract_ab_mem {aPtr bPtr loPtr hiPtr lo0 hi0 : BitVec 64}
    {as bs : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (cell64 loPtr lo0 ⋆ cell64 hiPtr hi0 ⋆ R) mem)
    (hAB : ∀ mR, R mR → (∃ Ra, (array64 aPtr as ⋆ Ra) mR) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mR)) :
    (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
  rw [sep_iff] at hm
  rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
  exact ⟨⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Ra,
    fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩)⟩,
    ⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Rb,
    fperm% (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩)⟩⟩

/-! ## 2. `iv_dot_norm_f64_wp` (3-Tier Vectorized Cauchy–Schwarz FMA Dot) -/

/-- `iv_dot_norm_f64` satisfies `ivDotNormF64Spec` (3-tier vectorized `v8f64`/`v4f64`/scalar
zero-`abs_s`, zero-`fabs`, zero-division Cauchy–Schwarz enclosure). -/
public theorem iv_dot_norm_f64_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) :
    ∀ xs m Q X, ivDotNormF64Spec xs m Q X → Func.wp Γ iv_dot_norm_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, errHi, loPtr, hiPtr, ⟨⟩⟩ mem Q X
    ⟨as, bs, lo0, hi0, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  unfold Func.wp iv_dot_norm_f64_body
  have hfail : ∀ m', (cell64 loPtr ivNInfBits ⋆ cell64 hiPtr ivPInfBits ⋆ R) m' →
      Q (false, ()) m' :=
    fun m' hm' => hQ false ivNInfBits ivPInfBits m' hm' (fun h => nomatch h)
  fsteps_straight
  fguard => hnEq0 hnNe0
  · fsteps_straight
    have hn0 : n.toNat = 0 := by rw [hnEq0]; rfl
    refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
    have hnoFin : ∀ i : Fin n.toNat, False := fun i =>
      Nat.not_lt_zero i.val (by rw [← hn0]; exact i.isLt)
    exact hQ true 0#64 0#64 _ hm2 fun _ =>
      ⟨f64IsFinite_zero, f64IsFinite_zero,
        fun i => False.elim (hnoFin i),
        fun _ => ⟨f64ValRat_zero, f64ValRat_zero⟩,
        fun h1 => absurd (by rw [hn0] at h1; exact h1) (Nat.not_succ_le_zero 0)⟩
  fsteps_straight
  apply wp_unroll_group; intro Jf hJf
  have hJfail : Jf () mem := by
    apply hJf () mem; fsteps_straight
    refine wp_st_cell64 loPtr lo0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
    refine wp_st_cell64 hiPtr hi0 (fperm% hm1 : (cell64 hiPtr hi0 ⋆ (cell64 loPtr _ ⋆ R)) _) rfl
      fun _ hm2 => ?_; fsteps_straight
    exact hfail _ (fperm% hm2)
  clear hJf
  fguard => _ _
  · exact hJfail
  fsteps_straight
  fguard => _ _
  rotate_left 1
  · exact hJfail
  fsteps_straight
  fguard => _ _
  rotate_left 1
  · exact hJfail
  fsteps_straight
  apply wp_unroll_group; intro Jt hJt
  have hnPos : 1 ≤ n.toNat := Nat.pos_of_ne_zero fun h => hnNe0 (BitVec.eq_of_toNat_eq h)
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := extract_ab_mem hm hAB
  have hJtail : ∀ (s0 i0 : BitVec 64), FmaTailInv as bs n.toNat s0 i0 →
      Jt (s0, i0, ()) mem := by
    intro s0 i0 hTail0
    apply hJt (s0, i0, ()) mem
    fsteps_straight
    refine wp_loop_inv_same (ts := [f64, i64])
      (fun (s, k, ()) => FmaTailInv as bs n.toNat s k)
      (fun (_, k, ()) => n.toNat - k.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ hTail0)
      (fun J2 (s, k, ()) hinv2 ih2 => ?_)
    have hkLe := hinv2.1
    fguard => hkLt hkGe
    · fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hkLt) hRa) ?_; fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hkLt) hRb) ?_; fsteps_straight
      rename_i hs'
      have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
        bv64_add1_toNat k (add_lt_pow64_of_lt_n hkLt hn58)
      rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hkLt) rfl,
        getElem_eq_getD bs 0#64 (hbsL.symm ▸ hkLt) rfl] at hs'
      exact ih2 (r, k + 1#64, ()) (by dsimp only; rw [hk1]; exact measure_sub_step (by decide) hkLt)
        (fmaTailInv_step hkLt hn58 hinv2 hs')
    · fsteps_straight
      fguard => hsF0 _
      · fsteps_straight
        refine head_wp_call (vs := (s, errHi, ())) rfl
          (hSubLo (s, errHi, ()) mem _ X fun lo hLo => ?_)
        fsteps_straight
        refine head_wp_call (vs := (s, errHi, ())) rfl
          (hAddHi (s, errHi, ()) mem _ X fun hi hHi => ?_)
        fsteps_straight
        apply wp_unroll_group; intro Jf2 hJf2
        have hJfail2 : Jf2 () mem := by
          apply hJf2 () mem; fsteps_straight
          refine wp_st_cell64 loPtr lo0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
          refine wp_st_cell64 hiPtr hi0
            (fperm% hm1 : (cell64 hiPtr hi0 ⋆ (cell64 loPtr _ ⋆ R)) _) rfl
            fun _ hm2 => ?_; fsteps_straight
          exact hfail _ (fperm% hm2)
        clear hJf2
        fguard => hloF0 _
        · fsteps_straight
          fguard => hhiF0 _
          · fsteps_straight
            refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
            have hkEq : k.toNat = n.toNat := Nat.le_antisymm hkLe hkGe
            have hsF : f64IsFinite s = true := (f64IsFinite_iff_expMask s).mpr hsF0
            have hloF : f64IsFinite lo = true := (f64IsFinite_iff_expMask lo).mpr hloF0
            have hhiF : f64IsFinite hi = true := (f64IsFinite_iff_expMask hi).mpr hhiF0
            obtain ⟨_, _, hloLe⟩ := hLo hloF
            obtain ⟨_, _, hhiGe⟩ := hHi hhiF
            obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hinv2.2 hsF
            rw [hkEq] at hd hc hbd hfinK
            rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbd
            exact hQ true lo hi _ hm2 fun _ =>
              ⟨hloF, hhiF, fun idx => hfinK idx.val idx.isLt,
                fun h0 => absurd h0 (Nat.ne_of_gt hnPos),
                fun _ ca cb nu_hi denom_lo coeff_hi eta_n hca0 hcb0 hca hcb
                  hnu hden hdenPos hcoeff hetaN herr =>
                  iv_dot_norm_fma_enclosure hd hca0 hcb0 hca hcb hc hbd
                    hnu hden hdenPos hcoeff hetaN herr hloLe hhiGe⟩
          · exact hJfail2
        · exact hJfail2
      · fsteps_straight
        refine wp_st_cell64 loPtr lo0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
        refine wp_st_cell64 hiPtr hi0 (fperm% hm1 : (cell64 hiPtr hi0 ⋆ (cell64 loPtr _ ⋆ R)) _) rfl
          fun _ hm2 => ?_; fsteps_straight
        exact hfail _ (fperm% hm2)
  clear hJt
  fguard => hn256 _
  · -- Tier 1: `n >= 256` (2x `v8f64` + 1x `v8f64`)
    let n16 := n.toNat - n.toNat % 16
    let n8 := n.toNat - n.toNat % 8
    have hn16 : (n &&& ~~~15#64).toNat = n16 :=
      bv64_and_not_pow2_sub1_toNat 4 (by decide) n
    have hn8 : (n &&& ~~~7#64).toNat = n8 :=
      bv64_and_not_pow2_sub1_toNat 3 (by decide) n
    have hn16Le : n16 ≤ n.toNat := Nat.sub_le _ _
    have hn8Le : n8 ≤ n.toNat := Nat.sub_le _ _
    have hn16Mod : n16 % 16 = 0 := sub_mod_mod_zero n.toNat 16
    have hn8Mod : n8 % 8 = 0 := sub_mod_mod_zero n.toNat 8
    fsteps_straight
    refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64])
      (fun (i, acc0, acc1, ()) => VecFmaDotInv 16 as bs n16 (pairLane 3 acc0 acc1) i)
      (fun (i, _, _, ()) => n16 - i.toNat)
      (fun J1 hJ1 => by
        fsteps_straight; apply hJ1; dsimp only
        rw [show pairLane 3 (((0, 0), 0, 0), (0, 0), 0, 0)
            (((0, 0), 0, 0), (0, 0), 0, 0) = fun _ => 0#64 from pairLane_zeroV8]
        exact vecFmaDotInv_init (by decide) as bs n16)
      (fun J1 (i, acc0, acc1, ()) hinv1 ih1 => ?_)
    have hiLe := hinv1.2.1; have hiMod := hinv1.2.2.1
    fguard => hiLt0 hiGe0
    · have hiLt : i.toNat < n16 := hn16 ▸ hiLt0
      have hi16LeN : i.toNat + 16 ≤ n.toNat :=
        Nat.le_trans (add_step_le_of_lt_mod hiLt hiMod hn16Mod) hn16Le
      have hi8LeN : i.toNat + 8 ≤ n.toNat :=
        Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) i.toNat) hi16LeN
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hasL.symm ▸ hi8LeN) hRa) ?_
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hbsL.symm ▸ hi8LeN) hRb) ?_
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice_off (d := 3) (k := 8) (by decide)
        (hasL.symm ▸ hi16LeN) hRa) ?_
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice_off (d := 3) (k := 8) (by decide)
        (hbsL.symm ▸ hi16LeN) hRb) ?_
      fsteps_straight
      rename_i acc0' hRel0 hRel1
      have hi16 : (i + 16#64).toNat = i.toNat + 16 :=
        bv64_add_toNat i 16 (add_lt_pow64_of_lt_n hi16LeN hn58)
      exact ih1 (i + 16#64, acc0', r, ())
        (by dsimp only; rw [hi16]; exact measure_sub_step (by decide) hiLt)
        (vecFmaDotInv_step2 (d := 3) (by decide) hiLt hn16Mod
          (lt_pow64_of_le_pow58 hn16Le hn58) hinv1 hRel0 hRel1
          (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hi8LeN) l.isLt)
          (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hi8LeN) l.isLt)
          (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := as)
            (hasL.symm ▸ hi16LeN) l.isLt)
          (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := bs)
            (hbsL.symm ▸ hi16LeN) l.isLt))
    · fsteps_straight
      rename_i hAdd
      have hiEq : i.toNat = n16 := Nat.le_antisymm hiLe (hn16 ▸ hiGe0)
      have hInv8 : VecFmaDotInv 8 as bs n8 (fun l => lane 3 r l.val) i :=
        vecFmaTreeInv_to_dotInv_nL (sub_mod_double_le n.toNat 8)
          (hiEq ▸ halve_depth_le 8 (by decide) (Nat.le_trans (by decide : 16 ≤ 256) hn256))
          (vecFmaDotInv_halve (k := 3) hinv1 hAdd)
      refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64])
        (fun (k, acc, ()) => VecFmaDotInv 8 as bs n8 (fun l => lane 3 acc l.val) k)
        (fun (k, _, ()) => n8 - k.toNat)
        (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ hInv8)
        (fun J2 (k, acc, ()) hinv2 ih2 => ?_)
      have hkLe := hinv2.2.1; have hkMod := hinv2.2.2.1
      fguard => hkLt0 hkGe0
      · have hkLt : k.toNat < n8 := hn8 ▸ hkLt0
        have hk8LeN : k.toNat + 8 ≤ n.toNat :=
          Nat.le_trans (add_step_le_of_lt_mod hkLt hkMod hn8Mod) hn8Le
        fsteps_straight
        refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hasL.symm ▸ hk8LeN) hRa) ?_
        fsteps_straight
        refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hbsL.symm ▸ hk8LeN) hRb) ?_
        fsteps_straight
        rename_i hRel
        have hk8 : (k + 8#64).toNat = k.toNat + 8 :=
          bv64_add_toNat k 8 (add_lt_pow64_of_lt_n hk8LeN hn58)
        exact ih2 (k + 8#64, r, ())
          (by dsimp only; rw [hk8]; exact measure_sub_step (by decide) hkLt)
          (vecFmaDotInv_step1 (d := 3) (by decide) hkLt hn8Mod
            (lt_pow64_of_le_pow58 hn8Le hn58) hinv2 hRel
            (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hk8LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hk8LeN) l.isLt))
      · fsteps_straight
        rename_i s4 hs4 a01 ha01 a23 ha23 hs
        have hInv4 := vecFmaDotInv_halve (k := 2) (by rwa [pairLane_eq_lane_succ 2 acc]) hs4
        have hInv1 := vecFmaTreeInv4_hsum hInv4 ha01 ha23 hs
        exact hJtail r k (vecFmaTreeInv_to_fmaTailInv hn8Le hInv1 fun hkPos =>
          depth_add_three_le_of_mod8 hkMod hkPos)
  · fsteps_straight
    apply wp_unroll_group; intro Jt2 hJt2
    have hJtail2 : ∀ (s0 i0 : BitVec 64), FmaTailInv as bs n.toNat s0 i0 →
        Jt2 (s0, i0, ()) mem := fun s0 i0 h =>
      hJt2 (s0, i0, ()) mem (by fsteps_straight; exact hJtail s0 i0 h)
    clear hJt2
    fguard => hn128 _
    · -- Tier 2: `128 <= n < 256` (2x `v4f64` + 1x `v4f64`)
      let n8 := n.toNat - n.toNat % 8
      let n4 := n.toNat - n.toNat % 4
      have hn8 : (n &&& ~~~7#64).toNat = n8 :=
        bv64_and_not_pow2_sub1_toNat 3 (by decide) n
      have hn4 : (n &&& ~~~3#64).toNat = n4 :=
        bv64_and_not_pow2_sub1_toNat 2 (by decide) n
      have hn8Le : n8 ≤ n.toNat := Nat.sub_le _ _
      have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
      have hn8Mod : n8 % 8 = 0 := sub_mod_mod_zero n.toNat 8
      have hn4Mod : n4 % 4 = 0 := sub_mod_mod_zero n.toNat 4
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64])
        (fun (i, acc0, acc1, ()) => VecFmaDotInv 8 as bs n8 (pairLane 2 acc0 acc1) i)
        (fun (i, _, _, ()) => n8 - i.toNat)
        (fun J1 hJ1 => by
          fsteps_straight; apply hJ1; dsimp only
          rw [show pairLane 2 ((0, 0), 0, 0) ((0, 0), 0, 0) = fun _ => 0#64 from pairLane_zeroV4]
          exact vecFmaDotInv_init (by decide) as bs n8)
        (fun J1 (i, acc0, acc1, ()) hinv1 ih1 => ?_)
      have hiLe := hinv1.2.1; have hiMod := hinv1.2.2.1
      fguard => hiLt0 hiGe0
      · have hiLt : i.toNat < n8 := hn8 ▸ hiLt0
        have hi8LeN : i.toNat + 8 ≤ n.toNat :=
          Nat.le_trans (add_step_le_of_lt_mod hiLt hiMod hn8Mod) hn8Le
        have hi4LeN : i.toNat + 4 ≤ n.toNat :=
          Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) i.toNat) hi8LeN
        fsteps_straight
        refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hasL.symm ▸ hi4LeN) hRa) ?_
        fsteps_straight
        refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hbsL.symm ▸ hi4LeN) hRb) ?_
        fsteps_straight
        refine wp_ld (loadVal_vecF64_slice_off (d := 2) (k := 4) (by decide)
          (hasL.symm ▸ hi8LeN) hRa) ?_
        fsteps_straight
        refine wp_ld (loadVal_vecF64_slice_off (d := 2) (k := 4) (by decide)
          (hbsL.symm ▸ hi8LeN) hRb) ?_
        fsteps_straight
        rename_i acc0' hRel0 hRel1
        have hi8 : (i + 8#64).toNat = i.toNat + 8 :=
          bv64_add_toNat i 8 (add_lt_pow64_of_lt_n hi8LeN hn58)
        exact ih1 (i + 8#64, acc0', r, ())
          (by dsimp only; rw [hi8]; exact measure_sub_step (by decide) hiLt)
          (vecFmaDotInv_step2 (d := 2) (by decide) hiLt hn8Mod
            (lt_pow64_of_le_pow58 hn8Le hn58) hinv1 hRel0 hRel1
            (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hi4LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hi4LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := as)
              (hasL.symm ▸ hi8LeN) l.isLt)
            (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := bs)
              (hbsL.symm ▸ hi8LeN) l.isLt))
      · fsteps_straight
        rename_i hAdd
        have hiEq : i.toNat = n8 := Nat.le_antisymm hiLe (hn8 ▸ hiGe0)
        have hInv4 : VecFmaDotInv 4 as bs n4 (fun l => lane 2 r l.val) i :=
          vecFmaTreeInv_to_dotInv_nL (sub_mod_double_le n.toNat 4)
            (hiEq ▸ halve_depth_le 4 (by decide) (Nat.le_trans (by decide : 8 ≤ 128) hn128))
            (vecFmaDotInv_halve (k := 2) hinv1 hAdd)
        refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64])
          (fun (k, acc, ()) => VecFmaDotInv 4 as bs n4 (fun l => lane 2 acc l.val) k)
          (fun (k, _, ()) => n4 - k.toNat)
          (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ hInv4)
          (fun J2 (k, acc, ()) hinv2 ih2 => ?_)
        have hkLe := hinv2.2.1; have hkMod := hinv2.2.2.1
        fguard => hkLt0 hkGe0
        · have hkLt : k.toNat < n4 := hn4 ▸ hkLt0
          have hk4LeN : k.toNat + 4 ≤ n.toNat :=
            Nat.le_trans (add_step_le_of_lt_mod hkLt hkMod hn4Mod) hn4Le
          fsteps_straight
          refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hasL.symm ▸ hk4LeN) hRa) ?_
          fsteps_straight
          refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hbsL.symm ▸ hk4LeN) hRb) ?_
          fsteps_straight
          rename_i hRel
          have hk4 : (k + 4#64).toNat = k.toNat + 4 :=
            bv64_add_toNat k 4 (add_lt_pow64_of_lt_n hk4LeN hn58)
          exact ih2 (k + 4#64, r, ())
            (by dsimp only; rw [hk4]; exact measure_sub_step (by decide) hkLt)
            (vecFmaDotInv_step1 (d := 2) (by decide) hkLt hn4Mod
              (lt_pow64_of_le_pow58 hn4Le hn58) hinv2 hRel
              (fun l => lane_vecF64OfList_slice (hasL.symm ▸ hk4LeN) l.isLt)
              (fun l => lane_vecF64OfList_slice (hbsL.symm ▸ hk4LeN) l.isLt))
        · fsteps_straight
          rename_i a01 ha01 a23 ha23 hs
          exact hJtail2 r k (vecFmaTreeInv_to_fmaTailInv hn4Le
            (vecFmaTreeInv4_hsum hinv2 ha01 ha23 hs) fun hkPos =>
              depth_add_two_le_of_mod4 hkMod hkPos)
    · -- Tier 3: `n < 128` (4x scalar)
      let n4 := n.toNat - n.toNat % 4
      have hn4 : (n &&& ~~~3#64).toNat = n4 :=
        bv64_and_not_pow2_sub1_toNat 2 (by decide) n
      have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
      have hn4Mod : n4 % 4 = 0 := sub_mod_mod_zero n.toNat 4
      fsteps_straight
      refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64])
        (fun (i, s0, s1, s2, s3, ()) =>
          VecFmaDotInv 4 as bs n4 (fun l => lane 2 ((s0, s1), (s2, s3)) l.val) i)
        (fun (i, _, _, _, _, ()) => n4 - i.toNat)
        (fun J1 hJ1 => by
          fsteps_straight; apply hJ1; dsimp only
          exact lane2_zeroV4.symm ▸ vecFmaDotInv_init (by decide) as bs n4)
        (fun J1 (i, s0, s1, s2, s3, ()) hinv1 ih1 => ?_)
      have hiLe := hinv1.2.1; have hiMod := hinv1.2.2.1
      fguard => hiLt0 hiGe0
      · have hiLt : i.toNat < n4 := hn4 ▸ hiLt0
        have hi4LeN : i.toNat + 4 ≤ n.toNat :=
          Nat.le_trans (add_step_le_of_lt_mod hiLt hiMod hn4Mod) hn4Le
        have hi0Lt : i.toNat < n.toNat := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi4LeN
        have hi1Lt : i.toNat + 1 < n.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hi4LeN
        have hi2Lt : i.toNat + 2 < n.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hi4LeN
        have hi3Lt : i.toNat + 3 < n.toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hi4LeN
        have hi1_64 : i.toNat + 1 < 2 ^ 64 := lt_pow64_of_le_pow58 (Nat.le_of_lt hi1Lt) hn58
        have hi2_64 : i.toNat + 2 < 2 ^ 64 := lt_pow64_of_le_pow58 (Nat.le_of_lt hi2Lt) hn58
        have hi3_64 : i.toNat + 3 < 2 ^ 64 := lt_pow64_of_le_pow58 (Nat.le_of_lt hi3Lt) hn58
        fsteps_straight
        refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hi0Lt) hRa) ?_; fsteps_straight
        refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hi0Lt) hRb) ?_; fsteps_straight
        refine wp_ld (loadVal_f64_arr64_add (k := 1) hi1_64 (hasL.symm ▸ hi1Lt) hRa) ?_
        fsteps_straight
        refine wp_ld (loadVal_f64_arr64_add (k := 1) hi1_64 (hbsL.symm ▸ hi1Lt) hRb) ?_
        fsteps_straight
        refine wp_ld (loadVal_f64_arr64_add (k := 2) hi2_64 (hasL.symm ▸ hi2Lt) hRa) ?_
        fsteps_straight
        refine wp_ld (loadVal_f64_arr64_add (k := 2) hi2_64 (hbsL.symm ▸ hi2Lt) hRb) ?_
        fsteps_straight
        refine wp_ld (loadVal_f64_arr64_add (k := 3) hi3_64 (hasL.symm ▸ hi3Lt) hRa) ?_
        fsteps_straight
        refine wp_ld (loadVal_f64_arr64_add (k := 3) hi3_64 (hbsL.symm ▸ hi3Lt) hRb) ?_
        fsteps_straight
        rename_i s0' hs0' s1' hs1' s2' hs2' hs3'
        have hi4 : (i + 4#64).toNat = i.toNat + 4 :=
          bv64_add_toNat i 4 (add_lt_pow64_of_lt_n hi4LeN hn58)
        let va : Val (Ty.vec 2 f64) :=
          ((as[i.toNat]'(hasL.symm ▸ hi0Lt), as[i.toNat + 1]'(hasL.symm ▸ hi1Lt)),
           (as[i.toNat + 2]'(hasL.symm ▸ hi2Lt), as[i.toNat + 3]'(hasL.symm ▸ hi3Lt)))
        let vb : Val (Ty.vec 2 f64) :=
          ((bs[i.toNat]'(hbsL.symm ▸ hi0Lt), bs[i.toNat + 1]'(hbsL.symm ▸ hi1Lt)),
           (bs[i.toNat + 2]'(hbsL.symm ▸ hi2Lt), bs[i.toNat + 3]'(hbsL.symm ▸ hi3Lt)))
        have ha := lane2_quad _ _ _ _ (fun l => as.getD (i.toNat + l) 0#64)
          (getElem_eq_getD as 0#64 (hasL.symm ▸ hi0Lt) rfl)
          (getElem_eq_getD as 0#64 (hasL.symm ▸ hi1Lt) rfl)
          (getElem_eq_getD as 0#64 (hasL.symm ▸ hi2Lt) rfl)
          (getElem_eq_getD as 0#64 (hasL.symm ▸ hi3Lt) rfl)
        have hb := lane2_quad _ _ _ _ (fun l => bs.getD (i.toNat + l) 0#64)
          (getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi0Lt) rfl)
          (getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi1Lt) rfl)
          (getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi2Lt) rfl)
          (getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi3Lt) rfl)
        have hRel : vecFloatRel3 UnpackedFloat.fma 2 va vb ((s0, s1), (s2, s3))
            ((s0', s1'), (s2', r)) := ⟨⟨hs0', hs1'⟩, ⟨hs2', hs3'⟩⟩
        exact ih1 (i + 4#64, s0', s1', s2', r, ())
          (by dsimp only; rw [hi4]; exact measure_sub_step (by decide) hiLt)
          (vecFmaDotInv_step1 (d := 2) (by decide) hiLt hn4Mod
            (lt_pow64_of_le_pow58 hn4Le hn58) hinv1 hRel ha hb)
      · fsteps_straight
        rename_i s01 hs01 s23 hs23 hsInit
        exact hJtail2 r i (vecFmaTreeInv_to_fmaTailInv hn4Le
          (vecFmaTreeInv4_hsum hinv1 hs01 hs23 hsInit) fun hiPos =>
            depth_add_two_le_of_mod4 hiMod hiPos)

/-! ## 3. `iv_dot_and_norm_f64_wp` (3-Tier Vectorized Fused Dot + Self-Norm-Squared) -/

private c0_subexpr! ivDotAndNormTier1Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! ivDotAndNormTier2Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! ivDotAndNormTier3Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private theorem iv_dot_and_norm_tier1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64}
    {Jouter : Cont [f64, f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hn256 : 256 ≤ n.toNat)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail : ∀ (sInit a2Init iInit : BitVec 64),
      FmaTailInv as bs n.toNat sInit iInit →
      FmaTailInv as as n.toNat a2Init iInit →
      f64IsNonnegOrPosInfOrNaN a2Init →
      Jouter (sInit, a2Init, iInit, ()) mem) :
    wp Γ Q X (ivDotAndNormTier1Sub aPtr bPtr n (Jouter, ())) mem := by
  unfold ivDotAndNormTier1Sub
  let n16 := n.toNat - n.toNat % 16
  let n8 := n.toNat - n.toNat % 8
  have hn16 : (n &&& ~~~15#64).toNat = n16 :=
    bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8 : (n &&& ~~~7#64).toNat = n8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn16Le : n16 ≤ n.toNat := Nat.sub_le _ _
  have hn8Le : n8 ≤ n.toNat := Nat.sub_le _ _
  have hn16Mod : n16 % 16 = 0 := sub_mod_mod_zero n.toNat 16
  have hn8Mod : n8 % 8 = 0 := sub_mod_mod_zero n.toNat 8
  fsteps_straight
  refine wp_loop_inv_same
    (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64])
    (fun (i, vs0, vs1, vx0, vx1, ()) =>
      VecFmaDotInv 16 as bs n16 (pairLane 3 vs0 vs1) i ∧
      VecFmaDotInv 16 as as n16 (pairLane 3 vx0 vx1) i ∧
      VecFmaNonneg 3 vx0 ∧ VecFmaNonneg 3 vx1)
    (fun (i, _, _, _, _, ()) => n16 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1; dsimp only
      rw [show pairLane 3 (((0, 0), 0, 0), (0, 0), 0, 0)
          (((0, 0), 0, 0), (0, 0), 0, 0) = fun _ => 0#64 from pairLane_zeroV8]
      exact ⟨vecFmaDotInv_init (by decide) as bs n16,
        vecFmaDotInv_init (by decide) as as n16,
        vecFmaNonneg_zeroV8, vecFmaNonneg_zeroV8⟩)
    (fun J1 (i, vs0, vs1, vx0, vx1, ()) hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hSinv, hXinv, hnn0, hnn1⟩
  have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
  fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < n16 := hn16 ▸ hiLt0
    have hi16LeN : i.toNat + 16 ≤ n.toNat :=
      Nat.le_trans (add_step_le_of_lt_mod hiLt hiMod hn16Mod) hn16Le
    have hi8LeN : i.toNat + 8 ≤ n.toNat :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) i.toNat) hi16LeN
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hasL.symm ▸ hi8LeN) hRa) ?_
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hbsL.symm ▸ hi8LeN) hRb) ?_
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice_off (d := 3) (k := 8) (by decide)
      (hasL.symm ▸ hi16LeN) hRa) ?_
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice_off (d := 3) (k := 8) (by decide)
      (hbsL.symm ▸ hi16LeN) hRb) ?_
    fsteps_straight
    rename_i vs0' hS0 vx0' hX0 vs1' hS1 hX1
    have hi16 : (i + 16#64).toNat = i.toNat + 16 :=
      bv64_add_toNat i 16 (add_lt_pow64_of_lt_n hi16LeN hn58)
    have ha0 := fun l : Fin 8 =>
      lane_vecF64OfList_slice (d := 3) (i := i.toNat) (xs := as) (hasL.symm ▸ hi8LeN) l.isLt
    have hb0 := fun l : Fin 8 =>
      lane_vecF64OfList_slice (d := 3) (i := i.toNat) (xs := bs) (hbsL.symm ▸ hi8LeN) l.isLt
    have ha1 := fun l : Fin 8 =>
      lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := as) (hasL.symm ▸ hi16LeN) l.isLt
    have hb1 := fun l : Fin 8 =>
      lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8) (xs := bs) (hbsL.symm ▸ hi16LeN) l.isLt
    exact ih1 (i + 16#64, vs0', vs1', vx0', r, ())
      (by dsimp only; rw [hi16]; exact measure_sub_step (by decide) hiLt)
      ⟨vecFmaDotInv_step2 (d := 3) (by decide) hiLt hn16Mod
          (lt_pow64_of_le_pow58 hn16Le hn58) hSinv hS0 hS1 ha0 hb0 ha1 hb1,
        vecFmaDotInv_step2 (d := 3) (by decide) hiLt hn16Mod
          (lt_pow64_of_le_pow58 hn16Le hn58) hXinv hX0 hX1 ha0 ha0 ha1 ha1,
        vecFmaNonneg_step hnn0 hX0, vecFmaNonneg_step hnn1 hX1⟩
  · fsteps_straight
    rename_i vs hAddS hAddX
    have hiEq : i.toNat = n16 := Nat.le_antisymm hiLe (hn16 ▸ hiGe0)
    have hD8 : i.toNat / 16 + 1 ≤ i.toNat / 8 := by
      rw [hiEq]; exact halve_depth_le 8 (by decide) (Nat.le_trans (by decide : 16 ≤ 256) hn256)
    have hS8 : VecFmaDotInv 8 as bs n8 (fun l => lane 3 vs l.val) i :=
      vecFmaTreeInv_to_dotInv_nL (sub_mod_double_le n.toNat 8) hD8
        (vecFmaDotInv_halve (k := 3) hSinv hAddS)
    have hX8 : VecFmaDotInv 8 as as n8 (fun l => lane 3 r l.val) i :=
      vecFmaTreeInv_to_dotInv_nL (sub_mod_double_le n.toNat 8) hD8
        (vecFmaDotInv_halve (k := 3) hXinv hAddX)
    have hnn8 : VecFmaNonneg 3 r := vecFmaNonneg_halve hnn0 hnn1 hAddX
    refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64])
      (fun (k, vs, vx, ()) =>
        VecFmaDotInv 8 as bs n8 (fun l => lane 3 vs l.val) k ∧
        VecFmaDotInv 8 as as n8 (fun l => lane 3 vx l.val) k ∧
        VecFmaNonneg 3 vx)
      (fun (k, _, _, ()) => n8 - k.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ ⟨hS8, hX8, hnn8⟩)
      (fun J2 (k, vs, vx, ()) hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hS2, hX2, hnn2⟩
    have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
    fguard => hkLt0 hkGe0
    · have hkLt : k.toNat < n8 := hn8 ▸ hkLt0
      have hk8LeN : k.toNat + 8 ≤ n.toNat :=
        Nat.le_trans (add_step_le_of_lt_mod hkLt hkMod hn8Mod) hn8Le
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hasL.symm ▸ hk8LeN) hRa) ?_
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 3) (by decide) (hbsL.symm ▸ hk8LeN) hRb) ?_
      fsteps_straight
      rename_i vs' hSrel hXrel
      have hk8 : (k + 8#64).toNat = k.toNat + 8 :=
        bv64_add_toNat k 8 (add_lt_pow64_of_lt_n hk8LeN hn58)
      have ha := fun l : Fin 8 =>
        lane_vecF64OfList_slice (d := 3) (i := k.toNat) (xs := as) (hasL.symm ▸ hk8LeN) l.isLt
      have hb := fun l : Fin 8 =>
        lane_vecF64OfList_slice (d := 3) (i := k.toNat) (xs := bs) (hbsL.symm ▸ hk8LeN) l.isLt
      exact ih2 (k + 8#64, vs', r, ())
        (by dsimp only; rw [hk8]; exact measure_sub_step (by decide) hkLt)
        ⟨vecFmaDotInv_step1 (d := 3) (by decide) hkLt hn8Mod
            (lt_pow64_of_le_pow58 hn8Le hn58) hS2 hSrel ha hb,
          vecFmaDotInv_step1 (d := 3) (by decide) hkLt hn8Mod
            (lt_pow64_of_le_pow58 hn8Le hn58) hX2 hXrel ha ha,
          vecFmaNonneg_step hnn2 hXrel⟩
    · fsteps_straight
      rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
      have hS4 := vecFmaDotInv_halve (k := 2) (by rwa [pairLane_eq_lane_succ 2 vs]) hs4
      have hX4 := vecFmaDotInv_halve (k := 2) (by rwa [pairLane_eq_lane_succ 2 vx]) hx4
      have ⟨hlo, hhi⟩ := vecFmaNonneg_unpair hnn2
      exact hJtail sRes r k
        (vecFmaTreeInv_to_fmaTailInv hn8Le (vecFmaTreeInv4_hsum hS4 hsa01 hsa23 hsRes)
          fun hkPos => depth_add_three_le_of_mod8 hkMod hkPos)
        (vecFmaTreeInv_to_fmaTailInv hn8Le (vecFmaTreeInv4_hsum hX4 hxa01 hxa23 hxRes)
          fun hkPos => depth_add_three_le_of_mod8 hkMod hkPos)
        (vecFmaNonneg_hsum4 (vecFmaNonneg_halve hlo hhi hx4) hxa01 hxa23 hxRes)

private theorem iv_dot_and_norm_tier2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64}
    {Jinner : Cont [f64, f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hn128 : 128 ≤ n.toNat)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail2 : ∀ (sInit a2Init iInit : BitVec 64),
      FmaTailInv as bs n.toNat sInit iInit →
      FmaTailInv as as n.toNat a2Init iInit →
      f64IsNonnegOrPosInfOrNaN a2Init →
      Jinner (sInit, a2Init, iInit, ()) mem) :
    wp Γ Q X (ivDotAndNormTier2Sub aPtr bPtr n (Jinner, ())) mem := by
  unfold ivDotAndNormTier2Sub
  let n8 := n.toNat - n.toNat % 8
  let n4 := n.toNat - n.toNat % 4
  have hn8 : (n &&& ~~~7#64).toNat = n8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4 : (n &&& ~~~3#64).toNat = n4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  have hn8Le : n8 ≤ n.toNat := Nat.sub_le _ _
  have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
  have hn8Mod : n8 % 8 = 0 := sub_mod_mod_zero n.toNat 8
  have hn4Mod : n4 % 4 = 0 := sub_mod_mod_zero n.toNat 4
  fsteps_straight
  refine wp_loop_inv_same
    (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64])
    (fun (i, vs0, vs1, vx0, vx1, ()) =>
      VecFmaDotInv 8 as bs n8 (pairLane 2 vs0 vs1) i ∧
      VecFmaDotInv 8 as as n8 (pairLane 2 vx0 vx1) i ∧
      VecFmaNonneg 2 vx0 ∧ VecFmaNonneg 2 vx1)
    (fun (i, _, _, _, _, ()) => n8 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1; dsimp only
      rw [show pairLane 2 ((0, 0), 0, 0) ((0, 0), 0, 0) = fun _ => 0#64 from pairLane_zeroV4]
      exact ⟨vecFmaDotInv_init (by decide) as bs n8,
        vecFmaDotInv_init (by decide) as as n8,
        vecFmaNonneg_zeroV4, vecFmaNonneg_zeroV4⟩)
    (fun J1 (i, vs0, vs1, vx0, vx1, ()) hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hSinv, hXinv, hnn0, hnn1⟩
  have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
  fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < n8 := hn8 ▸ hiLt0
    have hi8LeN : i.toNat + 8 ≤ n.toNat :=
      Nat.le_trans (add_step_le_of_lt_mod hiLt hiMod hn8Mod) hn8Le
    have hi4LeN : i.toNat + 4 ≤ n.toNat :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) i.toNat) hi8LeN
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hasL.symm ▸ hi4LeN) hRa) ?_
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hbsL.symm ▸ hi4LeN) hRb) ?_
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice_off (d := 2) (k := 4) (by decide)
      (hasL.symm ▸ hi8LeN) hRa) ?_
    fsteps_straight
    refine wp_ld (loadVal_vecF64_slice_off (d := 2) (k := 4) (by decide)
      (hbsL.symm ▸ hi8LeN) hRb) ?_
    fsteps_straight
    rename_i vs0' hS0 vx0' hX0 vs1' hS1 hX1
    have hi8 : (i + 8#64).toNat = i.toNat + 8 :=
      bv64_add_toNat i 8 (add_lt_pow64_of_lt_n hi8LeN hn58)
    have ha0 := fun l : Fin 4 =>
      lane_vecF64OfList_slice (d := 2) (i := i.toNat) (xs := as) (hasL.symm ▸ hi4LeN) l.isLt
    have hb0 := fun l : Fin 4 =>
      lane_vecF64OfList_slice (d := 2) (i := i.toNat) (xs := bs) (hbsL.symm ▸ hi4LeN) l.isLt
    have ha1 := fun l : Fin 4 =>
      lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := as) (hasL.symm ▸ hi8LeN) l.isLt
    have hb1 := fun l : Fin 4 =>
      lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4) (xs := bs) (hbsL.symm ▸ hi8LeN) l.isLt
    exact ih1 (i + 8#64, vs0', vs1', vx0', r, ())
      (by dsimp only; rw [hi8]; exact measure_sub_step (by decide) hiLt)
      ⟨vecFmaDotInv_step2 (d := 2) (by decide) hiLt hn8Mod
          (lt_pow64_of_le_pow58 hn8Le hn58) hSinv hS0 hS1 ha0 hb0 ha1 hb1,
        vecFmaDotInv_step2 (d := 2) (by decide) hiLt hn8Mod
          (lt_pow64_of_le_pow58 hn8Le hn58) hXinv hX0 hX1 ha0 ha0 ha1 ha1,
        vecFmaNonneg_step hnn0 hX0, vecFmaNonneg_step hnn1 hX1⟩
  · fsteps_straight
    rename_i vs hAddS hAddX
    have hiEq : i.toNat = n8 := Nat.le_antisymm hiLe (hn8 ▸ hiGe0)
    have hD4 : i.toNat / 8 + 1 ≤ i.toNat / 4 := by
      rw [hiEq]; exact halve_depth_le 4 (by decide) (Nat.le_trans (by decide : 8 ≤ 128) hn128)
    have hS4 : VecFmaDotInv 4 as bs n4 (fun l => lane 2 vs l.val) i :=
      vecFmaTreeInv_to_dotInv_nL (sub_mod_double_le n.toNat 4) hD4
        (vecFmaDotInv_halve (k := 2) hSinv hAddS)
    have hX4 : VecFmaDotInv 4 as as n4 (fun l => lane 2 r l.val) i :=
      vecFmaTreeInv_to_dotInv_nL (sub_mod_double_le n.toNat 4) hD4
        (vecFmaDotInv_halve (k := 2) hXinv hAddX)
    have hnn4 : VecFmaNonneg 2 r := vecFmaNonneg_halve hnn0 hnn1 hAddX
    refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64])
      (fun (k, vs, vx, ()) =>
        VecFmaDotInv 4 as bs n4 (fun l => lane 2 vs l.val) k ∧
        VecFmaDotInv 4 as as n4 (fun l => lane 2 vx l.val) k ∧
        VecFmaNonneg 2 vx)
      (fun (k, _, _, ()) => n4 - k.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ ⟨hS4, hX4, hnn4⟩)
      (fun J2 (k, vs, vx, ()) hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hS2, hX2, hnn2⟩
    have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
    fguard => hkLt0 hkGe0
    · have hkLt : k.toNat < n4 := hn4 ▸ hkLt0
      have hk4LeN : k.toNat + 4 ≤ n.toNat :=
        Nat.le_trans (add_step_le_of_lt_mod hkLt hkMod hn4Mod) hn4Le
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hasL.symm ▸ hk4LeN) hRa) ?_
      fsteps_straight
      refine wp_ld (loadVal_vecF64_slice (d := 2) (by decide) (hbsL.symm ▸ hk4LeN) hRb) ?_
      fsteps_straight
      rename_i vs' hSrel hXrel
      have hk4 : (k + 4#64).toNat = k.toNat + 4 :=
        bv64_add_toNat k 4 (add_lt_pow64_of_lt_n hk4LeN hn58)
      have ha := fun l : Fin 4 =>
        lane_vecF64OfList_slice (d := 2) (i := k.toNat) (xs := as) (hasL.symm ▸ hk4LeN) l.isLt
      have hb := fun l : Fin 4 =>
        lane_vecF64OfList_slice (d := 2) (i := k.toNat) (xs := bs) (hbsL.symm ▸ hk4LeN) l.isLt
      exact ih2 (k + 4#64, vs', r, ())
        (by dsimp only; rw [hk4]; exact measure_sub_step (by decide) hkLt)
        ⟨vecFmaDotInv_step1 (d := 2) (by decide) hkLt hn4Mod
            (lt_pow64_of_le_pow58 hn4Le hn58) hS2 hSrel ha hb,
          vecFmaDotInv_step1 (d := 2) (by decide) hkLt hn4Mod
            (lt_pow64_of_le_pow58 hn4Le hn58) hX2 hXrel ha ha,
          vecFmaNonneg_step hnn2 hXrel⟩
    · fsteps_straight
      rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
      exact hJtail2 sRes r k
        (vecFmaTreeInv_to_fmaTailInv hn4Le (vecFmaTreeInv4_hsum hS2 hsa01 hsa23 hsRes)
          fun hkPos => depth_add_two_le_of_mod4 hkMod hkPos)
        (vecFmaTreeInv_to_fmaTailInv hn4Le (vecFmaTreeInv4_hsum hX2 hxa01 hxa23 hxRes)
          fun hkPos => depth_add_two_le_of_mod4 hkMod hkPos)
        (vecFmaNonneg_hsum4 hnn2 hxa01 hxa23 hxRes)

private theorem iv_dot_and_norm_tier3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {aPtr bPtr n : BitVec 64} {as bs : List (BitVec 64)}
    {Ra Rb : Mem 64 → Prop} {mem : Mem 64}
    {Jinner : Cont [f64, f64, i64]}
    (hasL : as.length = n.toNat) (hbsL : bs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hRa : (array64 aPtr as ⋆ Ra) mem) (hRb : (array64 bPtr bs ⋆ Rb) mem)
    (hJtail2 : ∀ (sInit a2Init iInit : BitVec 64),
      FmaTailInv as bs n.toNat sInit iInit →
      FmaTailInv as as n.toNat a2Init iInit →
      f64IsNonnegOrPosInfOrNaN a2Init →
      Jinner (sInit, a2Init, iInit, ()) mem) :
    wp Γ Q X (ivDotAndNormTier3Sub aPtr bPtr n (Jinner, ())) mem := by
  unfold ivDotAndNormTier3Sub
  let n4 := n.toNat - n.toNat % 4
  have hn4 : (n &&& ~~~3#64).toNat = n4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  have hn4Le : n4 ≤ n.toNat := Nat.sub_le _ _
  have hn4Mod : n4 % 4 = 0 := sub_mod_mod_zero n.toNat 4
  fsteps_straight
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64, f64, f64, f64, f64])
    (fun (i, s0, s1, s2, s3, x0, x1, x2, x3, ()) =>
      VecFmaDotInv 4 as bs n4 (fun l => lane 2 ((s0, s1), (s2, s3)) l.val) i ∧
      VecFmaDotInv 4 as as n4 (fun l => lane 2 ((x0, x1), (x2, x3)) l.val) i ∧
      VecFmaNonneg 2 ((x0, x1), (x2, x3)))
    (fun (i, _, _, _, _, _, _, _, _, ()) => n4 - i.toNat)
    (fun J1 hJ1 => by
      fsteps_straight; apply hJ1
      exact ⟨lane2_zeroV4.symm ▸ vecFmaDotInv_init (by decide) as bs n4,
        lane2_zeroV4.symm ▸ vecFmaDotInv_init (by decide) as as n4,
        vecFmaNonneg_zeroV4⟩)
    (fun J1 (i, s0, s1, s2, s3, x0, x1, x2, x3, ()) hinv1 ih1 => ?_)
  rcases hinv1 with ⟨hSinv, hXinv, hnn⟩
  have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
  fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < n4 := hn4 ▸ hiLt0
    have hi4LeN : i.toNat + 4 ≤ n.toNat :=
      Nat.le_trans (add_step_le_of_lt_mod hiLt hiMod hn4Mod) hn4Le
    have hi0Lt : i.toNat < n.toNat := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi4LeN
    have hi1Lt : i.toNat + 1 < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hi4LeN
    have hi2Lt : i.toNat + 2 < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hi4LeN
    have hi3Lt : i.toNat + 3 < n.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hi4LeN
    have hi1_64 : i.toNat + 1 < 2 ^ 64 := lt_pow64_of_le_pow58 (Nat.le_of_lt hi1Lt) hn58
    have hi2_64 : i.toNat + 2 < 2 ^ 64 := lt_pow64_of_le_pow58 (Nat.le_of_lt hi2Lt) hn58
    have hi3_64 : i.toNat + 3 < 2 ^ 64 := lt_pow64_of_le_pow58 (Nat.le_of_lt hi3Lt) hn58
    fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hi0Lt) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 1) hi1_64 (hasL.symm ▸ hi1Lt) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 2) hi2_64 (hasL.symm ▸ hi2Lt) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 3) hi3_64 (hasL.symm ▸ hi3Lt) hRa) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hi0Lt) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 1) hi1_64 (hbsL.symm ▸ hi1Lt) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 2) hi2_64 (hbsL.symm ▸ hi2Lt) hRb) ?_; fsteps_straight
    refine wp_ld (loadVal_f64_arr64_add (k := 3) hi3_64 (hbsL.symm ▸ hi3Lt) hRb) ?_; fsteps_straight
    rename_i s0' hs0' s1' hs1' s2' hs2' s3' hs3' x0' hx0' x1' hx1' x2' hx2' hx3'
    have hi4 : (i + 4#64).toNat = i.toNat + 4 :=
      bv64_add_toNat i 4 (add_lt_pow64_of_lt_n hi4LeN hn58)
    let va : Val (Ty.vec 2 f64) :=
      ((as[i.toNat]'(hasL.symm ▸ hi0Lt), as[i.toNat + 1]'(hasL.symm ▸ hi1Lt)),
       (as[i.toNat + 2]'(hasL.symm ▸ hi2Lt), as[i.toNat + 3]'(hasL.symm ▸ hi3Lt)))
    let vb : Val (Ty.vec 2 f64) :=
      ((bs[i.toNat]'(hbsL.symm ▸ hi0Lt), bs[i.toNat + 1]'(hbsL.symm ▸ hi1Lt)),
       (bs[i.toNat + 2]'(hbsL.symm ▸ hi2Lt), bs[i.toNat + 3]'(hbsL.symm ▸ hi3Lt)))
    have ha := lane2_quad _ _ _ _ (fun l => as.getD (i.toNat + l) 0#64)
      (getElem_eq_getD as 0#64 (hasL.symm ▸ hi0Lt) rfl)
      (getElem_eq_getD as 0#64 (hasL.symm ▸ hi1Lt) rfl)
      (getElem_eq_getD as 0#64 (hasL.symm ▸ hi2Lt) rfl)
      (getElem_eq_getD as 0#64 (hasL.symm ▸ hi3Lt) rfl)
    have hb := lane2_quad _ _ _ _ (fun l => bs.getD (i.toNat + l) 0#64)
      (getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi0Lt) rfl)
      (getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi1Lt) rfl)
      (getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi2Lt) rfl)
      (getElem_eq_getD bs 0#64 (hbsL.symm ▸ hi3Lt) rfl)
    have hSrel : vecFloatRel3 UnpackedFloat.fma 2 va vb ((s0, s1), (s2, s3))
        ((s0', s1'), (s2', s3')) := ⟨⟨hs0', hs1'⟩, ⟨hs2', hs3'⟩⟩
    have hXrel : vecFloatRel3 UnpackedFloat.fma 2 va va ((x0, x1), (x2, x3))
        ((x0', x1'), (x2', r)) := ⟨⟨hx0', hx1'⟩, ⟨hx2', hx3'⟩⟩
    exact ih1 (i + 4#64, s0', s1', s2', s3', x0', x1', x2', r, ())
      (by dsimp only; rw [hi4]; exact measure_sub_step (by decide) hiLt)
      ⟨vecFmaDotInv_step1 (d := 2) (by decide) hiLt hn4Mod
          (lt_pow64_of_le_pow58 hn4Le hn58) hSinv hSrel ha hb,
        vecFmaDotInv_step1 (d := 2) (by decide) hiLt hn4Mod
          (lt_pow64_of_le_pow58 hn4Le hn58) hXinv hXrel ha ha,
        vecFmaNonneg_step hnn hXrel⟩
  · fsteps_straight
    rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
    exact hJtail2 sInit r i
      (vecFmaTreeInv_to_fmaTailInv hn4Le (vecFmaTreeInv4_hsum hSinv hs01 hs23 hsInit)
        fun hiPos => depth_add_two_le_of_mod4 hiMod hiPos)
      (vecFmaTreeInv_to_fmaTailInv hn4Le (vecFmaTreeInv4_hsum hXinv hx01 hx23 ha2Init)
        fun hiPos => depth_add_two_le_of_mod4 hiMod hiPos)
      (vecFmaNonneg_hsum4 hnn hx01 hx23 ha2Init)

/-- `iv_dot_and_norm_f64` satisfies `ivDotAndNormF64Spec` (3-tier vectorized `v8f64`/`v4f64`/scalar
single-pass dot + self-norm-squared with free `a`-finiteness). -/
public theorem iv_dot_and_norm_f64_wp (Γ : Env) :
    ∀ xs m Q X, ivDotAndNormF64Spec xs m Q X → Func.wp Γ iv_dot_and_norm_f64_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, sPtr, a2Ptr, ⟨⟩⟩ mem Q X
    ⟨as, bs, s0, a20, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  unfold Func.wp iv_dot_and_norm_f64_body
  have hfail : ∀ m', (cell64 sPtr ivQNaNBits ⋆ cell64 a2Ptr ivPInfBits ⋆ R) m' →
      Q (false, ()) m' :=
    fun m' hm' => hQ false ivQNaNBits ivPInfBits m' hm' (fun h => nomatch h)
  fsteps_straight
  fguard => hnEq0 _
  · fsteps_straight
    have hn0 : n.toNat = 0 := by rw [hnEq0]; rfl
    refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
    refine hQ true 0#64 0#64 _ hm2 fun _ => ?_
    have hnoFin : ∀ i : Fin n.toNat, False := fun i =>
      Nat.not_lt_zero i.val (by rw [← hn0]; exact i.isLt)
    have hd0 : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
        (fun i : Fin n.toNat => f64ValRat (bs.getD i.val 0#64)) = 0 := by
      unfold dot
      rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => False.elim (hnoFin i)), hn0]; rfl
    have hn0' : normSq (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) = 0 := by
      unfold normSq
      rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => False.elim (hnoFin i)), hn0]; rfl
    have hAbs0 : finSum (fun i : Fin n.toNat =>
        (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) = 0 := by
      rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => False.elim (hnoFin i)), hn0]; rfl
    exact ⟨f64IsFinite_zero, f64IsFinite_zero, by rw [f64ValRat_zero]; decide,
      fun i => False.elim (hnoFin i),
      ⟨0, 0, Nat.zero_le _, by simp [hn0],
        by rw [hd0, hAbs0, f64ValRat_zero, ratPow_zero]; exact rat_zero_fma_err_le⟩,
      ⟨0, 0, Nat.zero_le _, by simp [hn0],
        by rw [hn0', f64ValRat_zero, ratPow_zero]; exact rat_zero_fma_err_le⟩⟩
  fsteps_straight
  fguard => _ _
  · fsteps_straight
    refine wp_st_cell64 sPtr s0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
    refine wp_st_cell64 a2Ptr a20 (fperm% hm1 : (cell64 a2Ptr a20 ⋆ (cell64 sPtr _ ⋆ R)) _) rfl
      fun _ hm2 => ?_; fsteps_straight
    exact hfail _ (fperm% hm2)
  fsteps_straight
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := extract_ab_mem hm hAB
  apply wp_unroll_group; intro J hJ
  have hJtail : ∀ (sInit a2Init iInit : BitVec 64),
      FmaTailInv as bs n.toNat sInit iInit →
      FmaTailInv as as n.toNat a2Init iInit →
      f64IsNonnegOrPosInfOrNaN a2Init →
      J (sInit, a2Init, iInit, ()) mem := by
    intro sInit a2Init iInit hTailS0 hTailX0 hnnInit
    apply hJ (sInit, a2Init, iInit, ()) mem
    fsteps_straight
    refine wp_loop_inv_same (ts := [f64, f64, i64])
      (fun (s, a2, k, ()) =>
        FmaTailInv as bs n.toNat s k ∧
        FmaTailInv as as n.toNat a2 k ∧
        f64IsNonnegOrPosInfOrNaN a2)
      (fun (_, _, k, ()) => n.toNat - k.toNat)
      (fun J2 hJ2 => by fsteps_straight; exact hJ2 _ ⟨hTailS0, hTailX0, hnnInit⟩)
      (fun J2 (s, a2, k, ()) hinv2 ih2 => ?_)
    rcases hinv2 with ⟨hST, hXT, hnnA2⟩
    have hkLe := hST.1
    fguard => hkLt hkGe
    · fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hasL.symm ▸ hkLt) hRa) ?_; fsteps_straight
      refine wp_ld (loadVal_f64_arr64_mul8 (hbsL.symm ▸ hkLt) hRb) ?_; fsteps_straight
      rename_i s' hs' ha2'
      have hk1 : (k + 1#64).toNat = k.toNat + 1 :=
        bv64_add1_toNat k (add_lt_pow64_of_lt_n hkLt hn58)
      rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hkLt) rfl,
        getElem_eq_getD bs 0#64 (hbsL.symm ▸ hkLt) rfl] at hs'
      rw [getElem_eq_getD as 0#64 (hasL.symm ▸ hkLt) rfl] at ha2'
      exact ih2 (s', r, k + 1#64, ())
        (by dsimp only; rw [hk1]; exact measure_sub_step (by decide) hkLt)
        ⟨fmaTailInv_step hkLt hn58 hST hs', fmaTailInv_step hkLt hn58 hXT ha2',
          f64Fma_self_nonneg_rel hnnA2 ha2'⟩
    · fsteps_straight
      apply wp_unroll_group; intro Jf hJf
      have hJfail : Jf () mem := by
        apply hJf () mem; fsteps_straight
        refine wp_st_cell64 sPtr s0 (sep3_assoc hm) rfl fun _ hm1 => ?_; fsteps_straight
        refine wp_st_cell64 a2Ptr a20 (fperm% hm1 : (cell64 a2Ptr a20 ⋆ (cell64 sPtr _ ⋆ R)) _) rfl
          fun _ hm2 => ?_; fsteps_straight
        exact hfail _ (fperm% hm2)
      clear hJf
      fguard => hsF0 _
      · fsteps_straight
        fguard => ha2F0 _
        · fsteps_straight
          refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
          have hkEq : k.toNat = n.toNat := Nat.le_antisymm hkLe hkGe
          have hsF : f64IsFinite s = true := (f64IsFinite_iff_expMask s).mpr hsF0
          have ha2F : f64IsFinite a2 = true := (f64IsFinite_iff_expMask a2).mpr ha2F0
          have ha2NN : 0 ≤ f64ValRat a2 := f64Nonneg_of_finite hnnA2 ha2F
          obtain ⟨hfinK, dS, cS, hdS, hcS, hbdS⟩ := hST.2 hsF
          obtain ⟨_, dX, cX, hdX, hcX, hbdX⟩ := hXT.2 ha2F
          rw [hkEq] at hdS hcS hbdS hfinK hdX hcX hbdX
          rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbdS hbdX
          rw [dot_self, normSq_eq_abs_prod] at hbdX
          exact hQ true s a2 _ hm2 fun _ =>
            ⟨hsF, ha2F, ha2NN, fun idx => hfinK idx.val idx.isLt,
              ⟨dS, cS, hdS, hcS, hbdS⟩, ⟨dX, cX, hdX, hcX, hbdX⟩⟩
        · exact hJfail
      · exact hJfail
  clear hJ
  fguard => hn256 _
  · fsplit_wp (iv_dot_and_norm_tier1_wp hasL hbsL hn58 hn256 hRa hRb hJtail)
  · fsteps_straight; apply wp_unroll_group; intro J2 hJ2
    have hJtail2 : ∀ (sInit a2Init iInit : BitVec 64),
        FmaTailInv as bs n.toNat sInit iInit →
        FmaTailInv as as n.toNat a2Init iInit →
        f64IsNonnegOrPosInfOrNaN a2Init →
        J2 (sInit, a2Init, iInit, ()) mem := fun sInit a2Init iInit hS hX hnn =>
      hJ2 (sInit, a2Init, iInit, ()) mem <| by
        fsteps_straight; exact hJtail sInit a2Init iInit hS hX hnn
    clear hJ2
    fguard => hn128 _
    · fsplit_wp (iv_dot_and_norm_tier2_wp hasL hbsL hn58 hn128 hRa hRb hJtail2)
    · fsplit_wp (iv_dot_and_norm_tier3_wp hasL hbsL hn58 hRa hRb hJtail2)

/-! ## 4. `iv_norm_dot_err_hi_wp` & `iv_norm_enclose_pair_wp` -/

/-- `iv_norm_dot_err_hi` satisfies `ivNormDotErrHiSpec`. -/
public theorem iv_norm_dot_err_hi_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, ivNormDotErrHiSpec xs m Q X → Func.wp Γ iv_norm_dot_err_hi_body xs m Q X := by
  rintro ⟨a2, inv1mcHi, ctHi, etaN, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp iv_norm_dot_err_hi_body
  fsteps_straight
  refine head_wp_call (vs := (a2, etaN, ())) rfl
    (hAddHi (a2, etaN, ()) mem _ X fun sum1 hSum1 => ?_)
  fsteps_straight
  refine head_wp_call (vs := (inv1mcHi, sum1, ())) rfl
    (hMulHi (inv1mcHi, sum1, ()) mem _ X fun a2Hi hA2Hi => ?_)
  fsteps_straight
  refine head_wp_call (vs := (a2Hi, ())) rfl
    (hSqrtHi (a2Hi, ()) mem _ X fun caHi hCaHi => ?_)
  fsteps_straight
  refine head_wp_call (vs := (ctHi, caHi, ())) rfl
    (hMulHi (ctHi, caHi, ()) mem _ X fun ctCa hCtCa => ?_)
  fsteps_straight
  refine head_wp_call (vs := (ctCa, etaN, ())) rfl
    (hAddHi (ctCa, etaN, ()) mem _ X fun errHi hErrHi => ?_)
  fsteps_straight
  refine hQ errHi fun hErrF hInvNN hCtNN => ?_
  obtain ⟨hCtCaF, _, hErrLe⟩ := hErrHi hErrF
  obtain ⟨_, hCaF, hCtCaLe⟩ := hCtCa hCtCaF
  obtain ⟨hA2HiF, _, hCaNN, hA2HiLe⟩ := hCaHi hCaF
  obtain ⟨_, hSum1F, hMulLe⟩ := hA2Hi hA2HiF
  obtain ⟨_, _, hSum1Le⟩ := hSum1 hSum1F
  have h1 := Rat.mul_le_mul_of_nonneg_left hSum1Le hInvNN
  exact ⟨caHi, hCaF, hCaNN, Rat.le_trans (Rat.le_trans h1 hMulLe) hA2HiLe,
    Rat.le_trans (Rat.add_le_add_right.mpr hCtCaLe) hErrLe⟩

/-- `iv_norm_enclose_pair` satisfies `ivNormEnclosePairSpec`. -/
public theorem iv_norm_enclose_pair_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiSpec) :
    ∀ xs m Q X, ivNormEnclosePairSpec xs m Q X → Func.wp Γ iv_norm_enclose_pair_body xs m Q X := by
  rintro ⟨inv1mcHi, ctHi, etaN, loPtr, hiPtr, ⟨⟩⟩ mem Q X ⟨s0, a20, R, hm, hQ⟩
  unfold Func.wp iv_norm_enclose_pair_body
  fsteps_straight
  refine wp_ld (loadVal_f64_cell64 (a := loPtr) (v := s0) (sep3_assoc hm)) ?_; fsteps_straight
  refine wp_ld (loadVal_f64_cell64 (a := hiPtr) (v := a20)
    (fperm% hm : (cell64 hiPtr a20 ⋆ (cell64 loPtr s0 ⋆ R)) _)) ?_; fsteps_straight
  refine head_wp_call (vs := (a20, inv1mcHi, ctHi, etaN, ())) rfl
    (hNormErr (a20, inv1mcHi, ctHi, etaN, ()) mem _ X fun errHi hErr => ?_)
  fsteps_straight
  refine head_wp_call (vs := (s0, errHi, ())) rfl
    (hSubLo (s0, errHi, ()) mem _ X fun vLo hvLo => ?_)
  fsteps_straight
  refine head_wp_call (vs := (s0, errHi, ())) rfl
    (hAddHi (s0, errHi, ()) mem _ X fun vHi hvHi => ?_)
  fsteps_straight
  fguard => hvLoF0 _
  · fsteps_straight
    fguard => hvHiF0 _
    · fsteps_straight
      refine wp_st_cell64_pair hm rfl rfl fun _ hm2 => ?_
      have hvLoF : f64IsFinite vLo = true := (f64IsFinite_iff_expMask vLo).mpr hvLoF0
      have hvHiF : f64IsFinite vHi = true := (f64IsFinite_iff_expMask vHi).mpr hvHiF0
      obtain ⟨_, hErrF, hloLe⟩ := hvLo hvLoF
      obtain ⟨_, _, hhiGe⟩ := hvHi hvHiF
      refine hQ true vLo vHi _ hm2 fun _ => ⟨hvLoF, hvHiF, fun hInvNN hCtNN => ?_⟩
      obtain ⟨ca, hcaF, hcaNN, hcaSq, herrLe⟩ := hErr hErrF hInvNN hCtNN
      exact ⟨errHi, ca, hErrF, hcaF, hcaNN, hcaSq, herrLe, hloLe, hhiGe⟩
    · fsteps_straight; exact hQ false s0 a20 mem hm (fun h => nomatch h)
  · fsteps_straight; exact hQ false s0 a20 mem hm (fun h => nomatch h)

end LeanQbe.T.Examples.NumOpt.Proofs.Iv64
