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

/-! ## 2b. Zero-`abs_s` Cauchy–Schwarz FMA Dot & Fused Dot+Norm Proofs (`<= std3`) -/

private theorem foldl_range_four_lanes (f : Nat → Rat) :
    ∀ q : Nat,
      (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 =
      ((List.range q).foldl (fun acc k => acc + f (4 * k)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 1)) 0) +
      ((List.range q).foldl (fun acc k => acc + f (4 * k + 2)) 0 +
       (List.range q).foldl (fun acc k => acc + f (4 * k + 3)) 0)
  | 0 => by simp; grind
  | q + 1 => by
    have h4 : 4 * (q + 1) = 4 * q + 4 := by omega
    rw [h4]
    have step : ∀ m : Nat,
        (List.range (m + 1)).foldl (fun acc i => acc + f i) 0 =
          (List.range m).foldl (fun acc i => acc + f i) 0 + f m := fun m => by
      rw [List.range_succ, List.foldl_append]; simp
    have hstep4 :
        (List.range (4 * q + 4)).foldl (fun acc i => acc + f i) 0 =
          (List.range (4 * q)).foldl (fun acc i => acc + f i) 0 +
            f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3) := by
      rw [show 4 * q + 4 = (4 * q + 3) + 1 by omega, step,
        show 4 * q + 3 = (4 * q + 2) + 1 by omega, step,
        show 4 * q + 2 = (4 * q + 1) + 1 by omega, step, step]
    rw [hstep4, foldl_range_four_lanes f q,
      List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    grind

private theorem fma_c_eta_step {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (by grind : 0 ≤ 1 + u)
  rw [show (1 + u) * ((k : Rat) * ratPow (1 + u) d) =
      (k : Rat) * ratPow (1 + u) (d + 1) by rw [ratPow_succ]; grind] at h2
  rw [Rat.natCast_add]; grind

private theorem fma_lane_step_sound {aBit bBit sOld sNew : BitVec 64}
    {E0 A0 c0 : Rat} {d0 : Nat}
    (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit) (unpackFloat .d sOld)) sNew)
    (hsNewF : f64IsFinite sNew = true)
    (hPrev : f64IsFinite sOld = true →
      (f64ValRat sOld - E0).abs ≤ (ratPow (1 + u64) d0 - 1) * A0 + c0 * eta64) :
    f64IsFinite aBit = true ∧ f64IsFinite bBit = true ∧ f64IsFinite sOld = true ∧
    (f64ValRat sNew - (E0 + f64ValRat aBit * f64ValRat bBit)).abs ≤
      (ratPow (1 + u64) (d0 + 1) - 1) * (A0 + (f64ValRat aBit * f64ValRat bBit).abs) +
      ((1 + u64) * c0 + 1) * eta64 := by
  have hsEq : sNew = f64Fma aBit bBit sOld := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
  obtain ⟨haF, hbF, hsOldF⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsNewF)
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hA0 hE0 (hPrev hsOldF)
    (hsEq ▸ ffma_mixedRnErr haF hbF hsOldF (hsEq ▸ hsNewF))
  exact ⟨haF, hbF, hsOldF, hstep⟩

private theorem fma_combine_tree_sound {s0 s1 s2 s3 s01 s23 s : BitVec 64}
    {q : Nat} {E0 E1 E2 E3 A0 A1 A2 A3 c0 c1 c2 c3 : Rat}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hE0 : E0.abs ≤ A0) (hE1 : E1.abs ≤ A1) (hE2 : E2.abs ≤ A2) (hE3 : E3.abs ≤ A3)
    (hs01 : s01 = f64Add s0 s1) (hs23 : s23 = f64Add s2 s3) (hs : s = f64Add s01 s23)
    (hsf : f64IsFinite s = true)
    (hL0 : (f64ValRat s0 - E0).abs ≤ (ratPow (1 + u64) q - 1) * A0 + c0 * eta64)
    (hL1 : (f64ValRat s1 - E1).abs ≤ (ratPow (1 + u64) q - 1) * A1 + c1 * eta64)
    (hL2 : (f64ValRat s2 - E2).abs ≤ (ratPow (1 + u64) q - 1) * A2 + c2 * eta64)
    (hL3 : (f64ValRat s3 - E3).abs ≤ (ratPow (1 + u64) q - 1) * A3 + c3 * eta64) :
    (f64ValRat s - ((E0 + E1) + (E2 + E3))).abs ≤
      (ratPow (1 + u64) (q + 2) - 1) * ((A0 + A1) + (A2 + A3)) +
      ((1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3))) * eta64 := by
  have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heta0 : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  rw [hs] at hsf; obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd hsf
  rw [hs01] at hs01f; obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd hs01f
  rw [hs23] at hs23f; obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd hs23f
  have hc01 := fmaAdd_combine_err hu0 heta0 hA0 hA1 hE0 hE1 hL0 hL1
    (hs01 ▸ fadd_exact_subnormal_relErr hs0f hs1f hs01f)
  have hc23 := fmaAdd_combine_err hu0 heta0 hA2 hA3 hE2 hE3 hL2 hL3
    (hs23 ▸ fadd_exact_subnormal_relErr hs2f hs3f hs23f)
  rw [Nat.max_self] at hc01 hc23
  have hcAll := fmaAdd_combine_err hu0 heta0 (by grind) (by grind)
    (Rat.le_trans (rat_abs_add_le E0 E1) (by grind))
    (Rat.le_trans (rat_abs_add_le E2 E3) (by grind)) hc01 hc23
    (hs ▸ fadd_exact_subnormal_relErr (hs01 ▸ hs01f) (hs23 ▸ hs23f) hsf)
  rw [Nat.max_self] at hcAll
  exact hcAll

private theorem fma_combine_c_eta_le {u : Rat} (hu : 0 ≤ u) {q : Nat} {c0 c1 c2 c3 : Rat}
    (h0 : c0 ≤ (q : Rat) * ratPow (1 + u) q) (h1 : c1 ≤ (q : Rat) * ratPow (1 + u) q)
    (h2 : c2 ≤ (q : Rat) * ratPow (1 + u) q) (h3 : c3 ≤ (q : Rat) * ratPow (1 + u) q) :
    (1 + u) * ((1 + u) * (c0 + c1) + (1 + u) * (c2 + c3)) ≤
      ((4 * q : Nat) : Rat) * ratPow (1 + u) (q + 2) := by
  have hsum : c0 + c1 + (c2 + c3) ≤ ((4 * q : Nat) : Rat) * ratPow (1 + u) q := by
    rw [Rat.natCast_mul]; grind
  have hm1 := Rat.mul_le_mul_of_nonneg_left hsum (by grind : 0 ≤ 1 + u)
  have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by grind : 0 ≤ 1 + u)
  rw [show ratPow (1 + u) (q + 2) = (1 + u) * ((1 + u) * ratPow (1 + u) q) by
    rw [ratPow_succ, ratPow_succ]]
  grind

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
  · have hnot : isFloatNaN .d sNew = false := by cases hb : isFloatNaN .d sNew <;> simp_all
    have heq : sNew = f64Fma a a sOld := (floatResultRel_eq_pack_of_not_nan hRel hnot).2
    rw [heq]; exact f64Fma_self_nonneg_closed a hsOld

private theorem f64Add_nonneg_rel {a b sNew : BitVec 64}
    (ha : f64IsNonnegOrPosInfOrNaN a) (hb : f64IsNonnegOrPosInfOrNaN b)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a) (unpackFloat .d b)) sNew) :
    f64IsNonnegOrPosInfOrNaN sNew := by
  by_cases hnan : isFloatNaN .d sNew = true
  · right; right
    unfold isFloatNaN at hnan
    cases hu : unpackFloat .d sNew <;> simp [UnpackedFloat.isNaN, hu] at hnan ⊢
  · have hnot : isFloatNaN .d sNew = false := by cases hb' : isFloatNaN .d sNew <;> simp_all
    have heq : sNew = f64Add a b := (floatResultRel_eq_pack_of_not_nan hRel hnot).2
    rw [heq]; exact f64Add_nonneg_closed ha hb

private theorem finSum_eq_rangeFold_prod {n : Nat} (as bs : List (BitVec 64)) :
    (List.range n).foldl
      (fun acc k => acc + f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) 0 =
      dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
          (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) := by
  unfold dot
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem finSum_eq_rangeFold_abs_prod {n : Nat} (as bs : List (BitVec 64)) :
    (List.range n).foldl
      (fun acc k => acc + (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) 0 =
      finSum (fun i : Fin n =>
        (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) := by
  exact (finSum_eq_foldl_range _ _ (fun _ => rfl)).symm

private theorem normSq_eq_abs_prod {n : Nat} (a : RVec n) :
    finSum (fun i : Fin n => (a i * a i).abs) = normSq a := by
  unfold normSq
  exact finSum_congr fun i => by rw [rat_abs_eq]; exact ite_eq_left (ratSq_nonneg (a i))

private theorem rangeFold_step_eq (f : Nat → Rat) (m : Nat) :
    (List.range (m + 1)).foldl (fun acc k => acc + f k) 0 =
      (List.range m).foldl (fun acc k => acc + f k) 0 + f m := by
  rw [List.range_succ, List.foldl_append]; simp

private theorem rangeFold_abs_le_sum (f : Nat → Rat) :
    ∀ k : Nat,
      0 ≤ (List.range k).foldl (fun acc i => acc + (f i).abs) 0 ∧
      ((List.range k).foldl (fun acc i => acc + f i) 0).abs ≤
        (List.range k).foldl (fun acc i => acc + (f i).abs) 0
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hnn, habs⟩ := rangeFold_abs_le_sum f k
    rw [rangeFold_step_eq, rangeFold_step_eq]
    have h1 := rat_abs_nonneg (f k)
    have h2 := rat_abs_add_le ((List.range k).foldl (fun acc i => acc + f i) 0) (f k)
    exact ⟨by grind, by grind⟩

private def fmaLoop4Inv (as bs : List (BitVec 64)) (n4 : Nat)
    (s0 s1 s2 s3 : BitVec 64) (i : BitVec 64) : Prop :=
  i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
  let q := i.toNat / 4
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  let faA : Nat → Rat := fun k => (fa k).abs
  let lanE (l : Nat) : Rat := (List.range q).foldl (fun acc k => acc + fa (4 * k + l)) 0
  let lanA (l : Nat) : Rat := (List.range q).foldl (fun acc k => acc + faA (4 * k + l)) 0
  (q = 0 → s0 = 0#64 ∧ s1 = 0#64 ∧ s2 = 0#64 ∧ s3 = 0#64) ∧
  (f64IsFinite s0 = true ∧ f64IsFinite s1 = true ∧
   f64IsFinite s2 = true ∧ f64IsFinite s3 = true →
    (∀ k, k < i.toNat →
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∃ c0 c1 c2 c3 : Rat,
      c0 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      c1 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      c2 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      c3 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      (f64ValRat s0 - lanE 0).abs ≤ (ratPow (1 + u64) q - 1) * lanA 0 + c0 * eta64 ∧
      (f64ValRat s1 - lanE 1).abs ≤ (ratPow (1 + u64) q - 1) * lanA 1 + c1 * eta64 ∧
      (f64ValRat s2 - lanE 2).abs ≤ (ratPow (1 + u64) q - 1) * lanA 2 + c2 * eta64 ∧
      (f64ValRat s3 - lanE 3).abs ≤ (ratPow (1 + u64) q - 1) * lanA 3 + c3 * eta64)

private def fmaTailInv (as bs : List (BitVec 64)) (n : Nat)
    (s : BitVec 64) (i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  let faA : Nat → Rat := fun k => (fa k).abs
  let E := (List.range i.toNat).foldl (fun acc k => acc + fa k) 0
  let A := (List.range i.toNat).foldl (fun acc k => acc + faA k) 0
  f64IsFinite s = true →
    (∀ k, k < i.toNat →
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∃ d c_eta, d ≤ i.toNat ∧ c_eta ≤ (i.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - E).abs ≤ (ratPow (1 + u64) d - 1) * A + c_eta * eta64

private theorem fmaLoop4Inv_step {as bs : List (BitVec 64)} {n n4 : Nat}
    {s0 s1 s2 s3 s0' s1' s2' s3' i : BitVec 64}
    (hn4 : n4 ≤ n) (hn4Mod : n4 % 4 = 0) (hiLt : i.toNat < n4) (hn58 : n < 2 ^ 58)
    (hinv : fmaLoop4Inv as bs n4 s0 s1 s2 s3 i)
    (hs0' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s0)) s0')
    (hs1' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 1) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 1) 0#64))
      (unpackFloat .d s1)) s1')
    (hs2' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 2) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 2) 0#64))
      (unpackFloat .d s2)) s2')
    (hs3' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 3) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 3) 0#64))
      (unpackFloat .d s3)) s3') :
    fmaLoop4Inv as bs n4 s0' s1' s2' s3' (i + 4#64) := by
  rcases hinv with ⟨hiLe, hiMod, hq0, hfinPrev⟩
  have hi4 : (i + 4#64).toNat = i.toNat + 4 :=
    bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
  have hqStep : (i + 4#64).toNat / 4 = i.toNat / 4 + 1 := by rw [hi4]; omega
  refine ⟨by rw [hi4]; omega, by rw [hi4]; omega, fun h => by rw [hqStep] at h; omega, ?_⟩
  rintro ⟨hf0', hf1', hf2', hf3'⟩
  have hf0 :=
    (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs0' hf0').2 ▸ hf0')).2.2
  have hf1 :=
    (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs1' hf1').2 ▸ hf1')).2.2
  have hf2 :=
    (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs2' hf2').2 ▸ hf2')).2.2
  have hf3 :=
    (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs3' hf3').2 ▸ hf3')).2.2
  obtain ⟨hfinK, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hL0, hL1, hL2, hL3⟩ :=
    hfinPrev ⟨hf0, hf1, hf2, hf3⟩
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by omega
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB0 := rangeFold_abs_le_sum (fun k => fa (4 * k)) q
  have hB1 := rangeFold_abs_le_sum (fun k => fa (4 * k + 1)) q
  have hB2 := rangeFold_abs_le_sum (fun k => fa (4 * k + 2)) q
  have hB3 := rangeFold_abs_le_sum (fun k => fa (4 * k + 3)) q
  have hS0 := fma_lane_step_sound hB0.1 hB0.2 hs0' hf0' (fun _ => hL0)
  have hS1 := fma_lane_step_sound hB1.1 hB1.2 hs1' hf1' (fun _ => hL1)
  have hS2 := fma_lane_step_sound hB2.1 hB2.2 hs2' hf2' (fun _ => hL2)
  have hS3 := fma_lane_step_sound hB3.1 hB3.2 hs3' hf3' (fun _ => hL3)
  refine ⟨fun k hk => ?_, (1 + u64) * c0 + 1, (1 + u64) * c1 + 1,
    (1 + u64) * c2 + 1, (1 + u64) * c3 + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hi4] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · have hcases : k = i.toNat ∨ k = i.toNat + 1 ∨ k = i.toNat + 2 ∨ k = i.toNat + 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨hS0.1, hS0.2.1⟩
      · exact ⟨hS1.1, hS1.2.1⟩
      · exact ⟨hS2.1, hS2.2.1⟩
      · exact ⟨hS3.1, hS3.2.1⟩
  · rw [hqStep]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc0
  · rw [hqStep]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc1
  · rw [hqStep]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc2
  · rw [hqStep]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc3
  · dsimp only; rw [hqStep, rangeFold_step_eq, rangeFold_step_eq, h4q]; exact hS0.2.2.2
  · dsimp only; rw [hqStep, rangeFold_step_eq, rangeFold_step_eq, h4q]; exact hS1.2.2.2
  · dsimp only; rw [hqStep, rangeFold_step_eq, rangeFold_step_eq, h4q]; exact hS2.2.2.2
  · dsimp only; rw [hqStep, rangeFold_step_eq, rangeFold_step_eq, h4q]; exact hS3.2.2.2

private theorem fmaLoop4Inv_combine {as bs : List (BitVec 64)} {n n4 : Nat}
    {s0 s1 s2 s3 s01 s23 s i : BitVec 64}
    (hn4 : n4 ≤ n) (hiEq : i.toNat = n4)
    (hinv : fmaLoop4Inv as bs n4 s0 s1 s2 s3 i)
    (hs01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d s1)) s01)
    (hs23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d s3)) s23)
    (hs : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s01) (unpackFloat .d s23)) s) :
    fmaTailInv as bs n s i := by
  rcases hinv with ⟨_, hiMod, hq0, hfinL⟩
  refine ⟨by omega, fun hsf => ?_⟩
  have hsEq : s = f64Add s01 s23 := (floatResultRel_eq_pack_of_finite hs hsf).2
  obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsf)
  have hs01Eq : s01 = f64Add s0 s1 := (floatResultRel_eq_pack_of_finite hs01 hs01f).2
  have hs23Eq : s23 = f64Add s2 s3 := (floatResultRel_eq_pack_of_finite hs23 hs23f).2
  obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd (hs01Eq ▸ hs01f)
  obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd (hs23Eq ▸ hs23f)
  obtain ⟨hfinK, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hL0, hL1, hL2, hL3⟩ :=
    hfinL ⟨hs0f, hs1f, hs2f, hs3f⟩
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by omega
  by_cases hqz : q = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hq0 hqz
    have hi0 : i.toNat = 0 := by omega
    have hs01z : s01 = 0#64 := hs01Eq.trans (by decide)
    have hs23z : s23 = 0#64 := hs23Eq.trans (by decide)
    have hsz : s = 0#64 := hsEq.trans (by rw [hs01z, hs23z]; decide)
    refine ⟨hfinK, 0, 0, Nat.zero_le _, by simp [hi0], ?_⟩
    rw [hi0, hsz]; simp [f64ValRat_zero, ratPow_zero]; grind
  · have hq1 : 1 ≤ q := by omega
    let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
    have hB0 := rangeFold_abs_le_sum (fun k => fa (4 * k)) q
    have hB1 := rangeFold_abs_le_sum (fun k => fa (4 * k + 1)) q
    have hB2 := rangeFold_abs_le_sum (fun k => fa (4 * k + 2)) q
    have hB3 := rangeFold_abs_le_sum (fun k => fa (4 * k + 3)) q
    have hcomb := fma_combine_tree_sound hB0.1 hB1.1 hB2.1 hB3.1 hB0.2 hB1.2 hB2.2 hB3.2
      hs01Eq hs23Eq hsEq hsf hL0 hL1 hL2 hL3
    have hcLe := fma_combine_c_eta_le (Rat.le_of_lt u64_pos) hc0 hc1 hc2 hc3
    refine ⟨hfinK, q + 2, (1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3)),
      by omega, by rw [← h4q]; exact hcLe, ?_⟩
    rw [← h4q, foldl_range_four_lanes fa q, foldl_range_four_lanes (fun k => (fa k).abs) q]
    exact hcomb

private theorem fmaTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : fmaTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    fmaTailInv as bs n s' (i + 1#64) := by
  rcases hinv with ⟨hiLe, hfinPrev⟩
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  refine ⟨by rw [hi1]; omega, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hfinPrev hsf
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := rangeFold_abs_le_sum fa i.toNat
  have hS := fma_lane_step_sound hB.1 hB.2 hs' hsf' (fun _ => hbd)
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, by rw [hi1]; omega,
    by rw [hi1]; exact fma_c_eta_step (Rat.le_of_lt u64_pos) hc, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := by omega
      exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_step_eq, rangeFold_step_eq]; exact hS.2.2.2

private abbrev zeroV4 : Val (Ty.vec 2 f64) := ((0#64, 0#64), (0#64, 0#64))
private abbrev zeroV8 : Val (Ty.vec 3 f64) := (zeroV4, zeroV4)

private theorem pairLane_zeroV8 : pairLane 3 zeroV8 zeroV8 = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hl => omega

private theorem pairLane_zeroV4 : pairLane 2 zeroV4 zeroV4 = fun _ => 0#64 := by
  funext ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | _ + 8, hl => omega

private theorem vecFmaNonneg_zeroV8 : VecFmaNonneg 3 zeroV8 := fun ⟨l, hl⟩ => by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact f64IsNonnegOrPosInfOrNaN_zero
  | _ + 8, hl => omega

private theorem vecFmaNonneg_zeroV4 : VecFmaNonneg 2 zeroV4 := fun ⟨l, hl⟩ => by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact f64IsNonnegOrPosInfOrNaN_zero
  | _ + 4, hl => omega

private theorem vecFmaNonneg_unpair {k : Nat} {v : Val (Ty.vec (k + 1) f64)}
    (hv : VecFmaNonneg (k + 1) v) : VecFmaNonneg k v.1 ∧ VecFmaNonneg k v.2 :=
  ⟨fun l => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simpa [lane, l.isLt] using hv ⟨l.val, by omega⟩,
   fun l => by
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hnot : ¬(2 ^ k + l.val < 2 ^ k) := by omega
    simpa [lane, hnot, Nat.add_sub_cancel_left] using hv ⟨2 ^ k + l.val, by omega⟩⟩

private theorem fmaLoop4Inv_init (as bs : List (BitVec 64)) (n4 : Nat) :
    fmaLoop4Inv as bs n4 0#64 0#64 0#64 0#64 0#64 :=
  ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨fun _ h => by simp at h, 0, 0, 0, 0, by simp, by simp, by simp, by simp,
      by simp [f64ValRat_zero, ratPow_zero]; grind,
      by simp [f64ValRat_zero, ratPow_zero]; grind,
      by simp [f64ValRat_zero, ratPow_zero]; grind,
      by simp [f64ValRat_zero, ratPow_zero]; grind⟩⟩

private theorem vecFmaTreeInv_to_dotInv_nL {L depth nL nL2 : Nat}
    {as bs : List (BitVec 64)} {laneVal : Fin L → BitVec 64} {i : BitVec 64}
    (hnL : nL ≤ nL2) (hd : depth ≤ i.toNat / L)
    (h : VecFmaTreeInv L depth as bs nL laneVal i) :
    VecFmaDotInv L as bs nL2 laneVal i := by
  have h1 := vecFmaTreeInv_mono hd h
  exact ⟨h1.1, Nat.le_trans h1.2.1 hnL, h1.2.2⟩

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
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
  sym =>
    fsteps_nogrp
    · -- `n == 0`
      tactic =>
        have hn0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        exact hQ true 0#64 0#64 _ (by framecalc) fun _ =>
          ⟨f64IsFinite_zero, f64IsFinite_zero, fun i => absurd i.isLt (by omega),
            fun _ => ⟨f64ValRat_zero, f64ValRat_zero⟩, fun h1 => absurd h1 (by omega)⟩
    · fstep
      ftactic =>
        have hJfail : J () mem := by
          apply hJ () mem
          sym =>
            fsteps_nogrp
            tactic => dsimp only [ivNInfBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)
        clear hJ
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hnPos : 1 ≤ n.toNat := by
              have hne : n ≠ 0#64 := by assumption
              have : n.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
              omega
            have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧
                (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
              rw [sep_iff] at hm
              rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
              obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
              exact ⟨⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Ra,
                sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩) (by ac_rfl)⟩,
                ⟨(cell64 loPtr lo0 ⋆ cell64 hiPtr hi0) ⋆ Rb,
                sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩) (by ac_rfl)⟩⟩
            obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
            have hJtail : ∀ (s0 i0 : BitVec 64), FmaTailInv as bs n.toNat s0 i0 →
                J (s0, i0, ()) mem := by
              intro s0 i0 hTail0
              apply hJ (s0, i0, ()) mem
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_loop_inv_same (ts := [f64, i64])
                    (fun (s, k, ()) => fmaTailInv as bs n.toNat s k)
                    (fun (_, k, ()) => n.toNat - k.toNat)
                    (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact hTail0)
                    (fun J2 (s, k, ()) hinv2 ih2 => ?_)
                  have hkLe := hinv2.1
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hkLt : k.toNat < n.toNat := by assumption
                        have hk1 := bv64_add1_toNat k (by omega)
                        rw [hk1]; omega
                    · tactic =>
                        rename_i hs'
                        have hkLt : k.toNat < n.toNat := by assumption
                        rw [getElem_eq_getD as 0#64 (by omega) rfl,
                          getElem_eq_getD bs 0#64 (by omega) rfl] at hs'
                        exact fmaTailInv_step hkLt hn58 hinv2 hs'
                    · fcall hSubLo; rename_i lo hLo
                      fsteps_nogrp
                      fcall hAddHi; rename_i hi hHi
                      fsteps_nogrp
                      fstep
                      ftactic =>
                        have hJfail2 : J () mem := by
                          apply hJ () mem
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              dsimp only [ivNInfBits, ivPInfBits] at hfail
                              exact hfail _ (by framecalc)
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            have hkEq : k.toNat = n.toNat := by omega
                            have hsF : f64IsFinite s = true :=
                              (f64IsFinite_iff_expMask s).mpr (by assumption)
                            have hloF : f64IsFinite lo = true :=
                              (f64IsFinite_iff_expMask lo).mpr (by assumption)
                            have hhiF : f64IsFinite hi = true :=
                              (f64IsFinite_iff_expMask hi).mpr (by assumption)
                            obtain ⟨_, _, hloLe⟩ := hLo hloF
                            obtain ⟨_, _, hhiGe⟩ := hHi hhiF
                            obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hinv2.2 hsF
                            rw [hkEq] at hd hc hbd hfinK
                            rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbd
                            refine hQ true lo hi _ (by framecalc) fun _ =>
                              ⟨hloF, hhiF, fun idx => hfinK idx.val idx.isLt,
                                fun h0 => absurd h0 (by omega),
                                fun _ ca cb nu_hi denom_lo coeff_hi eta_n hca0 hcb0 hca hcb
                                  hnu hden hdenPos hcoeff hetaN herr =>
                                  iv_dot_norm_fma_enclosure hd hca0 hcb0 hca hcb hc hbd
                                    hnu hden hdenPos hcoeff hetaN herr hloLe hhiGe⟩
                    · tactic =>
                        dsimp only [ivNInfBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)
            clear hJ
            sym =>
              fsteps_nogrp
              · -- Tier 1: `n >= 256` (2x `v8f64` + 1x `v8f64`)
                ftactic =>
                  have h256 : (256 : BitVec 64).toNat = 256 := rfl
                  have hn256 : 256 ≤ n.toNat := by omega
                  have hn16Eq : (n.toNat &&& 18446744073709551600) = n.toNat - n.toNat % 16 :=
                    bv64_and_not_pow2_sub1_toNat 4 (by decide) n
                  have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
                    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
                  let n16 := n.toNat - n.toNat % 16
                  let n8 := n.toNat - n.toNat % 8
                  refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64])
                    (fun (i, acc0, acc1, ()) =>
                      VecFmaDotInv 16 as bs n16 (pairLane 3 acc0 acc1) i)
                    (fun (i, _, _, ()) => n16 - i.toNat)
                    (fun J1 hJ1 => by
                      sym => fsteps_nogrp; tactic =>
                        rw [show pairLane 3 (((0, 0), 0, 0), (0, 0), 0, 0)
                            (((0, 0), 0, 0), (0, 0), 0, 0) = fun _ => 0#64 from pairLane_zeroV8]
                        exact vecFmaDotInv_init (by decide) as bs n16)
                    (fun J1 (i, acc0, acc1, ()) hinv1 ih1 => ?_)
                  have hiLe := hinv1.2.1; have hiMod := hinv1.2.2.1
                  have hiMul : i.toNat = 16 * (i.toNat / 16) := by omega
                  have hn16Mul : (n.toNat &&& 18446744073709551600) = 16 * (n.toNat / 16) := by
                    omega
                  have hn16Bound : 16 * (n.toNat / 16) ≤ n.toNat := by omega
                  sym =>
                    fsteps_nogrp
                    · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                      fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                      · tactic =>
                          have hiLt : i.toNat < n16 := by omega
                          have hi16 : (i + (16 : BitVec 64)).toNat = i.toNat + 16 :=
                            bv64_add_toNat i 16 (by change i.toNat + 16 < 2 ^ 64; omega)
                          rw [hi16]; omega
                      · tactic =>
                          rename_i acc0' hRel0 hRel1
                          have hiLt : i.toNat < n16 := by omega
                          exact vecFmaDotInv_step2 (d := 3) (by decide) hiLt (by omega) (by omega)
                            hinv1 hRel0 hRel1
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                            (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                            (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8)
                              (xs := as) (by omega) l.isLt)
                            (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8)
                              (xs := bs) (by omega) l.isLt)
                    · ftactic =>
                        rename_i hAdd
                        have hiEq : i.toNat = n16 := by omega
                        have hInv8 : VecFmaDotInv 8 as bs n8 (fun l => lane 3 r l.val) i :=
                          vecFmaTreeInv_to_dotInv_nL (by omega) (by omega)
                            (vecFmaDotInv_halve (k := 3) hinv1 hAdd)
                        refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64])
                          (fun (k, acc, ()) =>
                            VecFmaDotInv 8 as bs n8 (fun l => lane 3 acc l.val) k)
                          (fun (k, _, ()) => n8 - k.toNat)
                          (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact hInv8)
                          (fun J2 (k, acc, ()) hinv2 ih2 => ?_)
                        have hkLe := hinv2.2.1; have hkMod := hinv2.2.2.1
                        have hkMul : k.toNat = 8 * (k.toNat / 8) := by omega
                        have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (n.toNat / 8) := by
                          omega
                        have hn8Bound : 8 * (n.toNat / 8) ≤ n.toNat := by omega
                        sym =>
                          fsteps_nogrp
                          · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                            · tactic =>
                                have hkLt : k.toNat < n8 := by omega
                                have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
                                  bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
                                rw [hk8]; omega
                            · tactic =>
                                rename_i hRel
                                have hkLt : k.toNat < n8 := by omega
                                exact vecFmaDotInv_step1 (d := 3) (by decide) hkLt (by omega)
                                  (by omega) hinv2 hRel
                                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                          · tactic =>
                              rename_i s4 hs4 a01 ha01 a23 ha23 hs
                              have hkEq : k.toNat = n8 := by omega
                              have hInv4 := vecFmaDotInv_halve (k := 2)
                                (by rwa [pairLane_eq_lane_succ 2 acc]) hs4
                              have hInv1 := vecFmaTreeInv4_hsum hInv4 ha01 ha23 hs
                              exact vecFmaTreeInv_to_fmaTailInv (by omega) hInv1
                                (fun _ => by omega)
              · fstep
                ftactic =>
                  have hJtail2 : ∀ (s0 i0 : BitVec 64), FmaTailInv as bs n.toNat s0 i0 →
                      J (s0, i0, ()) mem := fun s0 i0 h =>
                    hJ (s0, i0, ()) mem (by sym => fsteps_nogrp; tactic => exact h)
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · -- Tier 2: `128 <= n < 256` (2x `v4f64` + 1x `v4f64`)
                      ftactic =>
                        have h128 : (128 : BitVec 64).toNat = 128 := rfl
                        have hn128 : 128 ≤ n.toNat := by omega
                        have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
                          bv64_and_not_pow2_sub1_toNat 3 (by decide) n
                        have hn4Eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
                          bv64_and_not_pow2_sub1_toNat 2 (by decide) n
                        let n8 := n.toNat - n.toNat % 8
                        let n4 := n.toNat - n.toNat % 4
                        refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64])
                          (fun (i, acc0, acc1, ()) =>
                            VecFmaDotInv 8 as bs n8 (pairLane 2 acc0 acc1) i)
                          (fun (i, _, _, ()) => n8 - i.toNat)
                          (fun J1 hJ1 => by
                            sym => fsteps_nogrp; tactic =>
                              rw [show pairLane 2 ((0, 0), 0, 0) ((0, 0), 0, 0) = fun _ => 0#64
                                from pairLane_zeroV4]
                              exact vecFmaDotInv_init (by decide) as bs n8)
                          (fun J1 (i, acc0, acc1, ()) hinv1 ih1 => ?_)
                        have hiLe := hinv1.2.1; have hiMod := hinv1.2.2.1
                        have hiMul : i.toNat = 8 * (i.toNat / 8) := by omega
                        have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (n.toNat / 8) := by
                          omega
                        have hn8Bound : 8 * (n.toNat / 8) ≤ n.toNat := by omega
                        sym =>
                          fsteps_nogrp
                          · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                            fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                            · tactic =>
                                have hiLt : i.toNat < n8 := by omega
                                have hi8 : (i + (8 : BitVec 64)).toNat = i.toNat + 8 :=
                                  bv64_add_toNat i 8 (by change i.toNat + 8 < 2 ^ 64; omega)
                                rw [hi8]; omega
                            · tactic =>
                                rename_i acc0' hRel0 hRel1
                                have hiLt : i.toNat < n8 := by omega
                                exact vecFmaDotInv_step2 (d := 2) (by decide) hiLt (by omega)
                                  (by omega) hinv1 hRel0 hRel1
                                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                                  (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4)
                                    (xs := as) (by omega) l.isLt)
                                  (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4)
                                    (xs := bs) (by omega) l.isLt)
                          · ftactic =>
                              rename_i hAdd
                              have hiEq : i.toNat = n8 := by omega
                              have hInv4 : VecFmaDotInv 4 as bs n4 (fun l => lane 2 r l.val) i :=
                                vecFmaTreeInv_to_dotInv_nL (by omega) (by omega)
                                  (vecFmaDotInv_halve (k := 2) hinv1 hAdd)
                              refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64])
                                (fun (k, acc, ()) =>
                                  VecFmaDotInv 4 as bs n4 (fun l => lane 2 acc l.val) k)
                                (fun (k, _, ()) => n4 - k.toNat)
                                (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact hInv4)
                                (fun J2 (k, acc, ()) hinv2 ih2 => ?_)
                              have hkLe := hinv2.2.1; have hkMod := hinv2.2.2.1
                              have hkMul : k.toNat = 4 * (k.toNat / 4) := by omega
                              have hn4Mul : (n.toNat &&& 18446744073709551612) =
                                  4 * (n.toNat / 4) := by omega
                              have hn4Bound : 4 * (n.toNat / 4) ≤ n.toNat := by omega
                              sym =>
                                fsteps_nogrp
                                · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                                  · tactic =>
                                      have hkLt : k.toNat < n4 := by omega
                                      have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
                                        bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                                      rw [hk4]; omega
                                  · tactic =>
                                      rename_i hRel
                                      have hkLt : k.toNat < n4 := by omega
                                      exact vecFmaDotInv_step1 (d := 2) (by decide) hkLt (by omega)
                                        (by omega) hinv2 hRel
                                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                                · tactic =>
                                    rename_i a01 ha01 a23 ha23 hs
                                    have hkEq : k.toNat = n4 := by omega
                                    have hInv1 := vecFmaTreeInv4_hsum hinv2 ha01 ha23 hs
                                    exact vecFmaTreeInv_to_fmaTailInv (by omega) hInv1
                                      (fun _ => by omega)
                    · -- Tier 3: `n < 128` (4x scalar)
                      ftactic =>
                        have hn4_eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
                          bv64_and_not_pow2_sub1_toNat 2 (by decide) n
                        let n4 := n.toNat - n.toNat % 4
                        refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64])
                          (fun (i, s0, s1, s2, s3, ()) => fmaLoop4Inv as bs n4 s0 s1 s2 s3 i)
                          (fun (i, _, _, _, _, ()) => n4 - i.toNat)
                          (fun J1 hJ1 => by
                            sym => fsteps_nogrp; tactic => exact fmaLoop4Inv_init as bs n4)
                          (fun J1 (i, s0, s1, s2, s3, ()) hinv1 ih1 => ?_)
                        have hiLe := hinv1.1; have hiMod := hinv1.2.1
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hiLt : i.toNat < n4 := by omega
                              have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
                                bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
                              rw [hi4]; omega
                          · tactic =>
                              rename_i s0' hs0' s1' hs1' s2' hs2' hs3'
                              have hiLt : i.toNat < n4 := by omega
                              have hi3 : i.toNat + 3 < n.toNat := by omega
                              rw [getElem_eq_getD as 0#64 (by omega) rfl,
                                getElem_eq_getD bs 0#64 (by omega) rfl] at hs0'
                              rw [getElem_eq_getD as 0#64 (by omega) rfl,
                                getElem_eq_getD bs 0#64 (by omega) rfl] at hs1'
                              rw [getElem_eq_getD as 0#64 (by omega) rfl,
                                getElem_eq_getD bs 0#64 (by omega) rfl] at hs2'
                              rw [getElem_eq_getD as 0#64 (by omega) rfl,
                                getElem_eq_getD bs 0#64 (by omega) rfl] at hs3'
                              exact fmaLoop4Inv_step (by omega) (by omega) hiLt hn58 hinv1
                                hs0' hs1' hs2' hs3'
                          · tactic =>
                              rename_i s01 hs01 s23 hs23 hsInit
                              have hiEq : i.toNat = n4 := by omega
                              exact fmaLoop4Inv_combine (by omega) hiEq hinv1 hs01 hs23 hsInit

private c0_subexpr! ivDotAndNormTier1Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! ivDotAndNormTier2Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! ivDotAndNormTier3Sub from iv_dot_and_norm_f64_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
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
  have hn16Eq : (n.toNat &&& 18446744073709551600) = n.toNat - n.toNat % 16 :=
    bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  let n16 := n.toNat - n.toNat % 16
  let n8 := n.toNat - n.toNat % 8
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same
        (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64])
        (fun (i, vs0, vs1, vx0, vx1, ()) =>
          VecFmaDotInv 16 as bs n16 (pairLane 3 vs0 vs1) i ∧
          VecFmaDotInv 16 as as n16 (pairLane 3 vx0 vx1) i ∧
          VecFmaNonneg 3 vx0 ∧ VecFmaNonneg 3 vx1)
        (fun (i, _, _, _, _, ()) => n16 - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic =>
            rw [show pairLane 3 (((0, 0), 0, 0), (0, 0), 0, 0)
                (((0, 0), 0, 0), (0, 0), 0, 0) = fun _ => 0#64 from pairLane_zeroV8]
            exact ⟨vecFmaDotInv_init (by decide) as bs n16,
              vecFmaDotInv_init (by decide) as as n16,
              vecFmaNonneg_zeroV8, vecFmaNonneg_zeroV8⟩)
        (fun J1 (i, vs0, vs1, vx0, vx1, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hSinv, hXinv, hnn0, hnn1⟩
      have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
      have hiMul : i.toNat = 16 * (i.toNat / 16) := by omega
      have hn16Mul : (n.toNat &&& 18446744073709551600) = 16 * (n.toNat / 16) := by omega
      have hn16Bound : 16 * (n.toNat / 16) ≤ n.toNat := by omega
      sym =>
        fsteps_nogrp
        · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
          fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < n16 := by omega
              have hi16 : (i + (16 : BitVec 64)).toNat = i.toNat + 16 :=
                bv64_add_toNat i 16 (by change i.toNat + 16 < 2 ^ 64; omega)
              rw [hi16]; omega
          · tactic =>
              rename_i vs0' hS0 vx0' hX0 vs1' hS1 hX1
              have hiLt : i.toNat < n16 := by omega
              exact ⟨vecFmaDotInv_step2 (d := 3) (by decide) hiLt (by omega) (by omega)
                  hSinv hS0 hS1
                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8)
                    (xs := as) (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8)
                    (xs := bs) (by omega) l.isLt),
                vecFmaDotInv_step2 (d := 3) (by decide) hiLt (by omega) (by omega)
                  hXinv hX0 hX1
                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8)
                    (xs := as) (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (d := 3) (i := i.toNat + 8)
                    (xs := as) (by omega) l.isLt),
                vecFmaNonneg_step hnn0 hX0, vecFmaNonneg_step hnn1 hX1⟩
        · ftactic =>
            rename_i vs hAddS hAddX
            have hiEq : i.toNat = n16 := by omega
            have hS8 : VecFmaDotInv 8 as bs n8 (fun l => lane 3 vs l.val) i :=
              vecFmaTreeInv_to_dotInv_nL (by omega) (by omega)
                (vecFmaDotInv_halve (k := 3) hSinv hAddS)
            have hX8 : VecFmaDotInv 8 as as n8 (fun l => lane 3 r l.val) i :=
              vecFmaTreeInv_to_dotInv_nL (by omega) (by omega)
                (vecFmaDotInv_halve (k := 3) hXinv hAddX)
            have hnn8 : VecFmaNonneg 3 r := vecFmaNonneg_halve hnn0 hnn1 hAddX
            refine wp_loop_inv_same (ts := [i64, Ty.vec 3 f64, Ty.vec 3 f64])
              (fun (k, vs, vx, ()) =>
                VecFmaDotInv 8 as bs n8 (fun l => lane 3 vs l.val) k ∧
                VecFmaDotInv 8 as as n8 (fun l => lane 3 vx l.val) k ∧
                VecFmaNonneg 3 vx)
              (fun (k, _, _, ()) => n8 - k.toNat)
              (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact ⟨hS8, hX8, hnn8⟩)
              (fun J2 (k, vs, vx, ()) hinv2 ih2 => ?_)
            rcases hinv2 with ⟨hS2, hX2, hnn2⟩
            have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
            have hkMul : k.toNat = 8 * (k.toNat / 8) := by omega
            have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (n.toNat / 8) := by omega
            have hn8Bound : 8 * (n.toNat / 8) ≤ n.toNat := by omega
            sym =>
              fsteps_nogrp
              · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                · tactic =>
                    have hkLt : k.toNat < n8 := by omega
                    have hk8 : (k + (8 : BitVec 64)).toNat = k.toNat + 8 :=
                      bv64_add_toNat k 8 (by change k.toNat + 8 < 2 ^ 64; omega)
                    rw [hk8]; omega
                · tactic =>
                    rename_i vs' hSrel hXrel
                    have hkLt : k.toNat < n8 := by omega
                    exact ⟨vecFmaDotInv_step1 (d := 3) (by decide) hkLt (by omega) (by omega)
                        hS2 hSrel
                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt),
                      vecFmaDotInv_step1 (d := 3) (by decide) hkLt (by omega) (by omega)
                        hX2 hXrel
                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt),
                      vecFmaNonneg_step hnn2 hXrel⟩
              · tactic =>
                  rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes
                    x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n8 := by omega
                  have hS4 := vecFmaDotInv_halve (k := 2)
                    (by rwa [pairLane_eq_lane_succ 2 vs]) hs4
                  exact vecFmaTreeInv_to_fmaTailInv (by omega)
                    (vecFmaTreeInv4_hsum hS4 hsa01 hsa23 hsRes) (fun _ => by omega)
              · tactic =>
                  rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes
                    x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n8 := by omega
                  have hX4 := vecFmaDotInv_halve (k := 2)
                    (by rwa [pairLane_eq_lane_succ 2 vx]) hx4
                  exact vecFmaTreeInv_to_fmaTailInv (by omega)
                    (vecFmaTreeInv4_hsum hX4 hxa01 hxa23 hxRes) (fun _ => by omega)
              · tactic =>
                  rename_i s4 hs4 sa01 hsa01 sa23 hsa23 sRes hsRes
                    x4 hx4 xa01 hxa01 xa23 hxa23 hxRes
                  have ⟨hlo, hhi⟩ := vecFmaNonneg_unpair hnn2
                  exact vecFmaNonneg_hsum4 (vecFmaNonneg_halve hlo hhi hx4) hxa01 hxa23 hxRes

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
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
  have hn8Eq : (n.toNat &&& 18446744073709551608) = n.toNat - n.toNat % 8 :=
    bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  have hn4Eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n8 := n.toNat - n.toNat % 8
  let n4 := n.toNat - n.toNat % 4
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same
        (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64])
        (fun (i, vs0, vs1, vx0, vx1, ()) =>
          VecFmaDotInv 8 as bs n8 (pairLane 2 vs0 vs1) i ∧
          VecFmaDotInv 8 as as n8 (pairLane 2 vx0 vx1) i ∧
          VecFmaNonneg 2 vx0 ∧ VecFmaNonneg 2 vx1)
        (fun (i, _, _, _, _, ()) => n8 - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic =>
            rw [show pairLane 2 ((0, 0), 0, 0) ((0, 0), 0, 0) = fun _ => 0#64
              from pairLane_zeroV4]
            exact ⟨vecFmaDotInv_init (by decide) as bs n8,
              vecFmaDotInv_init (by decide) as as n8,
              vecFmaNonneg_zeroV4, vecFmaNonneg_zeroV4⟩)
        (fun J1 (i, vs0, vs1, vx0, vx1, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hSinv, hXinv, hnn0, hnn1⟩
      have hiLe := hSinv.2.1; have hiMod := hSinv.2.2.1
      have hiMul : i.toNat = 8 * (i.toNat / 8) := by omega
      have hn8Mul : (n.toNat &&& 18446744073709551608) = 8 * (n.toNat / 8) := by omega
      have hn8Bound : 8 * (n.toNat / 8) ≤ n.toNat := by omega
      sym =>
        fsteps_nogrp
        · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
          fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < n8 := by omega
              have hi8 : (i + (8 : BitVec 64)).toNat = i.toNat + 8 :=
                bv64_add_toNat i 8 (by change i.toNat + 8 < 2 ^ 64; omega)
              rw [hi8]; omega
          · tactic =>
              rename_i vs0' hS0 vx0' hX0 vs1' hS1 hX1
              have hiLt : i.toNat < n8 := by omega
              exact ⟨vecFmaDotInv_step2 (d := 2) (by decide) hiLt (by omega) (by omega)
                  hSinv hS0 hS1
                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4)
                    (xs := as) (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4)
                    (xs := bs) (by omega) l.isLt),
                vecFmaDotInv_step2 (d := 2) (by decide) hiLt (by omega) (by omega)
                  hXinv hX0 hX1
                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4)
                    (xs := as) (by omega) l.isLt)
                  (fun l => lane_vecF64OfList_slice (d := 2) (i := i.toNat + 4)
                    (xs := as) (by omega) l.isLt),
                vecFmaNonneg_step hnn0 hX0, vecFmaNonneg_step hnn1 hX1⟩
        · ftactic =>
            rename_i vs hAddS hAddX
            have hiEq : i.toNat = n8 := by omega
            have hS4 : VecFmaDotInv 4 as bs n4 (fun l => lane 2 vs l.val) i :=
              vecFmaTreeInv_to_dotInv_nL (by omega) (by omega)
                (vecFmaDotInv_halve (k := 2) hSinv hAddS)
            have hX4 : VecFmaDotInv 4 as as n4 (fun l => lane 2 r l.val) i :=
              vecFmaTreeInv_to_dotInv_nL (by omega) (by omega)
                (vecFmaDotInv_halve (k := 2) hXinv hAddX)
            have hnn4 : VecFmaNonneg 2 r := vecFmaNonneg_halve hnn0 hnn1 hAddX
            refine wp_loop_inv_same (ts := [i64, Ty.vec 2 f64, Ty.vec 2 f64])
              (fun (k, vs, vx, ()) =>
                VecFmaDotInv 4 as bs n4 (fun l => lane 2 vs l.val) k ∧
                VecFmaDotInv 4 as as n4 (fun l => lane 2 vx l.val) k ∧
                VecFmaNonneg 2 vx)
              (fun (k, _, _, ()) => n4 - k.toNat)
              (fun J2 hJ2 => by sym => fsteps_nogrp; tactic => exact ⟨hS4, hX4, hnn4⟩)
              (fun J2 (k, vs, vx, ()) hinv2 ih2 => ?_)
            rcases hinv2 with ⟨hS2, hX2, hnn2⟩
            have hkLe := hS2.2.1; have hkMod := hS2.2.2.1
            have hkMul : k.toNat = 4 * (k.toNat / 4) := by omega
            have hn4Mul : (n.toNat &&& 18446744073709551612) = 4 * (n.toNat / 4) := by omega
            have hn4Bound : 4 * (n.toNat / 4) ≤ n.toNat := by omega
            sym =>
              fsteps_nogrp
              · fstep using hRa; fsteps_nogrp; fstep using hRb; fsteps_nogrp
                · tactic =>
                    have hkLt : k.toNat < n4 := by omega
                    have hk4 : (k + (4 : BitVec 64)).toNat = k.toNat + 4 :=
                      bv64_add_toNat k 4 (by change k.toNat + 4 < 2 ^ 64; omega)
                    rw [hk4]; omega
                · tactic =>
                    rename_i vs' hSrel hXrel
                    have hkLt : k.toNat < n4 := by omega
                    exact ⟨vecFmaDotInv_step1 (d := 2) (by decide) hkLt (by omega)
                        (by omega) hS2 hSrel
                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt),
                      vecFmaDotInv_step1 (d := 2) (by decide) hkLt (by omega)
                        (by omega) hX2 hXrel
                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt)
                        (fun l => lane_vecF64OfList_slice (by omega) l.isLt),
                      vecFmaNonneg_step hnn2 hXrel⟩
              · tactic =>
                  rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n4 := by omega
                  exact vecFmaTreeInv_to_fmaTailInv (by omega)
                    (vecFmaTreeInv4_hsum hS2 hsa01 hsa23 hsRes) (fun _ => by omega)
              · tactic =>
                  rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
                  have hkEq : k.toNat = n4 := by omega
                  exact vecFmaTreeInv_to_fmaTailInv (by omega)
                    (vecFmaTreeInv4_hsum hX2 hxa01 hxa23 hxRes) (fun _ => by omega)
              · tactic =>
                  rename_i sa01 hsa01 sa23 hsa23 sRes hsRes xa01 hxa01 xa23 hxa23 hxRes
                  exact vecFmaNonneg_hsum4 hnn2 hxa01 hxa23 hxRes

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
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
  have hn4_eq : (n.toNat &&& 18446744073709551612) = n.toNat - n.toNat % 4 :=
    bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  let n4 := n.toNat - n.toNat % 4
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64, f64, f64, f64, f64, f64, f64, f64, f64])
        (fun (i, s0, s1, s2, s3, x0, x1, x2, x3, ()) =>
          fmaLoop4Inv as bs n4 s0 s1 s2 s3 i ∧
          fmaLoop4Inv as as n4 x0 x1 x2 x3 i ∧
          f64IsNonnegOrPosInfOrNaN x0 ∧ f64IsNonnegOrPosInfOrNaN x1 ∧
          f64IsNonnegOrPosInfOrNaN x2 ∧ f64IsNonnegOrPosInfOrNaN x3)
        (fun (i, _, _, _, _, _, _, _, _, ()) => n4 - i.toNat)
        (fun J1 hJ1 => by
          sym => fsteps_nogrp; tactic =>
            exact ⟨fmaLoop4Inv_init as bs n4, fmaLoop4Inv_init as as n4,
              f64IsNonnegOrPosInfOrNaN_zero, f64IsNonnegOrPosInfOrNaN_zero,
              f64IsNonnegOrPosInfOrNaN_zero, f64IsNonnegOrPosInfOrNaN_zero⟩)
        (fun J1 (i, s0, s1, s2, s3, x0, x1, x2, x3, ()) hinv1 ih1 => ?_)
      rcases hinv1 with ⟨hSinv, hXinv, hnn0, hnn1, hnn2, hnn3⟩
      have hiLe := hSinv.1; have hiMod := hSinv.2.1
      sym =>
        fsteps_nogrp
        · tactic =>
            have hiLt : i.toNat < n4 := by omega
            have hi4 : (i + (4 : BitVec 64)).toNat = i.toNat + 4 :=
              bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
            rw [hi4]; omega
        · tactic =>
            rename_i s0' hs0' s1' hs1' s2' hs2' s3' hs3' x0' hx0' x1' hx1' x2' hx2' hx3'
            have hiLt : i.toNat < n4 := by omega
            have hi3 : i.toNat + 3 < n.toNat := by omega
            rw [getElem_eq_getD as 0#64 (by omega) rfl,
              getElem_eq_getD bs 0#64 (by omega) rfl] at hs0'
            rw [getElem_eq_getD as 0#64 (by omega) rfl,
              getElem_eq_getD bs 0#64 (by omega) rfl] at hs1'
            rw [getElem_eq_getD as 0#64 (by omega) rfl,
              getElem_eq_getD bs 0#64 (by omega) rfl] at hs2'
            rw [getElem_eq_getD as 0#64 (by omega) rfl,
              getElem_eq_getD bs 0#64 (by omega) rfl] at hs3'
            rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx0'
            rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx1'
            rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx2'
            rw [getElem_eq_getD as 0#64 (by omega) rfl] at hx3'
            exact ⟨fmaLoop4Inv_step (by omega) (by omega) hiLt hn58 hSinv
                hs0' hs1' hs2' hs3',
              fmaLoop4Inv_step (by omega) (by omega) hiLt hn58 hXinv hx0' hx1' hx2' hx3',
              f64Fma_self_nonneg_rel hnn0 hx0', f64Fma_self_nonneg_rel hnn1 hx1',
              f64Fma_self_nonneg_rel hnn2 hx2', f64Fma_self_nonneg_rel hnn3 hx3'⟩
        · tactic =>
            rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
            have hiEq : i.toNat = n4 := by omega
            exact fmaLoop4Inv_combine (n := n.toNat) (by omega) hiEq hSinv hs01 hs23 hsInit
        · tactic =>
            rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
            have hiEq : i.toNat = n4 := by omega
            exact fmaLoop4Inv_combine (n := n.toNat) (by omega) hiEq hXinv hx01 hx23 ha2Init
        · tactic =>
            rename_i s01 hs01 s23 hs23 sInit hsInit x01 hx01 x23 hx23 ha2Init
            exact f64Add_nonneg_rel (f64Add_nonneg_rel hnn0 hnn1 hx01)
              (f64Add_nonneg_rel hnn2 hnn3 hx23) ha2Init

set_option framecalc.normIdx true in
set_option maxHeartbeats 400000 in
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
  sym =>
    fsteps_nogrp
    · -- `n == 0`
      tactic =>
        have hn0 : n.toNat = 0 := by rw [show n = 0#64 from by assumption]; rfl
        refine hQ true 0#64 0#64 _ (by framecalc) fun _ => ?_
        have hd0 : dot (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64))
            (fun i : Fin n.toNat => f64ValRat (bs.getD i.val 0#64)) = 0 := by
          unfold dot
          rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => absurd i.isLt (by omega)), hn0]; rfl
        have hn0' : normSq (fun i : Fin n.toNat => f64ValRat (as.getD i.val 0#64)) = 0 := by
          unfold normSq
          rw [finSum_eq_foldl_range _ (fun _ => 0) (fun i => absurd i.isLt (by omega)), hn0]; rfl
        exact ⟨f64IsFinite_zero, f64IsFinite_zero, by rw [f64ValRat_zero]; decide,
          fun i => absurd i.isLt (by omega),
          ⟨0, 0, Nat.zero_le _, by simp [hn0],
            by rw [hd0, f64ValRat_zero]; simp [ratPow_zero]; grind⟩,
          ⟨0, 0, Nat.zero_le _, by simp [hn0],
            by rw [hn0', f64ValRat_zero]; simp [ratPow_zero]; grind⟩⟩
    · tactic => dsimp only [ivQNaNBits, ivPInfBits] at hfail; exact hfail _ (by framecalc)
    · fstep
      ftactic =>
        have hAB_m : (∃ Ra, (array64 aPtr as ⋆ Ra) mem) ∧ (∃ Rb, (array64 bPtr bs ⋆ Rb) mem) := by
          rw [sep_iff] at hm
          rcases hm with ⟨m1, m2, rfl, hdisj, h1, h2⟩
          obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB m2 h2
          exact ⟨⟨(cell64 sPtr s0 ⋆ cell64 a2Ptr a20) ⋆ Ra,
            sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRa⟩) (by ac_rfl)⟩,
            ⟨(cell64 sPtr s0 ⋆ cell64 a2Ptr a20) ⋆ Rb,
            sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, h1, hRb⟩) (by ac_rfl)⟩⟩
        obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB_m
        have hJtail : ∀ (sInit a2Init iInit : BitVec 64),
            FmaTailInv as bs n.toNat sInit iInit →
            FmaTailInv as as n.toNat a2Init iInit →
            f64IsNonnegOrPosInfOrNaN a2Init →
            J (sInit, a2Init, iInit, ()) mem := by
          intro sInit a2Init iInit hTailS0 hTailX0 hnnInit
          apply hJ (sInit, a2Init, iInit, ()) mem
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv_same (ts := [f64, f64, i64])
                (fun (s, a2, k, ()) =>
                  fmaTailInv as bs n.toNat s k ∧
                  fmaTailInv as as n.toNat a2 k ∧
                  f64IsNonnegOrPosInfOrNaN a2)
                (fun (_, _, k, ()) => n.toNat - k.toNat)
                (fun J2 hJ2 => by
                  sym => fsteps_nogrp; tactic => exact ⟨hTailS0, hTailX0, hnnInit⟩)
                (fun J2 (s, a2, k, ()) hinv2 ih2 => ?_)
              rcases hinv2 with ⟨hST, hXT, hnnA2⟩
              have hkLe := hST.1
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hkLt : k.toNat < n.toNat := by assumption
                    have hk1 := bv64_add1_toNat k (by omega)
                    rw [hk1]; omega
                · tactic =>
                    rename_i s' hs' ha2'
                    have hkLt : k.toNat < n.toNat := by assumption
                    rw [getElem_eq_getD as 0#64 (by omega) rfl,
                      getElem_eq_getD bs 0#64 (by omega) rfl] at hs'
                    rw [getElem_eq_getD as 0#64 (by omega) rfl] at ha2'
                    exact ⟨fmaTailInv_step hkLt hn58 hST hs',
                      fmaTailInv_step hkLt hn58 hXT ha2',
                      f64Fma_self_nonneg_rel hnnA2 ha2'⟩
                · fsteps_nogrp
                  fstep
                  ftactic =>
                    have hJfail : J () mem := by
                      apply hJ () mem
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          dsimp only [ivQNaNBits, ivPInfBits] at hfail
                          exact hfail _ (by framecalc)
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        have hkEq : k.toNat = n.toNat := by omega
                        have hsF : f64IsFinite s = true :=
                          (f64IsFinite_iff_expMask s).mpr (by assumption)
                        have ha2F : f64IsFinite a2 = true :=
                          (f64IsFinite_iff_expMask a2).mpr (by assumption)
                        have ha2NN : 0 ≤ f64ValRat a2 := f64Nonneg_of_finite hnnA2 ha2F
                        obtain ⟨hfinK, dS, cS, hdS, hcS, hbdS⟩ := hST.2 hsF
                        obtain ⟨_, dX, cX, hdX, hcX, hbdX⟩ := hXT.2 ha2F
                        rw [hkEq] at hdS hcS hbdS hfinK hdX hcX hbdX
                        rw [finSum_eq_rangeFold_prod, finSum_eq_rangeFold_abs_prod] at hbdS hbdX
                        rw [dot_self, normSq_eq_abs_prod] at hbdX
                        exact hQ true s a2 _ (by framecalc) fun _ =>
                          ⟨hsF, ha2F, ha2NN, fun idx => hfinK idx.val idx.isLt,
                            ⟨dS, cS, hdS, hcS, hbdS⟩, ⟨dX, cX, hdX, hcX, hbdX⟩⟩
        clear hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h256 : (256 : BitVec 64).toNat = 256 := rfl
              have hn256 : 256 ≤ n.toNat := by omega
              fsplit_wp (iv_dot_and_norm_tier1_wp hasL hbsL hn58 hn256 hRa hRb hJtail)
          · fstep
            ftactic =>
              have hJtail2 : ∀ (sInit a2Init iInit : BitVec 64),
                  FmaTailInv as bs n.toNat sInit iInit →
                  FmaTailInv as as n.toNat a2Init iInit →
                  f64IsNonnegOrPosInfOrNaN a2Init →
                  J (sInit, a2Init, iInit, ()) mem := fun sInit a2Init iInit hS hX hnn =>
                hJ (sInit, a2Init, iInit, ()) mem <| by
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hS
                    · tactic => exact hX
                    · tactic => exact hnn
              clear hJ
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have h128 : (128 : BitVec 64).toNat = 128 := rfl
                    have hn128 : 128 ≤ n.toNat := by omega
                    fsplit_wp (iv_dot_and_norm_tier2_wp hasL hbsL hn58 hn128 hRa hRb hJtail2)
                · ftactic =>
                    fsplit_wp (iv_dot_and_norm_tier3_wp hasL hbsL hn58 hRa hRb hJtail2)

/-- `iv_norm_dot_err_hi` satisfies `ivNormDotErrHiSpec`. -/
public theorem iv_norm_dot_err_hi_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, ivNormDotErrHiSpec xs m Q X → Func.wp Γ iv_norm_dot_err_hi_body xs m Q X := by
  rintro ⟨a2, inv1mcHi, ctHi, etaN, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp iv_norm_dot_err_hi_body
  sym =>
    fsteps_nogrp
    fcall hAddHi; rename_i sum1 hSum1
    fsteps_nogrp
    fcall hMulHi; rename_i a2Hi hA2Hi
    fsteps_nogrp
    fcall hSqrtHi; rename_i caHi hCaHi
    fsteps_nogrp
    fcall hMulHi; rename_i ctCa hCtCa
    fsteps_nogrp
    fcall hAddHi; rename_i errHi hErrHi
    fsteps_nogrp
    tactic =>
      intro hErrF hInvNN hCtNN
      obtain ⟨hCtCaF, _, hErrLe⟩ := hErrHi hErrF
      obtain ⟨_, hCaF, hCtCaLe⟩ := hCtCa hCtCaF
      obtain ⟨hA2HiF, _, hCaNN, hA2HiLe⟩ := hCaHi hCaF
      obtain ⟨_, hSum1F, hMulLe⟩ := hA2Hi hA2HiF
      obtain ⟨_, _, hSum1Le⟩ := hSum1 hSum1F
      have h1 := Rat.mul_le_mul_of_nonneg_left hSum1Le hInvNN
      exact ⟨caHi, hCaF, hCaNN, by grind, by grind⟩

/-- `iv_norm_enclose_pair` satisfies `ivNormEnclosePairSpec`. -/
public theorem iv_norm_enclose_pair_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hNormErr : Γ.Has "iv_norm_dot_err_hi" ivNormDotErrHiSpec) :
    ∀ xs m Q X, ivNormEnclosePairSpec xs m Q X → Func.wp Γ iv_norm_enclose_pair_body xs m Q X := by
  rintro ⟨inv1mcHi, ctHi, etaN, loPtr, hiPtr, ⟨⟩⟩ mem Q X ⟨s0, a20, R, hm, hQ⟩
  unfold Func.wp iv_norm_enclose_pair_body
  sym =>
    fsteps_nogrp
    fcall hNormErr; rename_i errHi hErr
    fsteps_nogrp
    fcall hSubLo; rename_i vLo hvLo
    fsteps_nogrp
    fcall hAddHi; rename_i vHi hvHi
    fsteps_nogrp
    · tactic =>
        have hvLoF : f64IsFinite vLo = true :=
          (f64IsFinite_iff_expMask vLo).mpr (by assumption)
        have hvHiF : f64IsFinite vHi = true :=
          (f64IsFinite_iff_expMask vHi).mpr (by assumption)
        obtain ⟨_, hErrF, hloLe⟩ := hvLo hvLoF
        obtain ⟨_, _, hhiGe⟩ := hvHi hvHiF
        refine hQ true vLo vHi _ (by framecalc) fun _ => ⟨hvLoF, hvHiF, fun hInvNN hCtNN => ?_⟩
        obtain ⟨ca, hcaF, hcaNN, hcaSq, herrLe⟩ := hErr hErrF hInvNN hCtNN
        exact ⟨errHi, ca, hErrF, hcaF, hcaNN, hcaSq, herrLe, hloLe, hhiGe⟩
    · tactic => exact hQ false s0 a20 mem hm (fun h => nomatch h)
    · tactic => exact hQ false s0 a20 mem hm (fun h => nomatch h)


end LeanQbe.T.Examples.NumOpt.Proofs.Iv64
