/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Spec.Cad2DCert
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertMath
public import LeanQbe.T.Examples.BRep.Query.Proofs.Cad2DCertCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Evaluator & Box-Barrier WP Proofs (`BRep/Query/Proofs/Cad2DCertEvalWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `9`–`12` of
`BRep/Query/Src/Cad2DCert.lean`:
9. `bq_cad2d_eval_biv_iv_core_wp`
10. `bq_cad2d_eval_biv_iv_wp`
11. `bq_cad2d_check_barriers_wp`
12. `bq_cad2d_check_box_sign_inv_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Query.Ref
open LeanQbe.T.Examples.BRep.Query.Src.Cad2DCert
open LeanQbe.T.Examples.BRep.Query.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, BitVec, Slice, & Step Helpers -/

private theorem wp_load64_ce {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem ite_true_ce {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_ce {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem cad2dInI64Range_of_bounds_ce {v : Int}
    (hlo : -9223372036854775808 ≤ v) (hhi : v < 9223372036854775808) :
    cad2dInI64Range v := by
  unfold cad2dInI64Range
  have h63 : (2 ^ 63 : Int) = 9223372036854775808 := by decide
  rw [h63]; exact ⟨hlo, hhi⟩

private theorem bv64_ofNat_toNat_ce {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_ce {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_mul32_ce (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ofInt_toInt_ce {v : Int} (hv : cad2dInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  unfold cad2dInI64Range at hv; omega

private theorem bv64_slt_false_ce {a b : BitVec 64} (h : a.slt b = false) :
    b.toInt ≤ a.toInt := by
  have hlt := BitVec.slt_iff_toInt_lt (x := a) (y := b)
  rw [h] at hlt
  have hnot : ¬ (a.toInt < b.toInt) := fun hc => by cases hlt.mpr hc
  omega

private theorem bv64_sle_true_ce {a b : BitVec 64} (h : a.sle b = true) :
    a.toInt ≤ b.toInt :=
  BitVec.sle_iff_toInt_le.mp h

private theorem bv64_sle_false_ce {a b : BitVec 64} (h : a.sle b = false) :
    b.toInt < a.toInt := by
  have hle := BitVec.sle_iff_toInt_le (x := a) (y := b)
  rw [h] at hle
  have hnot : ¬ (a.toInt ≤ b.toInt) := fun hc => by cases hle.mpr hc
  omega

private theorem bv64_mul_ofInt_ce (a b : BitVec 64) :
    a * b = BitVec.ofInt 64 (a.toInt * b.toInt) := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := a), ← BitVec.ofInt_toInt (x := b)]
  exact (BitVec.ofInt_mul (n := 64) (x := a.toInt) (y := b.toInt)).symm

private theorem bv64_add_ofInt_ce (a b : BitVec 64) :
    a + b = BitVec.ofInt 64 (a.toInt + b.toInt) := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := a), ← BitVec.ofInt_toInt (x := b)]
  exact (BitVec.ofInt_add (n := 64) (x := a.toInt) (y := b.toInt)).symm

private theorem bv64_ofInt_eq_iff_ce {a b : Int}
    (ha : cad2dInI64Range a) (hb : cad2dInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rwa [bv64_ofInt_toInt_ce ha, bv64_ofInt_toInt_ce hb] at hi
  · intro h; subst h; rfl

private theorem fail6_iff_ce {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem bv64_pack_lo_ce (n s : Nat) (hn : n < 2 ^ 32) (_hs : s < 2 ^ 32) :
    (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) &&&
      (4294967295 : BitVec 64)).toNat = n := by
  have h1 : (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) &&&
      (4294967295 : BitVec 64)) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    have hMask : (4294967295 : BitVec 64).getLsbD k = decide (k < 32) := by
      have hEq : (4294967295 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      rw [hEq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 32
      · simp [hk, show k < 64 by omega]
      · simp [hk]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hMask]
    by_cases hk : k < 32
    · simp [hk, show k < 64 by omega]
    · have hnt : n.testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hk, hnt]
  rw [h1, bv64_ofNat_toNat_ce (by omega)]

private theorem bv64_pack_hi_ce (n s : Nat) (hn : n < 2 ^ 32) (hs : s < 2 ^ 32) :
    (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) >>> 32).toNat = s := by
  have h1 : (((BitVec.ofNat 64 s <<< 32) ||| BitVec.ofNat 64 n) >>> 32) =
      BitVec.ofNat 64 s := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat]
    by_cases hk : k < 32
    · have hnt : n.testBit (32 + k) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      have hsub : 32 + k - 32 = k := by omega
      simp [show 32 + k < 64 by omega, show 32 ≤ 32 + k by omega, hsub, hnt,
        show k < 64 by omega]
    · have hst : s.testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
      by_cases hk64 : 32 + k < 64
      · have hsub : 32 + k - 32 = k := by omega
        have hnt : n.testBit (32 + k) = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hk64, hsub, hst, hnt]
      · simp [hk64, hst]
  rw [h1, bv64_ofNat_toNat_ce (by omega)]

private theorem termArr_at_bv_ce {p : BitVec 64} {ts : List Cad2DTermModel} {m : Mem 64}
    (hArr : Cad2DTermArrayAt p ts m) (k : BitVec 64) (hk : k.toNat < ts.length) :
    Cad2DTermAt (p + k * (32 : BitVec 64)) (ts[k.toNat]'hk) m := by
  rw [bv64_mul32_ce]; exact hArr.2 k.toNat hk

private theorem barArr_at_bv_ce {p : BitVec 64} {bs : List Cad2DBarrierModel} {m : Mem 64}
    (hArr : Cad2DBarrierArrayAt p bs m) (k : BitVec 64) (hk : k.toNat < bs.length) :
    Cad2DBarrierAt (p + k * (32 : BitVec 64)) (bs[k.toNat]'hk) m := by
  rw [bv64_mul32_ce]; exact hArr.2 k.toNat hk

private theorem termArr_slice_ce {p : BitVec 64} {pool : List Cad2DTermModel} {m : Mem 64}
    (hArr : Cad2DTermArrayAt p pool m) {off len : Nat}
    (hOff : off ≤ pool.length) (hLen : len ≤ pool.length - off) :
    Cad2DTermArrayAt (p + BitVec.ofNat 64 off * (32 : BitVec 64))
      (cad2dSliceTerms pool off len) m ∧
    (cad2dSliceTerms pool off len).length = len := by
  have hSlen : (cad2dSliceTerms pool off len).length = len := by
    unfold cad2dSliceTerms; rw [List.length_take, List.length_drop]; omega
  refine ⟨⟨by have := hArr.1; omega, fun i hi => ?_⟩, hSlen⟩
  have hIdx : off + i < pool.length := by omega
  have hGet : (cad2dSliceTerms pool off len)[i]'hi = pool[off + i]'hIdx := by
    simp only [cad2dSliceTerms, List.getElem_take, List.getElem_drop]
  rw [hGet]
  have hAddr : p + BitVec.ofNat 64 off * (32 : BitVec 64) + BitVec.ofNat 64 (32 * i) =
      p + BitVec.ofNat 64 (32 * (off + i)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    have hP := hArr.1
    rw [BitVec.toNat_add, BitVec.toNat_mul,
      bv64_ofNat_toNat_ce (by omega), show (32 : BitVec 64).toNat = 32 from rfl,
      bv64_ofNat_toNat_ce (by omega), bv64_ofNat_toNat_ce (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hAddr]; exact hArr.2 (off + i) hIdx

private theorem cad2dIvErr_in_i64_ce : cad2dInI64Range cad2dIvErr :=
  cad2dInI64Range_of_bounds_ce (by decide) (by decide)

private theorem cad2dIvBound_in_i64_ce {v : Int}
    (h0 : -cad2dMaxIv ≤ v) (h1 : v ≤ cad2dMaxIv) : cad2dInI64Range v :=
  cad2dInI64Range_of_bounds_ce (by unfold cad2dMaxIv at h0; omega)
    (by unfold cad2dMaxIv at h1; omega)

private theorem cad2dPowLo_in_i64_ce (lo hi : Int) (e s : Nat) :
    cad2dInI64Range (cad2dPowLo lo hi e s) := by
  unfold cad2dPowLo
  by_cases hG : (lo > hi || lo < -cad2dMaxIv || hi > cad2dMaxIv ||
      e > cad2dMaxDeg || s > cad2dMaxShift) = true
  · rw [ite_true_ce hG]; exact cad2dIvErr_in_i64_ce
  · rw [ite_false_ce hG]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hG
    have hs : s ≤ cad2dMaxShift := by omega
    unfold cad2dMaxShift at hs
    split
    · have h2 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
      have h16 : (2 ^ 16 : Nat) = 65536 := by decide
      exact cad2dInI64Range_of_bounds_ce
        (Int.le_trans (by decide) (Int.natCast_nonneg (2 ^ s)))
        (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt h2 (by decide)))
    · have hNn : ∀ a, cad2dInI64Range (cad2dPowNonnegLo a e s) := by
        intro a; unfold cad2dPowNonnegLo
        by_cases hA : (a < 0 || a > cad2dMaxIv || e > cad2dMaxDeg || s > cad2dMaxShift) = true
        · rw [ite_true_ce hA]; exact cad2dIvErr_in_i64_ce
        · rw [ite_false_ce hA]
          suffices hL : ∀ k acc, cad2dInI64Range acc →
              cad2dInI64Range (cad2dPowNonnegLoLoop a s k acc) by
            apply hL; have h2 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
            have h16 : (2 ^ 16 : Nat) = 65536 := by decide
            exact cad2dInI64Range_of_bounds_ce
              (Int.le_trans (by decide) (Int.natCast_nonneg (2 ^ s)))
              (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt h2 (by decide)))
          intro k; induction k with
          | zero => intro acc h; exact h
          | succ m ihm =>
            intro acc _; simp only [cad2dPowNonnegLoLoop]; split
            · exact cad2dIvErr_in_i64_ce
            · rename_i hok; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
              apply ihm; exact cad2dIvBound_in_i64_ce (by unfold cad2dMaxIv at *; omega) (by omega)
      split
      · split
        · exact hNn _
        · split
          · exact hNn _
          · exact cad2dInI64Range_of_bounds_ce (by omega) (by omega)
      · split
        · exact hNn _
        · dsimp only; split
          · exact cad2dIvErr_in_i64_ce
          · rename_i hm; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hm
            exact cad2dIvBound_in_i64_ce (by omega) (by unfold cad2dMaxIv at *; omega)

private theorem cad2dPowHi_in_i64_ce (lo hi : Int) (e s : Nat) :
    cad2dInI64Range (cad2dPowHi lo hi e s) := by
  unfold cad2dPowHi
  by_cases hG : (lo > hi || lo < -cad2dMaxIv || hi > cad2dMaxIv ||
      e > cad2dMaxDeg || s > cad2dMaxShift) = true
  · rw [ite_true_ce hG]; exact cad2dIvErr_in_i64_ce
  · rw [ite_false_ce hG]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hG
    have hs : s ≤ cad2dMaxShift := by omega
    unfold cad2dMaxShift at hs
    split
    · have h2 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
      have h16 : (2 ^ 16 : Nat) = 65536 := by decide
      exact cad2dInI64Range_of_bounds_ce
        (Int.le_trans (by decide) (Int.natCast_nonneg (2 ^ s)))
        (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt h2 (by decide)))
    · have hNn : ∀ a, cad2dInI64Range (cad2dPowNonnegHi a e s) := by
        intro a; unfold cad2dPowNonnegHi
        by_cases hA : (a < 0 || a > cad2dMaxIv || e > cad2dMaxDeg || s > cad2dMaxShift) = true
        · rw [ite_true_ce hA]; exact cad2dIvErr_in_i64_ce
        · rw [ite_false_ce hA]
          suffices hL : ∀ k acc, cad2dInI64Range acc →
              cad2dInI64Range (cad2dPowNonnegHiLoop a s k acc) by
            apply hL; have h2 : 2 ^ s ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hs
            have h16 : (2 ^ 16 : Nat) = 65536 := by decide
            exact cad2dInI64Range_of_bounds_ce
              (Int.le_trans (by decide) (Int.natCast_nonneg (2 ^ s)))
              (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt h2 (by decide)))
          intro k; induction k with
          | zero => intro acc h; exact h
          | succ m ihm =>
            intro acc _; simp only [cad2dPowNonnegHiLoop]; split
            · exact cad2dIvErr_in_i64_ce
            · rename_i hok; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
              apply ihm; exact cad2dIvBound_in_i64_ce (by unfold cad2dMaxIv at *; omega) (by omega)
      split
      · split
        · exact hNn _
        · split
          · exact hNn _
          · exact hNn _
      · split
        · exact hNn _
        · dsimp only; split
          · exact cad2dIvErr_in_i64_ce
          · rename_i hm; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hm
            exact cad2dIvBound_in_i64_ce (by omega) (by unfold cad2dMaxIv at *; omega)

private theorem cad2dIvMulLo_in_i64_ce (alo ahi blo bhi : Int) (s : Nat) :
    cad2dInI64Range (cad2dIvMulLo alo ahi blo bhi s) := by
  unfold cad2dIvMulLo
  by_cases hG : (alo > ahi || blo > bhi || s > cad2dMaxShift ||
      alo < -cad2dMaxIv || ahi > cad2dMaxIv || blo < -cad2dMaxIv || bhi > cad2dMaxIv) = true
  · rw [ite_true_ce hG]; exact cad2dIvErr_in_i64_ce
  · rw [ite_false_ce hG]; dsimp only
    generalize hrV : cad2dDivFloor2s _ s = r
    by_cases hr : (r < -cad2dMaxIv || r > cad2dMaxIv) = true
    · rw [ite_true_ce hr]; exact cad2dIvErr_in_i64_ce
    · rw [ite_false_ce hr]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
      exact cad2dIvBound_in_i64_ce (by omega) (by omega)

private theorem cad2dIvMulHi_in_i64_ce (alo ahi blo bhi : Int) (s : Nat) :
    cad2dInI64Range (cad2dIvMulHi alo ahi blo bhi s) := by
  unfold cad2dIvMulHi
  by_cases hG : (alo > ahi || blo > bhi || s > cad2dMaxShift ||
      alo < -cad2dMaxIv || ahi > cad2dMaxIv || blo < -cad2dMaxIv || bhi > cad2dMaxIv) = true
  · rw [ite_true_ce hG]; exact cad2dIvErr_in_i64_ce
  · rw [ite_false_ce hG]; dsimp only
    generalize hrV : cad2dDivCeil2s _ s = r
    by_cases hr : (r < -cad2dMaxIv || r > cad2dMaxIv) = true
    · rw [ite_true_ce hr]; exact cad2dIvErr_in_i64_ce
    · rw [ite_false_ce hr]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hr
      exact cad2dIvBound_in_i64_ce (by omega) (by omega)

private theorem coeff_mul_iv_bound_ce {c v : Int}
    (hc0 : -cad2dMaxCoeff ≤ c) (hc1 : c ≤ cad2dMaxCoeff)
    (hv0 : -cad2dMaxIv ≤ v) (hv1 : v ≤ cad2dMaxIv) :
    -288230376151711744 ≤ c * v ∧ c * v ≤ 288230376151711744 := by
  have hC : c.natAbs ≤ cad2dMaxCoeff.toNat := by unfold cad2dMaxCoeff at *; omega
  have hV : v.natAbs ≤ cad2dMaxIv.toNat := by unfold cad2dMaxIv at *; omega
  have hM : (c * v).natAbs ≤ cad2dMaxCoeff.toNat * cad2dMaxIv.toNat := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hC hV
  have hK : cad2dMaxCoeff.toNat * cad2dMaxIv.toNat = 288230376151711744 := by decide
  omega

private theorem evalRaw_indet_of_guard_ce {terms : List Cad2DTermModel} {s : Nat}
    {xLo xHi yLo yHi : Int}
    (h : terms.length = 0 ∨ terms.length > cad2dMaxTerms ∨ s > cad2dMaxShift ∨
      xLo > xHi ∨ yLo > yHi ∨ xLo < -cad2dMaxIv ∨ xHi > cad2dMaxIv ∨
      yLo < -cad2dMaxIv ∨ yHi > cad2dMaxIv) :
    cad2dEvalBivIvRaw terms s xLo xHi yLo yHi = cad2dSignIndet := by
  unfold cad2dEvalBivIvRaw
  have hG : (terms.length == 0 || terms.length > cad2dMaxTerms || s > cad2dMaxShift ||
      xLo > xHi || yLo > yHi || xLo < -cad2dMaxIv || xHi > cad2dMaxIv ||
      yLo < -cad2dMaxIv || yHi > cad2dMaxIv) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
  rw [ite_true_ce hG]

private theorem evalStep_none_of_term_ce {xLo xHi yLo yHi accLo accHi : Int} {s : Nat}
    {t : Cad2DTermModel}
    (h : t.ex + t.ey > cad2dMaxDeg ∨ t.coeff < -cad2dMaxCoeff ∨ t.coeff > cad2dMaxCoeff) :
    cad2dEvalTermStep xLo xHi yLo yHi s t accLo accHi = none := by
  unfold cad2dEvalTermStep
  have hB : (t.ex + t.ey > cad2dMaxDeg || t.coeff < -cad2dMaxCoeff ||
      t.coeff > cad2dMaxCoeff) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  rw [ite_true_ce hB]

private theorem evalStep_none_of_x_ce {xLo xHi yLo yHi accLo accHi : Int} {s : Nat}
    {t : Cad2DTermModel}
    (h : ¬ (-cad2dMaxIv ≤ cad2dPowLo xLo xHi t.ex s ∧ cad2dPowLo xLo xHi t.ex s ≤ cad2dMaxIv) ∨
      ¬ (-cad2dMaxIv ≤ cad2dPowHi xLo xHi t.ex s ∧ cad2dPowHi xLo xHi t.ex s ≤ cad2dMaxIv)) :
    cad2dEvalTermStep xLo xHi yLo yHi s t accLo accHi = none := by
  unfold cad2dEvalTermStep; split
  · rfl
  · have hB : (!cad2dInIvRange (cad2dPowLo xLo xHi t.ex s) ||
        !cad2dInIvRange (cad2dPowHi xLo xHi t.ex s)) = true := by
      unfold cad2dInIvRange; simp only [Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]; exact h
    rw [ite_true_ce hB]

private theorem evalStep_none_of_y_ce {xLo xHi yLo yHi accLo accHi : Int} {s : Nat}
    {t : Cad2DTermModel}
    (h : ¬ (-cad2dMaxIv ≤ cad2dPowLo yLo yHi t.ey s ∧ cad2dPowLo yLo yHi t.ey s ≤ cad2dMaxIv) ∨
      ¬ (-cad2dMaxIv ≤ cad2dPowHi yLo yHi t.ey s ∧ cad2dPowHi yLo yHi t.ey s ≤ cad2dMaxIv)) :
    cad2dEvalTermStep xLo xHi yLo yHi s t accLo accHi = none := by
  unfold cad2dEvalTermStep
  by_cases h1 : (t.ex + t.ey > cad2dMaxDeg || t.coeff < -cad2dMaxCoeff ||
      t.coeff > cad2dMaxCoeff) = true
  · rw [ite_true_ce h1]
  · rw [ite_false_ce h1]; dsimp only
    by_cases h2 : (!cad2dInIvRange (cad2dPowLo xLo xHi t.ex s) ||
        !cad2dInIvRange (cad2dPowHi xLo xHi t.ex s)) = true
    · rw [ite_true_ce h2]
    · rw [ite_false_ce h2]
      have hB : (!cad2dInIvRange (cad2dPowLo yLo yHi t.ey s) ||
          !cad2dInIvRange (cad2dPowHi yLo yHi t.ey s)) = true := by
        unfold cad2dInIvRange; simp only [Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]; exact h
      rw [ite_true_ce hB]

private theorem evalStep_none_of_m_ce {xLo xHi yLo yHi accLo accHi : Int} {s : Nat}
    {t : Cad2DTermModel}
    (h : let xlp := cad2dPowLo xLo xHi t.ex s; let xhp := cad2dPowHi xLo xHi t.ex s
         let ylp := cad2dPowLo yLo yHi t.ey s; let yhp := cad2dPowHi yLo yHi t.ey s
         ¬ (-cad2dMaxIv ≤ cad2dIvMulLo xlp xhp ylp yhp s ∧
            cad2dIvMulLo xlp xhp ylp yhp s ≤ cad2dMaxIv) ∨
         ¬ (-cad2dMaxIv ≤ cad2dIvMulHi xlp xhp ylp yhp s ∧
            cad2dIvMulHi xlp xhp ylp yhp s ≤ cad2dMaxIv)) :
    cad2dEvalTermStep xLo xHi yLo yHi s t accLo accHi = none := by
  unfold cad2dEvalTermStep
  by_cases h1 : (t.ex + t.ey > cad2dMaxDeg || t.coeff < -cad2dMaxCoeff ||
      t.coeff > cad2dMaxCoeff) = true
  · rw [ite_true_ce h1]
  · rw [ite_false_ce h1]; dsimp only
    by_cases h2 : (!cad2dInIvRange (cad2dPowLo xLo xHi t.ex s) ||
        !cad2dInIvRange (cad2dPowHi xLo xHi t.ex s)) = true
    · rw [ite_true_ce h2]
    · rw [ite_false_ce h2]
      by_cases h3 : (!cad2dInIvRange (cad2dPowLo yLo yHi t.ey s) ||
          !cad2dInIvRange (cad2dPowHi yLo yHi t.ey s)) = true
      · rw [ite_true_ce h3]
      · rw [ite_false_ce h3]
        have hB : (!cad2dInIvRange (cad2dIvMulLo (cad2dPowLo xLo xHi t.ex s)
              (cad2dPowHi xLo xHi t.ex s) (cad2dPowLo yLo yHi t.ey s)
              (cad2dPowHi yLo yHi t.ey s) s) ||
            !cad2dInIvRange (cad2dIvMulHi (cad2dPowLo xLo xHi t.ex s)
              (cad2dPowHi xLo xHi t.ex s) (cad2dPowLo yLo yHi t.ey s)
              (cad2dPowHi yLo yHi t.ey s) s)) = true := by
          unfold cad2dInIvRange; simp only [Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]; exact h
        rw [ite_true_ce hB]

private theorem ivMulLo_in_range_imp_args_ce {alo ahi blo bhi : Int} {s : Nat}
    (_h0 : -cad2dMaxIv ≤ cad2dIvMulLo alo ahi blo bhi s)
    (h1 : cad2dIvMulLo alo ahi blo bhi s ≤ cad2dMaxIv) :
    (-cad2dMaxIv ≤ alo ∧ alo ≤ cad2dMaxIv) ∧ (-cad2dMaxIv ≤ ahi ∧ ahi ≤ cad2dMaxIv) ∧
    (-cad2dMaxIv ≤ blo ∧ blo ≤ cad2dMaxIv) ∧ (-cad2dMaxIv ≤ bhi ∧ bhi ≤ cad2dMaxIv) := by
  unfold cad2dIvMulLo at h1
  by_cases hG : (alo > ahi || blo > bhi || s > cad2dMaxShift ||
      alo < -cad2dMaxIv || ahi > cad2dMaxIv || blo < -cad2dMaxIv || bhi > cad2dMaxIv) = true
  · rw [ite_true_ce hG] at h1; unfold cad2dIvErr cad2dMaxIv at h1; omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hG; omega

private theorem evalStep_eq_of_ok_ce {xLo xHi yLo yHi accLo accHi : Int} {s : Nat}
    {t : Cad2DTermModel}
    (hDeg : t.ex + t.ey ≤ cad2dMaxDeg)
    (hC0 : -cad2dMaxCoeff ≤ t.coeff) (hC1 : t.coeff ≤ cad2dMaxCoeff)
    (hXlp : -cad2dMaxIv ≤ cad2dPowLo xLo xHi t.ex s ∧ cad2dPowLo xLo xHi t.ex s ≤ cad2dMaxIv)
    (hXhp : -cad2dMaxIv ≤ cad2dPowHi xLo xHi t.ex s ∧ cad2dPowHi xLo xHi t.ex s ≤ cad2dMaxIv)
    (hYlp : -cad2dMaxIv ≤ cad2dPowLo yLo yHi t.ey s ∧ cad2dPowLo yLo yHi t.ey s ≤ cad2dMaxIv)
    (hYhp : -cad2dMaxIv ≤ cad2dPowHi yLo yHi t.ey s ∧ cad2dPowHi yLo yHi t.ey s ≤ cad2dMaxIv)
    (hMlo : -cad2dMaxIv ≤ cad2dIvMulLo (cad2dPowLo xLo xHi t.ex s) (cad2dPowHi xLo xHi t.ex s)
        (cad2dPowLo yLo yHi t.ey s) (cad2dPowHi yLo yHi t.ey s) s ∧
      cad2dIvMulLo (cad2dPowLo xLo xHi t.ex s) (cad2dPowHi xLo xHi t.ex s)
        (cad2dPowLo yLo yHi t.ey s) (cad2dPowHi yLo yHi t.ey s) s ≤ cad2dMaxIv)
    (hMhi : -cad2dMaxIv ≤ cad2dIvMulHi (cad2dPowLo xLo xHi t.ex s) (cad2dPowHi xLo xHi t.ex s)
        (cad2dPowLo yLo yHi t.ey s) (cad2dPowHi yLo yHi t.ey s) s ∧
      cad2dIvMulHi (cad2dPowLo xLo xHi t.ex s) (cad2dPowHi xLo xHi t.ex s)
        (cad2dPowLo yLo yHi t.ey s) (cad2dPowHi yLo yHi t.ey s) s ≤ cad2dMaxIv) :
    let mlo := cad2dIvMulLo (cad2dPowLo xLo xHi t.ex s) (cad2dPowHi xLo xHi t.ex s)
      (cad2dPowLo yLo yHi t.ey s) (cad2dPowHi yLo yHi t.ey s) s
    let mhi := cad2dIvMulHi (cad2dPowLo xLo xHi t.ex s) (cad2dPowHi xLo xHi t.ex s)
      (cad2dPowLo yLo yHi t.ey s) (cad2dPowHi yLo yHi t.ey s) s
    let nlo := accLo + if 0 ≤ t.coeff then t.coeff * mlo else t.coeff * mhi
    let nhi := accHi + if 0 ≤ t.coeff then t.coeff * mhi else t.coeff * mlo
    cad2dEvalTermStep xLo xHi yLo yHi s t accLo accHi =
      if (nlo < -cad2dMaxAcc || nlo > cad2dMaxAcc ||
          nhi < -cad2dMaxAcc || nhi > cad2dMaxAcc) = true then none else some (nlo, nhi) := by
  unfold cad2dEvalTermStep
  have hT : ¬ (t.ex + t.ey > cad2dMaxDeg || t.coeff < -cad2dMaxCoeff ||
      t.coeff > cad2dMaxCoeff) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hX : ¬ (!cad2dInIvRange (cad2dPowLo xLo xHi t.ex s) ||
      !cad2dInIvRange (cad2dPowHi xLo xHi t.ex s)) = true := by
    unfold cad2dInIvRange; simp only [Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_or]; omega
  have hY : ¬ (!cad2dInIvRange (cad2dPowLo yLo yHi t.ey s) ||
      !cad2dInIvRange (cad2dPowHi yLo yHi t.ey s)) = true := by
    unfold cad2dInIvRange; simp only [Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_or]; omega
  have hM : ¬ (!cad2dInIvRange (cad2dIvMulLo (cad2dPowLo xLo xHi t.ex s)
        (cad2dPowHi xLo xHi t.ex s) (cad2dPowLo yLo yHi t.ey s)
        (cad2dPowHi yLo yHi t.ey s) s) ||
      !cad2dInIvRange (cad2dIvMulHi (cad2dPowLo xLo xHi t.ex s)
        (cad2dPowHi xLo xHi t.ex s) (cad2dPowLo yLo yHi t.ey s)
        (cad2dPowHi yLo yHi t.ey s) s)) = true := by
    unfold cad2dInIvRange; simp only [Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_or]; omega
  rw [ite_false_ce hT, ite_false_ce hX, ite_false_ce hY, ite_false_ce hM]

/-! ## 2. `bq_cad2d_eval_biv_iv_core_wp` (`9`) & `bq_cad2d_eval_biv_iv_wp` (`10`) -/

/-- Helper proving the accumulation post-multiplication join body for one term of
`bq_cad2d_eval_biv_iv_core`, keeping `bq_cad2d_eval_biv_iv_core_wp` compact and fast. -/
private theorem add_acc_toInt_ce {acc tv : BitVec 64} {tvI : Int}
    (hA0 : -cad2dMaxAcc ≤ acc.toInt) (hA1 : acc.toInt ≤ cad2dMaxAcc)
    (hTv : tv.toInt = tvI) (hB0 : -288230376151711744 ≤ tvI)
    (hB1 : tvI ≤ 288230376151711744) :
    (acc + tv).toInt = acc.toInt + tvI := by
  rw [bv64_add_ofInt_ce, hTv]
  exact bv64_ofInt_toInt_ce (cad2dInI64Range_of_bounds_ce
    (by unfold cad2dMaxAcc at hA0; omega) (by unfold cad2dMaxAcc at hA1; omega))

private theorem mul_coeff_toInt_ce {c v : BitVec 64} {cI vI : Int}
    (hC : c.toInt = cI) (hV : v.toInt = vI)
    (hB : -288230376151711744 ≤ cI * vI ∧ cI * vI ≤ 288230376151711744) :
    (c * v).toInt = cI * vI := by
  rw [bv64_mul_ofInt_ce, hC, hV]
  exact bv64_ofInt_toInt_ce (cad2dInI64Range_of_bounds_ce (by omega) (by omega))

private theorem iv_bounds_of_slt_false_ce {v : Int}
    (hI : (BitVec.ofInt 64 v).toInt = v)
    (h1 : (BitVec.ofInt 64 v).slt (-(1073741824 : BitVec 64)) = false)
    (h2 : (1073741824 : BitVec 64).slt (BitVec.ofInt 64 v) = false) :
    -cad2dMaxIv ≤ v ∧ v ≤ cad2dMaxIv := by
  have hlo := bv64_slt_false_ce h1; have hhi := bv64_slt_false_ce h2
  have hN : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hP : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  rw [hI, hN] at hlo; rw [hI, hP] at hhi; omega

private theorem acc_guard_true_ce {nlo nhi : Int}
    (h : nlo < -cad2dMaxAcc ∨ nlo > cad2dMaxAcc ∨ nhi < -cad2dMaxAcc ∨ nhi > cad2dMaxAcc) :
    (nlo < -cad2dMaxAcc || nlo > cad2dMaxAcc || nhi < -cad2dMaxAcc || nhi > cad2dMaxAcc) = true :=
      by
  simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

private theorem eval_core_acc_step_ce {xLo xHi yLo yHi : Int} {s : Nat}
    {terms : List Cad2DTermModel} {k : BitVec 64} (hkLt : k.toNat < terms.length)
    {t : Cad2DTermModel} (ht : terms[k.toNat]'hkLt = t) {accLo accHi : BitVec 64}
    (hAccEq : cad2dEvalTermsAcc xLo xHi yLo yHi s (terms.drop k.toNat) accLo.toInt accHi.toInt =
      cad2dEvalTermsAcc xLo xHi yLo yHi s terms 0 0) :
    cad2dEvalTermsAcc xLo xHi yLo yHi s terms 0 0 =
      match cad2dEvalTermStep xLo xHi yLo yHi s t accLo.toInt accHi.toInt with
      | none => none
      | some (nlo, nhi) =>
        cad2dEvalTermsAcc xLo xHi yLo yHi s (terms.drop (k.toNat + 1)) nlo nhi := by
  rw [← hAccEq, List.drop_eq_getElem_cons hkLt, ht]; rfl

public theorem bq_cad2d_eval_biv_iv_core_wp (Γ : Env)
    (hPLo : Γ.Has "bq_cad2d_pow_lo" bqCad2dPowLoSpec)
    (hPHi : Γ.Has "bq_cad2d_pow_hi" bqCad2dPowHiSpec)
    (hMLo : Γ.Has "bq_cad2d_iv_mul_lo" bqCad2dIvMulLoSpec)
    (hMHi : Γ.Has "bq_cad2d_iv_mul_hi" bqCad2dIvMulHiSpec)
    (hALo : Γ.Has "bq_cad2d_acc_lo_step" bqCad2dAccLoStepSpec)
    (hAHi : Γ.Has "bq_cad2d_acc_hi_step" bqCad2dAccHiStepSpec) :
    ∀ xs m Q X, bqCad2dEvalBivIvCoreSpec xs m Q X →
      Func.wp Γ bq_cad2d_eval_biv_iv_core.body xs m Q X := by
  dsimp [bq_cad2d_eval_biv_iv_core]
  rintro ⟨termsPtr, packedBv, xLoBv, xHiBv, yLoBv, yHiBv, ⟨⟩⟩ m Q X
    ⟨terms, hLenEq, hArrT, hQ⟩
  have h0I : (0 : BitVec 64).toInt = 0 := rfl
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hNegC : (-(268435456 : BitVec 64)).toInt = -cad2dMaxCoeff := by decide
  have hPosC : (268435456 : BitVec 64).toInt = cad2dMaxCoeff := by decide
  have hNegA : (-(2305843009213693952 : BitVec 64)).toInt = -cad2dMaxAcc := by decide
  have hPosA : (2305843009213693952 : BitVec 64).toInt = cad2dMaxAcc := by decide
  have hMaxT : (64 : BitVec 64).toNat = cad2dMaxTerms := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hMaxD : (8 : BitVec 64).toNat = cad2dMaxDeg := rfl
  have hMaskEq : (packedBv &&& (4294967295 : BitVec 64)).toNat = terms.length := hLenEq
  have hShEq : (packedBv >>> (32 % 64)).toNat = (packedBv >>> 32#64).toNat := rfl
  let shift := (packedBv >>> 32#64).toNat
  have hIndet : (0 : BitVec 64) = BitVec.ofInt 64 cad2dSignIndet := rfl
  have hPos1 : (1 : BitVec 64) = BitVec.ofInt 64 cad2dSignPos := rfl
  have hNeg1 : (-(1 : BitVec 64)) = BitVec.ofInt 64 cad2dSignNeg := rfl
  unfold Func.wp bq_cad2d_eval_biv_iv_core_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : terms.length = 0 := by
          rw [← hMaskEq, (by assumption : (packedBv &&& 4294967295) = 0)]; rfl
        rw [evalRaw_indet_of_guard_ce (Or.inl h0), ← hIndet] at hQ; exact hQ
    · ftactic =>
        rw [evalRaw_indet_of_guard_ce (Or.inr (Or.inl (by omega))), ← hIndet] at hQ; exact hQ
    · ftactic =>
        rw [evalRaw_indet_of_guard_ce (Or.inr (Or.inr (Or.inl (by dsimp [shift]; omega)))),
          ← hIndet] at hQ; exact hQ
    · ftactic =>
        have h := BitVec.slt_iff_toInt_lt.mp (by assumption : xHiBv.slt xLoBv = true)
        rw [evalRaw_indet_of_guard_ce (Or.inr (Or.inr (Or.inr (Or.inl h)))), ← hIndet] at hQ
        exact hQ
    · ftactic =>
        have h := BitVec.slt_iff_toInt_lt.mp (by assumption : yHiBv.slt yLoBv = true)
        rw [evalRaw_indet_of_guard_ce (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          ← hIndet] at hQ; exact hQ
    · ftactic =>
        have h := BitVec.slt_iff_toInt_lt.mp
          (by assumption : xLoBv.slt (-(1073741824 : BitVec 64)) = true)
        rw [hNegIv] at h; rw [evalRaw_indet_of_guard_ce (by omega), ← hIndet] at hQ; exact hQ
    · ftactic =>
        have h := BitVec.slt_iff_toInt_lt.mp
          (by assumption : (1073741824 : BitVec 64).slt xHiBv = true)
        rw [hPosIv] at h; rw [evalRaw_indet_of_guard_ce (by omega), ← hIndet] at hQ; exact hQ
    · ftactic =>
        have h := BitVec.slt_iff_toInt_lt.mp
          (by assumption : yLoBv.slt (-(1073741824 : BitVec 64)) = true)
        rw [hNegIv] at h; rw [evalRaw_indet_of_guard_ce (by omega), ← hIndet] at hQ; exact hQ
    · ftactic =>
        have h := BitVec.slt_iff_toInt_lt.mp
          (by assumption : (1073741824 : BitVec 64).slt yHiBv = true)
        rw [hPosIv] at h; rw [evalRaw_indet_of_guard_ce (by omega), ← hIndet] at hQ; exact hQ
    ftactic =>
      have hLenPos : 0 < terms.length := Classical.byContradiction fun h0 =>
        (by assumption : (packedBv &&& 4294967295) ≠ 0)
          (BitVec.eq_of_toNat_eq (by change (packedBv &&& 4294967295).toNat = 0; omega))
      have hLenLe : terms.length ≤ cad2dMaxTerms := by omega
      have hShiftLe : shift ≤ cad2dMaxShift := by dsimp [shift]; omega
      have hBoxOk : xLoBv.toInt ≤ xHiBv.toInt ∧ yLoBv.toInt ≤ yHiBv.toInt ∧
          -cad2dMaxIv ≤ xLoBv.toInt ∧ xHiBv.toInt ≤ cad2dMaxIv ∧
          -cad2dMaxIv ≤ yLoBv.toInt ∧ yHiBv.toInt ≤ cad2dMaxIv := by
        have h1 := bv64_slt_false_ce (a := xHiBv) (b := xLoBv) (by assumption)
        have h2 := bv64_slt_false_ce (a := yHiBv) (b := yLoBv) (by assumption)
        have h3 := bv64_slt_false_ce (a := xLoBv) (b := -(1073741824 : BitVec 64)) (by assumption)
        have h4 := bv64_slt_false_ce (a := (1073741824 : BitVec 64)) (b := xHiBv) (by assumption)
        have h5 := bv64_slt_false_ce (a := yLoBv) (b := -(1073741824 : BitVec 64)) (by assumption)
        have h6 := bv64_slt_false_ce (a := (1073741824 : BitVec 64)) (b := yHiBv) (by assumption)
        rw [hNegIv] at h3 h5; rw [hPosIv] at h4 h6; omega
      have hNotG : ¬ (terms.length == 0 || terms.length > cad2dMaxTerms || shift > cad2dMaxShift ||
          xLoBv.toInt > xHiBv.toInt || yLoBv.toInt > yHiBv.toInt ||
          xLoBv.toInt < -cad2dMaxIv || xHiBv.toInt > cad2dMaxIv ||
          yLoBv.toInt < -cad2dMaxIv || yHiBv.toInt > cad2dMaxIv) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      have hFailNone : cad2dEvalTermsAcc xLoBv.toInt xHiBv.toInt yLoBv.toInt yHiBv.toInt
          shift terms 0 0 = none → Q (0, ()) m := by
        intro hNone
        have hEq : cad2dEvalBivIvRaw terms shift xLoBv.toInt xHiBv.toInt yLoBv.toInt yHiBv.toInt =
            cad2dSignIndet := by
          unfold cad2dEvalBivIvRaw; rw [ite_false_ce hNotG, hNone]
        rw [hEq, ← hIndet] at hQ; exact hQ
      floop_inv
        (inv := fun (accLo, accHi, k, ()) ml =>
          ml = m ∧ k.toNat ≤ terms.length ∧
          -cad2dMaxAcc ≤ accLo.toInt ∧ accLo.toInt ≤ cad2dMaxAcc ∧
          -cad2dMaxAcc ≤ accHi.toInt ∧ accHi.toInt ≤ cad2dMaxAcc ∧
          cad2dEvalTermsAcc xLoBv.toInt xHiBv.toInt yLoBv.toInt yHiBv.toInt shift
            (terms.drop k.toNat) accLo.toInt accHi.toInt =
          cad2dEvalTermsAcc xLoBv.toInt xHiBv.toInt yLoBv.toInt yHiBv.toInt shift terms 0 0)
        (μ := fun (_, _, k, ()) => terms.length - k.toNat)
      · fjump
        have h0N : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, by rw [h0N]; omega, by rw [h0I]; unfold cad2dMaxAcc; omega,
          by rw [h0I]; unfold cad2dMaxAcc; omega, by rw [h0I]; unfold cad2dMaxAcc; omega,
          by rw [h0I]; unfold cad2dMaxAcc; omega, by rw [h0N, h0I, List.drop_zero]⟩
      · rename_i ih hkLe hAlo0 hAlo1 hAhi0 hAhi1 hAccEq
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < terms.length := by omega
              let t := terms[k.toNat]'hkLt
              have hT : Cad2DTermAt (termsPtr + k * (32 : BitVec 64)) t m :=
                termArr_at_bv_ce hArrT k hkLt
              have hStepRel := eval_core_acc_step_ce hkLt (t := t) rfl hAccEq
              have hCt := bv64_ofInt_toInt_ce hT.1
              have hExN := bv64_ofNat_toNat_ce hT.2.1
              have hEyN := bv64_ofNat_toNat_ce hT.2.2.1
              sym =>
                ftactic => apply wp_load64_ce hT.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_ce hT.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_ce hT.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic =>
                    apply hFailNone
                    rw [hStepRel, evalStep_none_of_term_ce (t := t) (Or.inl (by omega))]
                · ftactic =>
                    apply hFailNone
                    rw [hStepRel, evalStep_none_of_term_ce (t := t) (Or.inl (by omega))]
                · ftactic =>
                    have hSumN : (BitVec.ofNat 64 t.ex + BitVec.ofNat 64 t.ey).toNat =
                        t.ex + t.ey := by
                      rw [BitVec.toNat_add, hExN, hEyN, Nat.mod_eq_of_lt]
                      unfold cad2dMaxDeg at *; omega
                    apply hFailNone
                    rw [hStepRel, evalStep_none_of_term_ce (t := t) (Or.inl (by omega))]
                · ftactic =>
                    have h := BitVec.slt_iff_toInt_lt.mp
                      (by assumption :
                        (BitVec.ofInt 64 t.coeff).slt (-(268435456 : BitVec 64)) = true)
                    rw [hCt, hNegC] at h
                    apply hFailNone; rw [hStepRel, evalStep_none_of_term_ce (Or.inr (Or.inl h))]
                · ftactic =>
                    have h := BitVec.slt_iff_toInt_lt.mp
                      (by assumption :
                        (268435456 : BitVec 64).slt (BitVec.ofInt 64 t.coeff) = true)
                    rw [hCt, hPosC] at h
                    apply hFailNone; rw [hStepRel, evalStep_none_of_term_ce (Or.inr (Or.inr h))]
                ftactic =>
                  have hDegOk : t.ex + t.ey ≤ cad2dMaxDeg := by
                    have hSumN : (BitVec.ofNat 64 t.ex + BitVec.ofNat 64 t.ey).toNat =
                        t.ex + t.ey := by
                      rw [BitVec.toNat_add, hExN, hEyN, Nat.mod_eq_of_lt]
                      unfold cad2dMaxDeg at *; omega
                    omega
                  have hCLo : -cad2dMaxCoeff ≤ t.coeff := by
                    have h := bv64_slt_false_ce (a := BitVec.ofInt 64 t.coeff)
                      (b := -(268435456 : BitVec 64)) (by assumption)
                    rw [hCt, hNegC] at h; omega
                  have hCHi : t.coeff ≤ cad2dMaxCoeff := by
                    have h := bv64_slt_false_ce (a := (268435456 : BitVec 64))
                      (b := BitVec.ofInt 64 t.coeff) (by assumption)
                    rw [hCt, hPosC] at h; omega
                  apply wp_call_of_spec; apply hPLo
                  dsimp only [vals, Arg.val, bqCad2dPowLoSpec]; rw [hExN, hShEq]
                  let xlp := cad2dPowLo xLoBv.toInt xHiBv.toInt t.ex shift
                  have hXlpI : (BitVec.ofInt 64 xlp).toInt = xlp :=
                    bv64_ofInt_toInt_ce (cad2dPowLo_in_i64_ce _ _ _ _)
                  apply wp_call_of_spec; apply hPHi
                  dsimp only [vals, Arg.val, bqCad2dPowHiSpec]; rw [hExN, hShEq]
                  let xhp := cad2dPowHi xLoBv.toInt xHiBv.toInt t.ex shift
                  have hXhpI : (BitVec.ofInt 64 xhp).toInt = xhp :=
                    bv64_ofInt_toInt_ce (cad2dPowHi_in_i64_ce _ _ _ _)
                  apply wp_call_of_spec; apply hPLo
                  dsimp only [vals, Arg.val, bqCad2dPowLoSpec]; rw [hEyN, hShEq]
                  let ylp := cad2dPowLo yLoBv.toInt yHiBv.toInt t.ey shift
                  have hYlpI : (BitVec.ofInt 64 ylp).toInt = ylp :=
                    bv64_ofInt_toInt_ce (cad2dPowLo_in_i64_ce _ _ _ _)
                  apply wp_call_of_spec; apply hPHi
                  dsimp only [vals, Arg.val, bqCad2dPowHiSpec]; rw [hEyN, hShEq]
                  let yhp := cad2dPowHi yLoBv.toInt yHiBv.toInt t.ey shift
                  have hYhpI : (BitVec.ofInt 64 yhp).toInt = yhp :=
                    bv64_ofInt_toInt_ce (cad2dPowHi_in_i64_ce _ _ _ _)
                  apply wp_call_of_spec; apply hMLo
                  dsimp only [vals, Arg.val, bqCad2dIvMulLoSpec]
                  rw [hXlpI, hXhpI, hYlpI, hYhpI, hShEq]
                  let mlo := cad2dIvMulLo xlp xhp ylp yhp shift
                  have hMloI : (BitVec.ofInt 64 mlo).toInt = mlo :=
                    bv64_ofInt_toInt_ce (cad2dIvMulLo_in_i64_ce _ _ _ _ _)
                  apply wp_call_of_spec; apply hMHi
                  dsimp only [vals, Arg.val, bqCad2dIvMulHiSpec]
                  rw [hXlpI, hXhpI, hYlpI, hYhpI, hShEq]
                  let mhi := cad2dIvMulHi xlp xhp ylp yhp shift
                  have hMhiI : (BitVec.ofInt 64 mhi).toInt = mhi :=
                    bv64_ofInt_toInt_ce (cad2dIvMulHi_in_i64_ce _ _ _ _ _)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                          (BitVec.ofInt 64 mlo).slt (-(1073741824 : BitVec 64)) = true)
                        rw [hMloI, hNegIv] at h
                        apply hFailNone
                        rw [hStepRel, evalStep_none_of_m_ce (t := t) (Or.inl
                          (by dsimp [mlo, xlp, xhp, ylp, yhp] at h; omega))]
                    · ftactic =>
                        have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                          (1073741824 : BitVec 64).slt (BitVec.ofInt 64 mlo) = true)
                        rw [hMloI, hPosIv] at h
                        apply hFailNone
                        rw [hStepRel, evalStep_none_of_m_ce (t := t) (Or.inl
                          (by dsimp [mlo, xlp, xhp, ylp, yhp] at h; omega))]
                    · ftactic =>
                        have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                          (BitVec.ofInt 64 mhi).slt (-(1073741824 : BitVec 64)) = true)
                        rw [hMhiI, hNegIv] at h
                        apply hFailNone
                        rw [hStepRel, evalStep_none_of_m_ce (t := t) (Or.inr
                          (by dsimp [mhi, xlp, xhp, ylp, yhp] at h; omega))]
                    · ftactic =>
                        have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                          (1073741824 : BitVec 64).slt (BitVec.ofInt 64 mhi) = true)
                        rw [hMhiI, hPosIv] at h
                        apply hFailNone
                        rw [hStepRel, evalStep_none_of_m_ce (t := t) (Or.inr
                          (by dsimp [mhi, xlp, xhp, ylp, yhp] at h; omega))]
                    ftactic =>
                      have hMloB :=
                        iv_bounds_of_slt_false_ce hMloI (by assumption) (by assumption)
                      have hMhiB :=
                        iv_bounds_of_slt_false_ce hMhiI (by assumption) (by assumption)
                      have hXYB := ivMulLo_in_range_imp_args_ce hMloB.1 hMloB.2
                      have hStepEq := evalStep_eq_of_ok_ce (accLo := accLo.toInt)
                        (accHi := accHi.toInt) hDegOk hCLo hCHi
                        hXYB.1 hXYB.2.1 hXYB.2.2.1 hXYB.2.2.2 hMloB hMhiB
                      have hcmLo := coeff_mul_iv_bound_ce hCLo hCHi hMloB.1 hMloB.2
                      have hcmHi := coeff_mul_iv_bound_ce hCLo hCHi hMhiB.1 hMhiB.2
                      rw [hStepEq] at hStepRel
                      clear hArrT hT hBoxOk hDegOk hCLo hCHi hStepEq
                        hXYB hMloB hMhiB hXlpI hXhpI hYlpI hYhpI
                      apply wp_call_of_spec; apply hALo
                      dsimp only [vals, Arg.val, bqCad2dAccLoStepSpec]
                      rw [hCt, hMloI, hMhiI]
                      apply wp_call_of_spec; apply hAHi
                      dsimp only [vals, Arg.val, bqCad2dAccHiStepSpec]
                      rw [hCt, hMloI, hMhiI]
                      let nlo := accLo.toInt +
                        if 0 ≤ t.coeff then t.coeff * mlo else t.coeff * mhi
                      let nhi := accHi.toInt +
                        if 0 ≤ t.coeff then t.coeff * mhi else t.coeff * mlo
                      have hNloI : (BitVec.ofInt 64 nlo).toInt = nlo := by
                        apply bv64_ofInt_toInt_ce
                        dsimp [nlo]; unfold cad2dMaxAcc at hAlo0 hAlo1
                        split
                        · exact cad2dInI64Range_of_bounds_ce (by omega) (by omega)
                        · exact cad2dInI64Range_of_bounds_ce (by omega) (by omega)
                      have hNhiI : (BitVec.ofInt 64 nhi).toInt = nhi := by
                        apply bv64_ofInt_toInt_ce
                        dsimp [nhi]; unfold cad2dMaxAcc at hAhi0 hAhi1
                        split
                        · exact cad2dInI64Range_of_bounds_ce (by omega) (by omega)
                        · exact cad2dInI64Range_of_bounds_ce (by omega) (by omega)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (BitVec.ofInt 64 nlo).slt
                                (-(2305843009213693952 : BitVec 64)) = true)
                            rw [hNloI, hNegA] at h
                            apply hFailNone; rw [hStepRel]
                            rw [ite_true_ce (acc_guard_true_ce (Or.inl h))]
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (2305843009213693952 : BitVec 64).slt
                                (BitVec.ofInt 64 nlo) = true)
                            rw [hNloI, hPosA] at h
                            apply hFailNone; rw [hStepRel]
                            rw [ite_true_ce (acc_guard_true_ce (Or.inr (Or.inl h)))]
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (BitVec.ofInt 64 nhi).slt
                                (-(2305843009213693952 : BitVec 64)) = true)
                            rw [hNhiI, hNegA] at h
                            apply hFailNone; rw [hStepRel]
                            rw [ite_true_ce (acc_guard_true_ce
                              (Or.inr (Or.inr (Or.inl h))))]
                        · ftactic =>
                            have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                              (2305843009213693952 : BitVec 64).slt
                                (BitVec.ofInt 64 nhi) = true)
                            rw [hNhiI, hPosA] at h
                            apply hFailNone; rw [hStepRel]
                            rw [ite_true_ce (acc_guard_true_ce
                              (Or.inr (Or.inr (Or.inr h))))]
                        · ftactic =>
                            have hk1 := bv64_add1_toNat_ce (x := k)
                              (by unfold cad2dMaxTerms at hLenLe; omega)
                            rw [hk1]; omega
                        · ftactic =>
                            have h1 := bv64_slt_false_ce (a := BitVec.ofInt 64 nlo)
                              (b := -(2305843009213693952 : BitVec 64)) (by assumption)
                            have h2 := bv64_slt_false_ce
                              (a := (2305843009213693952 : BitVec 64))
                              (b := BitVec.ofInt 64 nlo) (by assumption)
                            have h3 := bv64_slt_false_ce (a := BitVec.ofInt 64 nhi)
                              (b := -(2305843009213693952 : BitVec 64)) (by assumption)
                            have h4 := bv64_slt_false_ce
                              (a := (2305843009213693952 : BitVec 64))
                              (b := BitVec.ofInt 64 nhi) (by assumption)
                            rw [hNloI, hNegA] at h1; rw [hNloI, hPosA] at h2
                            rw [hNhiI, hNegA] at h3; rw [hNhiI, hPosA] at h4
                            have hNotA : ¬ (nlo < -cad2dMaxAcc || nlo > cad2dMaxAcc ||
                                nhi < -cad2dMaxAcc || nhi > cad2dMaxAcc) = true := by
                              simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                            have hNextEq : cad2dEvalTermsAcc xLoBv.toInt xHiBv.toInt
                                yLoBv.toInt yHiBv.toInt shift
                                (terms.drop (k.toNat + 1)) nlo nhi =
                                cad2dEvalTermsAcc xLoBv.toInt xHiBv.toInt
                                yLoBv.toInt yHiBv.toInt shift terms 0 0 := by
                              rw [hStepRel, ite_false_ce hNotA]
                            have hk1 := bv64_add1_toNat_ce (x := k)
                              (by unfold cad2dMaxTerms at hLenLe; omega)
                            exact ⟨rfl, by rw [hk1]; omega,
                              by rw [hNloI]; omega, by rw [hNloI]; omega,
                              by rw [hNhiI]; omega, by rw [hNhiI]; omega,
                              by rw [hk1, hNloI, hNhiI]; exact hNextEq⟩
          · ftactic =>
              have hkEq : k.toNat = terms.length := by omega
              have hDropNil : terms.drop k.toNat = [] := by rw [hkEq, List.drop_length]
              rw [hDropNil] at hAccEq; simp only [cad2dEvalTermsAcc] at hAccEq
              have hpos : 0 < accLo.toInt := by
                have h := BitVec.slt_iff_toInt_lt.mp
                  (by assumption : (0 : BitVec 64).slt accLo = true)
                rwa [h0I] at h
              have hEq : cad2dEvalBivIvRaw terms shift xLoBv.toInt xHiBv.toInt
                  yLoBv.toInt yHiBv.toInt = cad2dSignPos := by
                unfold cad2dEvalBivIvRaw; rw [ite_false_ce hNotG, ← hAccEq]
                dsimp only; rw [ite_true_ce hpos]
              rw [hEq, ← hPos1] at hQ; exact hQ
          · ftactic =>
              have hkEq : k.toNat = terms.length := by omega
              have hDropNil : terms.drop k.toNat = [] := by rw [hkEq, List.drop_length]
              rw [hDropNil] at hAccEq; simp only [cad2dEvalTermsAcc] at hAccEq
              have hnpos : ¬ (0 < accLo.toInt) := by
                have h := bv64_slt_false_ce (a := 0) (b := accLo) (by assumption)
                rw [h0I] at h; omega
              have hneg : accHi.toInt < 0 := by
                have h := BitVec.slt_iff_toInt_lt.mp (by assumption : accHi.slt 0 = true)
                rwa [h0I] at h
              have hEq : cad2dEvalBivIvRaw terms shift xLoBv.toInt xHiBv.toInt
                  yLoBv.toInt yHiBv.toInt = cad2dSignNeg := by
                unfold cad2dEvalBivIvRaw; rw [ite_false_ce hNotG, ← hAccEq]
                dsimp only; rw [ite_false_ce hnpos, ite_true_ce hneg]
              rw [hEq, ← hNeg1] at hQ; exact hQ
          · ftactic =>
              have hkEq : k.toNat = terms.length := by omega
              have hDropNil : terms.drop k.toNat = [] := by rw [hkEq, List.drop_length]
              rw [hDropNil] at hAccEq; simp only [cad2dEvalTermsAcc] at hAccEq
              have hnpos : ¬ (0 < accLo.toInt) := by
                have h := bv64_slt_false_ce (a := 0) (b := accLo) (by assumption)
                rw [h0I] at h; omega
              have hnneg : ¬ (accHi.toInt < 0) := by
                have h := bv64_slt_false_ce (a := accHi) (b := 0) (by assumption)
                rw [h0I] at h; omega
              have hEq : cad2dEvalBivIvRaw terms shift xLoBv.toInt xHiBv.toInt
                  yLoBv.toInt yHiBv.toInt = cad2dSignIndet := by
                unfold cad2dEvalBivIvRaw; rw [ite_false_ce hNotG, ← hAccEq]
                dsimp only; rw [ite_false_ce hnpos, ite_false_ce hnneg]
              rw [hEq, ← hIndet] at hQ; exact hQ

public theorem bq_cad2d_eval_biv_iv_wp (Γ : Env)
    (hCore : Γ.Has "bq_cad2d_eval_biv_iv_core" bqCad2dEvalBivIvCoreSpec) :
    ∀ xs m Q X, bqCad2dEvalBivIvSpec xs m Q X →
      Func.wp Γ bq_cad2d_eval_biv_iv.body xs m Q X := by
  dsimp [bq_cad2d_eval_biv_iv]
  rintro ⟨termsPtr, nTermsBv, boxPtr, shiftBv, ⟨⟩⟩ m Q X
    ⟨terms, box, rfl, hArrT, hBox, hQ⟩
  have hLen64 := bv64_ofNat_toNat_ce (n := terms.length) (by have := hArrT.1; omega)
  have hMaxT : (64 : BitVec 64).toNat = cad2dMaxTerms := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hIndet : (0 : BitVec 64) = BitVec.ofInt 64 cad2dSignIndet := rfl
  unfold Func.wp bq_cad2d_eval_biv_iv_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : terms.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 terms.length = 0)
          rwa [hLen64] at hn
        unfold cad2dEvalBivIv at hQ
        rw [evalRaw_indet_of_guard_ce (Or.inl h0), ← hIndet] at hQ; exact hQ
    · ftactic =>
        unfold cad2dEvalBivIv at hQ
        rw [evalRaw_indet_of_guard_ce (Or.inr (Or.inl (by omega))), ← hIndet] at hQ; exact hQ
    · ftactic =>
        unfold cad2dEvalBivIv at hQ
        rw [evalRaw_indet_of_guard_ce (Or.inr (Or.inr (Or.inl (by omega)))), ← hIndet] at hQ
        exact hQ
    ftactic =>
      have hLenLe : terms.length ≤ cad2dMaxTerms := by omega
      have hShiftLe : shiftBv.toNat ≤ cad2dMaxShift := by omega
      sym =>
        ftactic => apply wp_load64_ce hBox.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_ce hBox.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_ce hBox.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_ce hBox.2.2.2.2.2.2.2
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hCore
          dsimp only [vals, Arg.val, bqCad2dEvalBivIvCoreSpec]
          have hShiftEq : shiftBv = BitVec.ofNat 64 shiftBv.toNat :=
            BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_ce
              (by unfold cad2dMaxShift at hShiftLe; omega)])
          have hPackLo : (((shiftBv <<< (32 % 64)) ||| BitVec.ofNat 64 terms.length) &&&
              0xFFFFFFFF#64).toNat = terms.length := by
            conv => lhs; rw [hShiftEq]
            exact bv64_pack_lo_ce terms.length shiftBv.toNat
              (by unfold cad2dMaxTerms at hLenLe; omega)
              (by unfold cad2dMaxShift at hShiftLe; omega)
          have hPackHi : (((shiftBv <<< (32 % 64)) ||| BitVec.ofNat 64 terms.length) >>>
              32#64).toNat = shiftBv.toNat := by
            conv => lhs; rw [hShiftEq]
            exact bv64_pack_hi_ce terms.length shiftBv.toNat
              (by unfold cad2dMaxTerms at hLenLe; omega)
              (by unfold cad2dMaxShift at hShiftLe; omega)
          refine ⟨terms, hPackLo, hArrT, ?_⟩
          rw [hPackHi, bv64_ofInt_toInt_ce hBox.1, bv64_ofInt_toInt_ce hBox.2.1,
            bv64_ofInt_toInt_ce hBox.2.2.1, bv64_ofInt_toInt_ce hBox.2.2.2.1]
          exact hQ

#assert_std3 bq_cad2d_eval_biv_iv_core_wp
#assert_std3 bq_cad2d_eval_biv_iv_wp

/-! ## 3. `bq_cad2d_check_barriers_wp` (`11`) & `bq_cad2d_check_box_sign_inv_wp` (`12`) -/

public theorem bq_cad2d_check_barriers_wp (Γ : Env) :
    ∀ xs m Q X, bqCad2dCheckBarriersSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_barriers.body xs m Q X := by
  dsimp [bq_cad2d_check_barriers]
  rintro ⟨poolPtr, nPoolBv, barPtr, nBarBv, ⟨⟩⟩ m Q X
    ⟨pool, barriers, rfl, rfl, hArrP, hArrB, hQ⟩
  have hLenP := bv64_ofNat_toNat_ce (n := pool.length) (by have := hArrP.1; omega)
  have hLenB := bv64_ofNat_toNat_ce (n := barriers.length) (by have := hArrB.1; omega)
  have hMaxP : (4096 : BitVec 64).toNat = cad2dMaxPool := rfl
  have hMaxB : (256 : BitVec 64).toNat = cad2dMaxBarriers := rfl
  have hMaxT : (64 : BitVec 64).toNat = cad2dMaxTerms := rfl
  have hMaxD : (8 : BitVec 64).toNat = cad2dMaxDeg := rfl
  have hNeg1I : (-(1 : BitVec 64)).toInt = -1 := by decide
  have hPos1I : (1 : BitVec 64).toInt = 1 := rfl
  have hNegC : (-(268435456 : BitVec 64)).toInt = -cad2dMaxCoeff := by decide
  have hPosC : (268435456 : BitVec 64).toInt = cad2dMaxCoeff := by decide
  unfold Func.wp bq_cad2d_check_barriers_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : pool.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pool.length = 0)
          rwa [hLenP] at hn
        exact fail6_iff_ce fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_ce fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : barriers.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 barriers.length = 0)
          rwa [hLenB] at hn
        exact fail6_iff_ce fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.1; omega
    ftactic =>
      have hPpos : 1 ≤ pool.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 pool.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenP]; change pool.length = 0; omega))
      have hPle : pool.length ≤ cad2dMaxPool := by omega
      have hBpos : 1 ≤ barriers.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 barriers.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenB]; change barriers.length = 0; omega))
      have hBle : barriers.length ≤ cad2dMaxBarriers := by omega
      floop_inv
        (inv := fun (b, ()) ml =>
          ml = m ∧ b.toNat ≤ barriers.length ∧
          ∀ (i : Nat) (hi : i < barriers.length), i < b.toNat →
            Cad2DBarrierOk pool (barriers[i]'hi))
        (μ := fun (b, ()) => barriers.length - b.toNat)
      · fjump
        have h0N : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, by rw [h0N]; omega, fun _ _ hi => by rw [h0N] at hi; omega⟩
      · rename_i ihB hbLe hPrevB
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbLt : b.toNat < barriers.length := by omega
              let bar := barriers[b.toNat]'hbLt
              have hB : Cad2DBarrierAt (barPtr + b * (32 : BitVec 64)) bar m :=
                barArr_at_bv_ce hArrB b hbLt
              have hOffN := bv64_ofNat_toNat_ce hB.1
              have hLenN := bv64_ofNat_toNat_ce hB.2.1
              have hReqI := bv64_ofInt_toInt_ce hB.2.2.1
              sym =>
                ftactic => apply wp_load64_ce hB.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_ce hB.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_ce hB.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have h0 : bar.termLen = 0 := by
                      have hn := congrArg BitVec.toNat
                        (by assumption : BitVec.ofNat 64 bar.termLen = 0)
                      rwa [hLenN] at hn
                    exact fail6_iff_ce fun hOk => by
                      have h1 : 1 ≤ bar.termLen := (hOk.2.2.2.2 b.toNat hbLt).1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_ce fun hOk => by
                      have h1 : bar.termLen ≤ cad2dMaxTerms := (hOk.2.2.2.2 b.toNat hbLt).2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_ce fun hOk => by
                      have h1 : bar.termOff ≤ pool.length := (hOk.2.2.2.2 b.toNat hbLt).2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hOffLe : bar.termOff ≤ pool.length := by omega
                    have hSubN : (BitVec.ofNat 64 pool.length -
                        BitVec.ofNat 64 bar.termOff).toNat = pool.length - bar.termOff := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                          (by rw [hLenP, hOffN]; exact hOffLe)), hLenP, hOffN]
                    exact fail6_iff_ce fun hOk => by
                      have h1 : bar.termLen ≤ pool.length - bar.termOff :=
                        (hOk.2.2.2.2 b.toNat hbLt).2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hlt := BitVec.slt_iff_toInt_lt.mp (by assumption :
                      (BitVec.ofInt 64 bar.reqSign).slt (-(1 : BitVec 64)) = true)
                    rw [hReqI, hNeg1I] at hlt
                    exact fail6_iff_ce fun hOk => by
                      have h1 : bar.reqSign = -1 ∨ bar.reqSign = 0 ∨ bar.reqSign = 1 :=
                        (hOk.2.2.2.2 b.toNat hbLt).2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hgt := BitVec.slt_iff_toInt_lt.mp (by assumption :
                      (1 : BitVec 64).slt (BitVec.ofInt 64 bar.reqSign) = true)
                    rw [hReqI, hPos1I] at hgt
                    exact fail6_iff_ce fun hOk => by
                      have h1 : bar.reqSign = -1 ∨ bar.reqSign = 0 ∨ bar.reqSign = 1 :=
                        (hOk.2.2.2.2 b.toNat hbLt).2.2.2.2.1; omega
                ftactic =>
                  have hTLpos : 1 ≤ bar.termLen := Classical.byContradiction fun h0 =>
                    (by assumption : BitVec.ofNat 64 bar.termLen ≠ 0)
                      (BitVec.eq_of_toNat_eq (by rw [hLenN]; change bar.termLen = 0; omega))
                  have hTLle : bar.termLen ≤ cad2dMaxTerms := by omega
                  have hOffLe : bar.termOff ≤ pool.length := by omega
                  have hSubN : (BitVec.ofNat 64 pool.length -
                      BitVec.ofNat 64 bar.termOff).toNat = pool.length - bar.termOff := by
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                        (by rw [hLenP, hOffN]; exact hOffLe)), hLenP, hOffN]
                  have hLenRem : bar.termLen ≤ pool.length - bar.termOff := by omega
                  have hReqOk : bar.reqSign = -1 ∨ bar.reqSign = 0 ∨ bar.reqSign = 1 := by
                    have h1 := bv64_slt_false_ce (a := BitVec.ofInt 64 bar.reqSign)
                      (b := -(1 : BitVec 64)) (by assumption)
                    have h2 := bv64_slt_false_ce (a := (1 : BitVec 64))
                      (b := BitVec.ofInt 64 bar.reqSign) (by assumption)
                    rw [hReqI, hNeg1I] at h1; rw [hReqI, hPos1I] at h2; omega
                  floop_inv
                    (inv := fun (k, ()) ml =>
                      ml = m ∧ k.toNat ≤ bar.termLen ∧
                      ∀ (j : Nat) (hj : j < k.toNat) (hpj : bar.termOff + j < pool.length),
                        Cad2DTermOk (pool[bar.termOff + j]'hpj))
                    (μ := fun (k, ()) => bar.termLen - k.toNat)
                  · fjump
                    have h0N : (0 : BitVec 64).toNat = 0 := rfl
                    exact ⟨rfl, by rw [h0N]; omega, fun _ hj => by rw [h0N] at hj; omega⟩
                  · rename_i ihK hkLe hPrevK
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt : k.toNat < bar.termLen := by omega
                          have hPidx : bar.termOff + k.toNat < pool.length := by omega
                          have hIdxN : (BitVec.ofNat 64 bar.termOff + k).toNat =
                              bar.termOff + k.toNat := by
                            rw [BitVec.toNat_add, hOffN, Nat.mod_eq_of_lt]
                            unfold cad2dMaxPool at hPle; omega
                          let tm := pool[bar.termOff + k.toNat]'hPidx
                          have hT : Cad2DTermAt
                              (poolPtr + (BitVec.ofNat 64 bar.termOff + k) * (32 : BitVec 64))
                              tm m := by
                            rw [bv64_mul32_ce, hIdxN]; exact hArrP.2 (bar.termOff + k.toNat) hPidx
                          have hCt := bv64_ofInt_toInt_ce hT.1
                          have hExN := bv64_ofNat_toNat_ce hT.2.1
                          have hEyN := bv64_ofNat_toNat_ce hT.2.2.1
                          sym =>
                            ftactic => apply wp_load64_ce hT.2.2.2.2.1
                            fsteps_nogrp
                            ftactic => apply wp_load64_ce hT.2.2.2.2.2.1
                            fsteps_nogrp
                            ftactic => apply wp_load64_ce hT.2.2.2.2.2.2.1
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                exact fail6_iff_ce fun hOk => by
                                  have h1 : Cad2DTermOk tm :=
                                    (hOk.2.2.2.2 b.toNat hbLt).2.2.2.2.2 k.toNat hkLt hPidx
                                  have := h1.1; omega
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                exact fail6_iff_ce fun hOk => by
                                  have h1 : Cad2DTermOk tm :=
                                    (hOk.2.2.2.2 b.toNat hbLt).2.2.2.2.2 k.toNat hkLt hPidx
                                  have := h1.1; omega
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have hSumN : (BitVec.ofNat 64 tm.ex + BitVec.ofNat 64 tm.ey).toNat =
                                    tm.ex + tm.ey := by
                                  rw [BitVec.toNat_add, hExN, hEyN, Nat.mod_eq_of_lt]
                                  unfold cad2dMaxDeg at *; omega
                                exact fail6_iff_ce fun hOk => by
                                  have h1 : Cad2DTermOk tm :=
                                    (hOk.2.2.2.2 b.toNat hbLt).2.2.2.2.2 k.toNat hkLt hPidx
                                  have := h1.1; omega
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                                  (BitVec.ofInt 64 tm.coeff).slt (-(268435456 : BitVec 64)) = true)
                                rw [hCt, hNegC] at h
                                exact fail6_iff_ce fun hOk => by
                                  have h1 : Cad2DTermOk tm :=
                                    (hOk.2.2.2.2 b.toNat hbLt).2.2.2.2.2 k.toNat hkLt hPidx
                                  have := h1.2.1; omega
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                                  (268435456 : BitVec 64).slt (BitVec.ofInt 64 tm.coeff) = true)
                                rw [hCt, hPosC] at h
                                exact fail6_iff_ce fun hOk => by
                                  have h1 : Cad2DTermOk tm :=
                                    (hOk.2.2.2.2 b.toNat hbLt).2.2.2.2.2 k.toNat hkLt hPidx
                                  have := h1.2.2; omega
                            · ftactic =>
                                have hk1 := bv64_add1_toNat_ce (x := k)
                                  (by unfold cad2dMaxTerms at hTLle; omega)
                                rw [hk1]; omega
                            · ftactic =>
                                have hSumN : (BitVec.ofNat 64 tm.ex + BitVec.ofNat 64 tm.ey).toNat =
                                    tm.ex + tm.ey := by
                                  rw [BitVec.toNat_add, hExN, hEyN, Nat.mod_eq_of_lt]
                                  unfold cad2dMaxDeg at *; omega
                                have h1 := bv64_slt_false_ce (a := BitVec.ofInt 64 tm.coeff)
                                  (b := -(268435456 : BitVec 64)) (by assumption)
                                have h2 := bv64_slt_false_ce (a := (268435456 : BitVec 64))
                                  (b := BitVec.ofInt 64 tm.coeff) (by assumption)
                                rw [hCt, hNegC] at h1; rw [hCt, hPosC] at h2
                                have hTmOk : Cad2DTermOk tm := ⟨by omega, by omega, by omega⟩
                                have hk1 := bv64_add1_toNat_ce (x := k)
                                  (by unfold cad2dMaxTerms at hTLle; omega)
                                refine ⟨rfl, by rw [hk1]; omega, fun j hj hpj => ?_⟩
                                rw [hk1] at hj
                                by_cases hjk : j = k.toNat
                                · subst hjk; exact hTmOk
                                · exact hPrevK j (by omega) hpj
                      · ftactic =>
                          have hb1 := bv64_add1_toNat_ce (x := b)
                            (by unfold cad2dMaxBarriers at hBle; omega)
                          rw [hb1]; omega
                      · ftactic =>
                          have hkEq : k.toNat = bar.termLen := by omega
                          have hBarOk : Cad2DBarrierOk pool bar :=
                            ⟨hTLpos, hTLle, hOffLe, hLenRem, hReqOk,
                              fun j hj hpj => hPrevK j (by omega) hpj⟩
                          have hb1 := bv64_add1_toNat_ce (x := b)
                            (by unfold cad2dMaxBarriers at hBle; omega)
                          refine ⟨rfl, by rw [hb1]; omega, fun i hi hib => ?_⟩
                          rw [hb1] at hib
                          by_cases hib' : i = b.toNat
                          · subst hib'; exact hBarOk
                          · exact hPrevB i hi (by omega)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hbEq : b.toNat = barriers.length := by omega
              exact ⟨fun _ => ⟨hPpos, hPle, hBpos, hBle,
                fun i hi => hPrevB i hi (by omega)⟩, fun _ => rfl⟩

public theorem bq_cad2d_check_box_sign_inv_wp (Γ : Env)
    (hEv : Γ.Has "bq_cad2d_eval_biv_iv" bqCad2dEvalBivIvSpec) :
    ∀ xs m Q X, bqCad2dCheckBoxSignInvSpec xs m Q X →
      Func.wp Γ bq_cad2d_check_box_sign_inv.body xs m Q X := by
  dsimp [bq_cad2d_check_box_sign_inv]
  rintro ⟨poolPtr, nPoolBv, barPtr, nBarBv, boxPtr, shiftBv, ⟨⟩⟩ m Q X
    ⟨pool, barriers, box, rfl, rfl, hArrP, hArrB, hBox, hQ⟩
  have hLenP := bv64_ofNat_toNat_ce (n := pool.length) (by have := hArrP.1; omega)
  have hLenB := bv64_ofNat_toNat_ce (n := barriers.length) (by have := hArrB.1; omega)
  have hMaxP : (4096 : BitVec 64).toNat = cad2dMaxPool := rfl
  have hMaxB : (256 : BitVec 64).toNat = cad2dMaxBarriers := rfl
  have hMaxS : (16 : BitVec 64).toNat = cad2dMaxShift := rfl
  have hMaxT : (64 : BitVec 64).toNat = cad2dMaxTerms := rfl
  have hNegIv : (-(1073741824 : BitVec 64)).toInt = -cad2dMaxIv := by decide
  have hPosIv : (1073741824 : BitVec 64).toInt = cad2dMaxIv := by decide
  have hNeg1I : (-(1 : BitVec 64)).toInt = -1 := by decide
  have hPos1I : (1 : BitVec 64).toInt = 1 := rfl
  have hx0I := bv64_ofInt_toInt_ce hBox.1
  have hx1I := bv64_ofInt_toInt_ce hBox.2.1
  have hy0I := bv64_ofInt_toInt_ce hBox.2.2.1
  have hy1I := bv64_ofInt_toInt_ce hBox.2.2.2.1
  unfold Func.wp bq_cad2d_check_box_sign_inv_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : pool.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pool.length = 0)
          rwa [hLenP] at hn
        exact fail6_iff_ce fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_ce fun hOk => by have := hOk.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : barriers.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 barriers.length = 0)
          rwa [hLenB] at hn
        exact fail6_iff_ce fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.2.1; omega
    ftactic =>
      have hPpos : 1 ≤ pool.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 pool.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenP]; change pool.length = 0; omega))
      have hPle : pool.length ≤ cad2dMaxPool := by omega
      have hBpos : 1 ≤ barriers.length := Classical.byContradiction fun h0 =>
        (by assumption : BitVec.ofNat 64 barriers.length ≠ 0)
          (BitVec.eq_of_toNat_eq (by rw [hLenB]; change barriers.length = 0; omega))
      have hBle : barriers.length ≤ cad2dMaxBarriers := by omega
      have hSle : shiftBv.toNat ≤ cad2dMaxShift := by omega
      sym =>
        ftactic => apply wp_load64_ce hBox.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_ce hBox.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_ce hBox.2.2.2.2.2.2.1
        fsteps_nogrp
        ftactic => apply wp_load64_ce hBox.2.2.2.2.2.2.2
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp
              (by assumption : (BitVec.ofInt 64 box.xHi).slt (BitVec.ofInt 64 box.xLo) = true)
            rw [hx0I, hx1I] at h
            exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp
              (by assumption : (BitVec.ofInt 64 box.yHi).slt (BitVec.ofInt 64 box.yLo) = true)
            rw [hy0I, hy1I] at h
            exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp
              (by assumption : (BitVec.ofInt 64 box.xLo).slt (-(1073741824 : BitVec 64)) = true)
            rw [hx0I, hNegIv] at h
            exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp
              (by assumption : (1073741824 : BitVec 64).slt (BitVec.ofInt 64 box.xHi) = true)
            rw [hx1I, hPosIv] at h
            exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp
              (by assumption : (BitVec.ofInt 64 box.yLo).slt (-(1073741824 : BitVec 64)) = true)
            rw [hy0I, hNegIv] at h
            exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h := BitVec.slt_iff_toInt_lt.mp
              (by assumption : (1073741824 : BitVec 64).slt (BitVec.ofInt 64 box.yHi) = true)
            rw [hy1I, hPosIv] at h
            exact fail6_iff_ce fun hOk => by have := hOk.2.2.2.2.2.2.2.2.2.2.1; omega
        ftactic =>
          have hBoxOk : box.xLo ≤ box.xHi ∧ box.yLo ≤ box.yHi ∧
              -cad2dMaxIv ≤ box.xLo ∧ box.xHi ≤ cad2dMaxIv ∧
              -cad2dMaxIv ≤ box.yLo ∧ box.yHi ≤ cad2dMaxIv := by
            have h1 := bv64_slt_false_ce (a := BitVec.ofInt 64 box.xHi)
              (b := BitVec.ofInt 64 box.xLo) (by assumption)
            have h2 := bv64_slt_false_ce (a := BitVec.ofInt 64 box.yHi)
              (b := BitVec.ofInt 64 box.yLo) (by assumption)
            have h3 := bv64_slt_false_ce (a := BitVec.ofInt 64 box.xLo)
              (b := -(1073741824 : BitVec 64)) (by assumption)
            have h4 := bv64_slt_false_ce (a := (1073741824 : BitVec 64))
              (b := BitVec.ofInt 64 box.xHi) (by assumption)
            have h5 := bv64_slt_false_ce (a := BitVec.ofInt 64 box.yLo)
              (b := -(1073741824 : BitVec 64)) (by assumption)
            have h6 := bv64_slt_false_ce (a := (1073741824 : BitVec 64))
              (b := BitVec.ofInt 64 box.yHi) (by assumption)
            rw [hx0I, hx1I] at h1; rw [hy0I, hy1I] at h2
            rw [hx0I, hNegIv] at h3; rw [hx1I, hPosIv] at h4
            rw [hy0I, hNegIv] at h5; rw [hy1I, hPosIv] at h6; omega
          floop_inv
            (inv := fun (k, ()) ml =>
              ml = m ∧ k.toNat ≤ barriers.length ∧
              ∀ (j : Nat) (hj : j < barriers.length), j < k.toNat →
                let b := barriers[j]'hj
                1 ≤ b.termLen ∧ b.termLen ≤ cad2dMaxTerms ∧
                b.termOff ≤ pool.length ∧ b.termLen ≤ pool.length - b.termOff ∧
                Cad2DSignMatches
                  (cad2dEvalBivIv (cad2dSliceTerms pool b.termOff b.termLen) box shiftBv.toNat)
                  b.reqSign)
            (μ := fun (k, ()) => barriers.length - k.toNat)
          · fjump
            have h0N : (0 : BitVec 64).toNat = 0 := rfl
            exact ⟨rfl, by rw [h0N]; omega, fun _ _ hj => by rw [h0N] at hj; omega⟩
          · rename_i ihK hkLe hPrev
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hkLt : k.toNat < barriers.length := by omega
                  let bar := barriers[k.toNat]'hkLt
                  have hB : Cad2DBarrierAt (barPtr + k * (32 : BitVec 64)) bar m :=
                    barArr_at_bv_ce hArrB k hkLt
                  have hOffN := bv64_ofNat_toNat_ce hB.1
                  have hLenN := bv64_ofNat_toNat_ce hB.2.1
                  have hReqI := bv64_ofInt_toInt_ce hB.2.2.1
                  sym =>
                    ftactic => apply wp_load64_ce hB.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load64_ce hB.2.2.2.2.2.1
                    fsteps_nogrp
                    ftactic => apply wp_load64_ce hB.2.2.2.2.2.2.1
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have h0 : bar.termLen = 0 := by
                          have hn := congrArg BitVec.toNat
                            (by assumption : BitVec.ofNat 64 bar.termLen = 0)
                          rwa [hLenN] at hn
                        exact fail6_iff_ce fun hOk => by
                          have h1 : 1 ≤ bar.termLen :=
                            (hOk.2.2.2.2.2.2.2.2.2.2.2 k.toNat hkLt).1; omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_ce fun hOk => by
                          have h1 : bar.termLen ≤ cad2dMaxTerms :=
                            (hOk.2.2.2.2.2.2.2.2.2.2.2 k.toNat hkLt).2.1; omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_ce fun hOk => by
                          have h1 : bar.termOff ≤ pool.length :=
                            (hOk.2.2.2.2.2.2.2.2.2.2.2 k.toNat hkLt).2.2.1; omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hOffLe : bar.termOff ≤ pool.length := by omega
                        have hSubN : (BitVec.ofNat 64 pool.length -
                            BitVec.ofNat 64 bar.termOff).toNat = pool.length - bar.termOff := by
                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                              (by rw [hLenP, hOffN]; exact hOffLe)), hLenP, hOffN]
                        exact fail6_iff_ce fun hOk => by
                          have h1 : bar.termLen ≤ pool.length - bar.termOff :=
                            (hOk.2.2.2.2.2.2.2.2.2.2.2 k.toNat hkLt).2.2.2.1; omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                          (BitVec.ofInt 64 bar.reqSign).slt (-(1 : BitVec 64)) = true)
                        rw [hReqI, hNeg1I] at h
                        exact fail6_iff_ce fun hOk => by
                          have hM : (bar.reqSign = 1 ∧ _) ∨
                              (bar.reqSign = -1 ∧ _) ∨ bar.reqSign = 0 :=

                            (hOk.2.2.2.2.2.2.2.2.2.2.2 k.toNat hkLt).2.2.2.2.2
                          rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | h1 <;> omega
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have h := BitVec.slt_iff_toInt_lt.mp (by assumption :
                          (1 : BitVec 64).slt (BitVec.ofInt 64 bar.reqSign) = true)
                        rw [hReqI, hPos1I] at h
                        exact fail6_iff_ce fun hOk => by
                          have hM : (bar.reqSign = 1 ∧ _) ∨
                              (bar.reqSign = -1 ∧ _) ∨ bar.reqSign = 0 :=

                            (hOk.2.2.2.2.2.2.2.2.2.2.2 k.toNat hkLt).2.2.2.2.2
                          rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | h1 <;> omega
                    ftactic =>
                      have hTLpos : 1 ≤ bar.termLen := Classical.byContradiction fun h0 =>
                        (by assumption : BitVec.ofNat 64 bar.termLen ≠ 0)
                          (BitVec.eq_of_toNat_eq (by rw [hLenN]; change bar.termLen = 0; omega))
                      have hTLle : bar.termLen ≤ cad2dMaxTerms := by omega
                      have hOffLe : bar.termOff ≤ pool.length := by omega
                      have hSubN : (BitVec.ofNat 64 pool.length -
                          BitVec.ofNat 64 bar.termOff).toNat = pool.length - bar.termOff := by
                        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                            (by rw [hLenP, hOffN]; exact hOffLe)), hLenP, hOffN]
                      have hLenRem : bar.termLen ≤ pool.length - bar.termOff := by omega
                      have hReqOk : bar.reqSign = -1 ∨ bar.reqSign = 0 ∨ bar.reqSign = 1 := by
                        have h1 := bv64_slt_false_ce (a := BitVec.ofInt 64 bar.reqSign)
                          (b := -(1 : BitVec 64)) (by assumption)
                        have h2 := bv64_slt_false_ce (a := (1 : BitVec 64))
                          (b := BitVec.ofInt 64 bar.reqSign) (by assumption)
                        rw [hReqI, hNeg1I] at h1; rw [hReqI, hPos1I] at h2; omega
                      have hSl := termArr_slice_ce hArrP hOffLe hLenRem
                      apply wp_call_of_spec; apply hEv
                      dsimp only [vals, Arg.val, bqCad2dEvalBivIvSpec]
                      refine ⟨cad2dSliceTerms pool bar.termOff bar.termLen, box,
                        by rw [hSl.2], hSl.1, hBox, ?_⟩
                      let sgn := cad2dEvalBivIv (cad2dSliceTerms pool bar.termOff bar.termLen)
                        box shiftBv.toNat
                      have hSgnCases := evalBivIvRaw_cases
                        (cad2dSliceTerms pool bar.termOff bar.termLen) shiftBv.toNat
                        box.xLo box.xHi box.yLo box.yHi
                      have hSgnR : cad2dInI64Range sgn :=
                        cad2dInI64Range_of_bounds_ce

                            (by dsimp [sgn, cad2dEvalBivIv]
                                rcases hSgnCases with h | h | h <;> omega)

                            (by dsimp [sgn, cad2dEvalBivIv]
                                rcases hSgnCases with h | h | h <;> omega)
                      have h0R : cad2dInI64Range 0 :=
                        cad2dInI64Range_of_bounds_ce (by omega) (by omega)
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hZ : sgn = 0 :=
                              (bv64_ofInt_eq_iff_ce hSgnR h0R).mp (by assumption)
                            exact fail6_iff_ce fun hOk => by
                              have hM : sgn = 1 ∨ sgn = -1 :=
                                (hOk.2.2.2.2.2.2.2.2.2.2.2 k.toNat hkLt).2.2.2.2.1
                              rcases hM with h1 | h1 <;> omega
                        ftactic =>
                          have hSgnNz : sgn ≠ 0 := fun h0 =>
                            (by assumption : BitVec.ofInt 64 sgn ≠ 0)
                              ((bv64_ofInt_eq_iff_ce hSgnR h0R).mpr h0)
                          have hSgnOr : sgn = 1 ∨ sgn = -1 := by
                            dsimp [sgn, cad2dEvalBivIv] at hSgnNz ⊢
                            rcases hSgnCases with h | h | h <;> omega
                          apply wp_join_group (ts := [])
                            (P := fun _ ml => ml = m ∧ Cad2DSignMatches sgn bar.reqSign)
                          · rintro _Js ⟨⟩ ml ⟨rfl, hMatch⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk1 := bv64_add1_toNat_ce (x := k)
                                    (by unfold cad2dMaxBarriers at hBle; omega)
                                  rw [hk1]; omega
                              · ftactic =>
                                  have hk1 := bv64_add1_toNat_ce (x := k)
                                    (by unfold cad2dMaxBarriers at hBle; omega)
                                  refine ⟨rfl, by rw [hk1]; omega, fun j hj hjk => ?_⟩
                                  rw [hk1] at hjk
                                  by_cases hje : j = k.toNat
                                  · subst hje
                                    exact ⟨hTLpos, hTLle, hOffLe, hLenRem, hMatch⟩
                                  · exact hPrev j hj (by omega)
                          · intro Js hJs
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  have hReqNz : bar.reqSign ≠ 0 := fun h0 =>
                                    (by assumption : BitVec.ofInt 64 bar.reqSign ≠ 0)
                                      ((bv64_ofInt_eq_iff_ce hB.2.2.1 h0R).mpr h0)
                                  have hSgnNe : sgn ≠ bar.reqSign := fun hEq =>
                                    (by assumption :
                                        BitVec.ofInt 64 sgn ≠ BitVec.ofInt 64 bar.reqSign)
                                      ((bv64_ofInt_eq_iff_ce hSgnR hB.2.2.1).mpr hEq)
                                  exact fail6_iff_ce fun hOk => by
                                    have hM : (bar.reqSign = 1 ∧ sgn = 1) ∨
                                        (bar.reqSign = -1 ∧ sgn = -1) ∨ bar.reqSign = 0 :=
                                      (hOk.2.2.2.2.2.2.2.2.2.2.2 k.toNat hkLt).2.2.2.2.2
                                    rcases hM with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 <;> omega
                              · ftactic =>
                                  have hEq := (bv64_ofInt_eq_iff_ce hSgnR hB.2.2.1).mp
                                    (by assumption :
                                      BitVec.ofInt 64 sgn = BitVec.ofInt 64 bar.reqSign)
                                  exact ⟨rfl, hSgnOr, by rcases hReqOk with h | h | h <;> omega⟩
                              · ftactic =>
                                  have hr0 : bar.reqSign = 0 :=
                                    (bv64_ofInt_eq_iff_ce hB.2.2.1 h0R).mp (by assumption)
                                  exact ⟨rfl, hSgnOr, Or.inr (Or.inr hr0)⟩
              · ftactic => exact Or.inl rfl
              · ftactic =>
                  have hkEq : k.toNat = barriers.length := by omega
                  exact ⟨fun _ => ⟨hPpos, hPle, hBpos, hBle, hSle,
                    hBoxOk.1, hBoxOk.2.1, hBoxOk.2.2.1, hBoxOk.2.2.2.1,
                    hBoxOk.2.2.2.2.1, hBoxOk.2.2.2.2.2,
                    fun j hj => hPrev j hj (by omega)⟩, fun _ => rfl⟩

#assert_std3 bq_cad2d_check_barriers_wp
#assert_std3 bq_cad2d_check_box_sign_inv_wp

end LeanQbe.T.Examples.BRep.Query.Proofs
