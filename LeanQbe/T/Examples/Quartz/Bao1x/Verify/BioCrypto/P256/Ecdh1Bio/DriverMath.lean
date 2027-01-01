/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.Curve2YMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.FieldKernels

/-!
# 1-Core P-256 ECDH: Pure Driver Algebra (`DriverMath`)

Zero-Kraken-TCB mathematical bridges connecting the firmware precomputation, signed Booth `w=3`
85-iteration loop, doubling correction (`k = n256 - 2`), and SafeGCD #2 finalization directly to
`P256GroupAssoc.affScalarMul` and `P256JacBridge.p256ScalarMul_eq_affScalarMul`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Prime-Order Precomputation Table Distinctness (`P, 2P, 3P, 4P`) -/

private theorem affPt_same_x_cases {x1 y1 x2 y2 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve) (hx : x1 = x2) :
    y1 = y2 ∨ affNeg (.pt x1 y1) = .pt x2 y2 := by
  subst hx
  have hsq : y1 * y1 % p256 = y2 * y2 % p256 := h1.2.2.trans h2.2.2.symm
  have hprod : FpCong (((y1 : Int) - y2) * ((y1 : Int) + y2)) 0 := by
    have h1i : (((y1 * y1 : Nat) : Int)) % (p256 : Int) =
      (((y2 * y2 : Nat) : Int)) % (p256 : Int) := by
      rw [← Int.natCast_emod, hsq, Int.natCast_emod]
    unfold FpCong
    rw [show ((y1 : Int) - y2) * (y1 + y2) =
      ((y1 * y1 : Nat) : Int) - ((y2 * y2 : Nat) : Int) by grind,
      Int.sub_emod, h1i, Int.sub_self, Int.zero_emod]
  have hlt1 : y1 < p256 := h1.2.1; have hlt2 : y2 < p256 := h2.2.1
  rcases fpCong_mul_zero_iff hprod with hsub | hadd
  · left
    exact fpCong_nat_eq hlt1 hlt2 (fpCong_zero_iff.mp hsub)
  · right
    have hmod : (y1 + y2) % p256 = 0 := by
      unfold FpCong at hadd
      rw [show (y1 : Int) + y2 = ((y1 + y2 : Nat) : Int) by omega, ← Int.natCast_emod] at hadd
      exact Int.ofNat.inj hadd
    have hsum : y1 + y2 = 0 ∨ y1 + y2 = p256 := by
      have hdm := Nat.div_add_mod (y1 + y2) p256
      rw [hmod, Nat.add_zero] at hdm
      have hq : (y1 + y2) / p256 < 2 := Nat.div_lt_of_lt_mul (by omega)
      match hqv : (y1 + y2) / p256 with
      | 0 => left; rw [hqv, Nat.mul_zero] at hdm; omega
      | 1 => right; rw [hqv, Nat.mul_one] at hdm; omega
      | _ + 2 => omega
    rcases hsum with h0 | hp
    · have hy1 : y1 = 0 := by omega
      have hy2 : y2 = 0 := by omega
      subst hy1; subst hy2
      simp [affNeg, Nat.mod_eq_of_lt h1.1, fpOpp]
    · have hy1 : y1 ≠ 0 := by omega
      have hy2 : y2 = p256 - y1 := by omega
      simp only [affNeg, Nat.mod_eq_of_lt h1.1, fpOpp, Nat.mod_eq_of_lt hlt1,
        Nat.mod_eq_of_lt (show p256 - y1 < p256 by omega), hy2]

/-- Any on-curve affine point `P = .pt x y` on NIST P-256 (prime order `n256`) has `y ≠ 0`,
finite `2P, 3P, 4P`, and distinct x-coordinates `x ≠ x(2P)` and `x ≠ x(3P)`. -/
theorem p256_precomp_pts {x y : Nat} (hP : (AffPt.pt x y).onCurve)
    (hOrd : affScalarMul n256 (.pt x y) = .inf) :
    y ≠ 0 ∧
    ∃ x2 y2 x3 y3 x4 y4 : Nat,
      affScalarMul 2 (.pt x y) = .pt x2 y2 ∧ (AffPt.pt x2 y2).onCurve ∧ x ≠ x2 ∧
      affScalarMul 3 (.pt x y) = .pt x3 y3 ∧ (AffPt.pt x3 y3).onCurve ∧ x ≠ x3 ∧
      affScalarMul 4 (.pt x y) = .pt x4 y4 ∧ (AffPt.pt x4 y4).onCurve := by
  have hne : (AffPt.pt x y) ≠ .inf := fun h => by cases h
  have h2ne : affScalarMul 2 (.pt x y) ≠ .inf :=
    affScalarMul_ne_inf_of_order_n256 hP hne hOrd (by decide) (by decide)
  have h3ne : affScalarMul 3 (.pt x y) ≠ .inf :=
    affScalarMul_ne_inf_of_order_n256 hP hne hOrd (by decide) (by decide)
  have h4ne : affScalarMul 4 (.pt x y) ≠ .inf :=
    affScalarMul_ne_inf_of_order_n256 hP hne hOrd (by decide) (by decide)
  have h2oc : (affScalarMul 2 (.pt x y)).onCurve := affScalarMul_onCurve 2 hP
  have h3oc : (affScalarMul 3 (.pt x y)).onCurve := affScalarMul_onCurve 3 hP
  have h4oc : (affScalarMul 4 (.pt x y)).onCurve := affScalarMul_onCurve 4 hP
  cases h2eq : affScalarMul 2 (.pt x y) with
  | inf => exact absurd h2eq h2ne
  | pt x2 y2 =>
    cases h3eq : affScalarMul 3 (.pt x y) with
    | inf => exact absurd h3eq h3ne
    | pt x3 y3 =>
      cases h4eq : affScalarMul 4 (.pt x y) with
      | inf => exact absurd h4eq h4ne
      | pt x4 y4 =>
        rw [h2eq] at h2oc; rw [h3eq] at h3oc; rw [h4eq] at h4oc
        have h2add : affAdd (.pt x y) (.pt x y) = .pt x2 y2 := by
          have := affScalarMul_add 1 1 hP
          rw [affScalarMul_one] at this; exact this.symm.trans h2eq
        have hy0 : y ≠ 0 := by
          intro h0; subst h0; simp [affAdd] at h2add
        have hx12 : x ≠ x2 := by
          intro hEq
          have hsq := affPt_same_x_cases hP h2oc hEq
          rcases hsq with hyEq | hneg
          · have h2p : affScalarMul 2 (.pt x y) = .pt x y := by rw [h2eq, hEq, hyEq]
            have h1add : affAdd (.pt x y) (affNeg (.pt x y)) = .inf := affAdd_neg_self hP
            have hsub := congrArg (fun q => affAdd q (affNeg (.pt x y))) h2p
            rw [h1add, h2eq, ← h2add, affAdd_assoc hP hP (affNeg_onCurve hP), h1add,
              affAdd_inf_right] at hsub
            exact hne hsub
          · have h30 : affAdd (.pt x y) (.pt x2 y2) = .inf := by
              rw [← hneg, affAdd_neg_self hP]
            have h3eq' : affScalarMul 3 (.pt x y) = affAdd (.pt x y) (.pt x2 y2) := by
              rw [show (3 : Nat) = 1 + 2 from rfl, affScalarMul_add 1 2 hP,
                affScalarMul_one, h2eq]
            exact h3ne (h3eq'.trans h30)
        have hx13 : x ≠ x3 := by
          intro hEq
          have hsq := affPt_same_x_cases hP h3oc hEq
          rcases hsq with hyEq | hneg
          · have h3p : affScalarMul 3 (.pt x y) = .pt x y := by rw [h3eq, hEq, hyEq]
            have h3eq' : affScalarMul 3 (.pt x y) = affAdd (.pt x2 y2) (.pt x y) := by
              rw [show (3 : Nat) = 2 + 1 from rfl, affScalarMul_add 2 1 hP,
                affScalarMul_one, h2eq]
            have h1add : affAdd (.pt x y) (affNeg (.pt x y)) = .inf := affAdd_neg_self hP
            have hsub := congrArg (fun q => affAdd q (affNeg (.pt x y))) (h3eq'.symm.trans h3p)
            rw [h1add, affAdd_assoc h2oc hP (affNeg_onCurve hP), h1add, affAdd_inf_right] at hsub
            exact h2ne (h2eq.trans hsub)
          · have h40 : affAdd (.pt x y) (.pt x3 y3) = .inf := by
              rw [← hneg, affAdd_neg_self hP]
            have h4eq' : affScalarMul 4 (.pt x y) = affAdd (.pt x y) (.pt x3 y3) := by
              rw [show (4 : Nat) = 1 + 3 from rfl, affScalarMul_add 1 3 hP,
                affScalarMul_one, h3eq]
            exact h4ne (h4eq'.trans h40)
        exact ⟨hy0, x2, y2, x3, y3, x4, y4, rfl, h2oc, hx12, rfl, h3oc, hx13, rfl, h4oc⟩

/-! ## 2. Top-Window `w = 85` & Main-Loop 4-Bit Booth Window Extraction -/

/-- Exact firmware top-window extraction (`0x00d8..0x00e2`):
`(((k.l7 >>> 16) >>> 14) + 1) >>> 1 = booth3Acc k.val 85 ≤ 2`. -/
theorem topWin_eq_booth3Acc85 (k : Fe8) :
    let v : BitVec 32 := (((k.l7.ushiftRight 16).ushiftRight 14) + 1#32).ushiftRight 1
    v.toNat = booth3Acc k.val 85 ∧ booth3Acc k.val 85 ≤ 2 := by
  have hlt := k.val_lt
  rw [booth3Acc_85 hlt]
  dsimp only [booth3InitMag]
  have hdiv254 : k.val / 2 ^ 254 = k.l7.toNat / 2 ^ 30 := by
    rcases k with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
    have h0 := l0.isLt; have h1 := l1.isLt; have h2 := l2.isLt; have h3 := l3.isLt
    have h4 := l4.isLt; have h5 := l5.isLt; have h6 := l6.isLt; have h7 := l7.isLt
    dsimp only [Fe8.val]
    omega
  have hshr : ∀ (x : BitVec 32) (n : Nat), (x.ushiftRight n).toNat = x.toNat / 2 ^ n :=
    fun x n => by
    change (x >>> n).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h7 := k.l7.isLt
  refine ⟨?_, ?_⟩
  · rw [hshr, BitVec.toNat_add, hshr, hshr, BitVec.toNat_ofNat, hdiv254]
    omega
  · rw [hdiv254]; omega

/-- Signed Booth `w=3` recoding ALU block (`0x015a..0x0184`) matches `booth3Sign` & `booth3Mag`. -/
theorem booth3_recode_bv32 (raw : Nat) (hraw : raw < 16) :
    let a3 : BitVec 32 := BitVec.ofNat 32 raw
    let a4 : BitVec 32 := a3.ushiftRight 3
    let a5 : BitVec 32 := 0#32 - a4
    let t0 : BitVec 32 := ((15#32 - a3) ^^^ a3) &&& a5
    let mag : BitVec 32 := ((a3 ^^^ t0) + 1#32).ushiftRight 1
    a4 = BitVec.ofNat 32 (booth3Sign raw) ∧
    mag = BitVec.ofNat 32 (booth3Mag raw) ∧
    (a4 = 0#32 ∨ a4 = 1#32) := by
  have hfin : ∀ r : Fin 16,
      let a3 : BitVec 32 := BitVec.ofNat 32 r.val
      let a4 : BitVec 32 := a3.ushiftRight 3
      let a5 : BitVec 32 := 0#32 - a4
      let t0 : BitVec 32 := ((15#32 - a3) ^^^ a3) &&& a5
      let mag : BitVec 32 := ((a3 ^^^ t0) + 1#32).ushiftRight 1
      a4 = BitVec.ofNat 32 (booth3Sign r.val) ∧
      mag = BitVec.ofNat 32 (booth3Mag r.val) ∧
      (a4 = 0#32 ∨ a4 = 1#32) := by decide
  exact hfin ⟨raw, hraw⟩

/-- Exact 4-bit window extraction from `k : Fe8` at `iter ≤ 84` matching `_start` `0x0116..0x015a`:
- `iter = 0`: `(k.l0 <<< 1) &&& 15#32 = BitVec.ofNat 32 (booth3Raw k.val 0)`.
- `1 ≤ iter ≤ 84` (`bit = 3 * iter - 1`, `wi = bit / 32`, `sh = bit % 32`):
  - `sh ≤ 28`: `(k.toList[wi] >>> sh) &&& 15#32 = BitVec.ofNat 32 (booth3Raw k.val iter)`.
  - `sh > 28`: `((k.toList[wi] >>> sh) ||| (k.toList[wi+1] <<< (32 - sh))) &&& 15#32 =
      BitVec.ofNat 32 (booth3Raw k.val iter)`. -/
theorem fe8_extract_booth3Raw (k : Fe8) (iter : Nat) (hiter : iter ≤ 84) :
    let getW (i : Nat) : BitVec 32 := k.toList.getD i 0#32
    let rawBv : BitVec 32 :=
      if iter = 0 then (getW 0 <<< 1) &&& 15#32
      else
        let bit := 3 * iter - 1
        let wi := bit / 32
        let sh := bit % 32
        let lo := (getW wi).ushiftRight sh
        let comb := if sh ≤ 28 then lo else lo ||| (getW (wi + 1) <<< (32 - sh))
        comb &&& 15#32
    rawBv = BitVec.ofNat 32 (booth3Raw k.val iter) := by
  have h15 : (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 := rfl
  have hget : ∀ i : Nat, i < 8 → (k.toList.getD i 0#32).toNat = (k.val / 2 ^ (32 * i)) % 2 ^ 32 :=
    by
    rcases k with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
    have h0 := l0.isLt; have h1 := l1.isLt; have h2 := l2.isLt; have h3 := l3.isLt
    have h4 := l4.isLt; have h5 := l5.isLt; have h6 := l6.isLt; have h7 := l7.isLt
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Fe8.val, Fe8.toList, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]; omega)
  dsimp only
  by_cases h0 : iter = 0
  · subst h0
    simp only [↓reduceIte, booth3Raw]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, hget 0 (by decide), BitVec.toNat_ofNat]
    omega
  · simp only [h0, ↓reduceIte, booth3Raw]
    let bit := 3 * iter - 1
    let wi := bit / 32
    let sh := bit % 32
    have hwi : wi < 8 := by dsimp only [wi, bit]; omega
    have hshr : ∀ (x : BitVec 32) (n : Nat), (x.ushiftRight n).toNat = x.toNat / 2 ^ n :=
      fun x n => by
      change (x >>> n).toNat = _; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hbitEq : bit = 32 * wi + sh := by dsimp only [wi, sh]; omega
    by_cases hle28 : sh ≤ 28
    · rw [show (if (3 * iter - 1) % 32 ≤ 28 then _ else _) =
          (k.toList.getD wi 0#32).ushiftRight sh from ite_eq_left hle28]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, hshr, hget wi hwi,
        BitVec.toNat_ofNat]
      have hpow : 2 ^ bit = 2 ^ (32 * wi) * 2 ^ sh := by rw [hbitEq, Nat.pow_add]
      have h32 : 2 ^ 32 = 2 ^ sh * (2 ^ 4 * 2 ^ (28 - sh)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have hmod : ((k.val / 2 ^ (32 * wi)) % 2 ^ 32) / 2 ^ sh % 16 =
          (k.val / 2 ^ bit) % 16 := by
        rw [hpow, ← Nat.div_div_eq_div_mul]
        generalize k.val / 2 ^ (32 * wi) = q
        have hdm := Nat.div_add_mod q (2 ^ 32)
        have : q / 2 ^ sh = (q / 2 ^ 32) * (2 ^ 4 * 2 ^ (28 - sh)) + (q % 2 ^ 32) / 2 ^ sh := by
          have h1 : q = 2 ^ sh * (q / 2 ^ 32 * (2 ^ 4 * 2 ^ (28 - sh))) + q % 2 ^ 32 := by
            rw [h32] at hdm; grind
          conv => lhs; rw [h1]
          rw [Nat.mul_add_div (Nat.two_pow_pos sh)]
        rw [this, show q / 2 ^ 32 * (2 ^ 4 * 2 ^ (28 - sh)) = 16 * (q / 2 ^ 32 * 2 ^ (28 - sh)) by
          have : (2 ^ 4 : Nat) = 16 := rfl; grind, Nat.mul_add_mod]
      rw [hmod, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    · rw [show (if (3 * iter - 1) % 32 ≤ 28 then _ else _) =
          ((k.toList.getD wi 0#32).ushiftRight sh) |||
            (k.toList.getD (wi + 1) 0#32 <<< (32 - sh)) from ite_eq_right hle28]
      have hwi1 : wi + 1 < 8 := by dsimp only [wi, sh, bit] at hle28 ⊢; omega
      have hshCases : sh = 29 ∨ sh = 30 ∨ sh = 31 := by dsimp only [sh]; omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
      have hqW : (k.toList.getD wi 0#32).toNat = (k.val / 2 ^ (32 * wi)) % 2 ^ 32 := hget wi hwi
      have hqW1 : (k.toList.getD (wi + 1) 0#32).toNat =
          (k.val / 2 ^ (32 * (wi + 1))) % 2 ^ 32 := hget (wi + 1) hwi1
      have hdivNext : k.val / 2 ^ (32 * (wi + 1)) = (k.val / 2 ^ (32 * wi)) / 2 ^ 32 := by
        rw [show 32 * (wi + 1) = 32 * wi + 32 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hdivBit : k.val / 2 ^ bit = (k.val / 2 ^ (32 * wi)) / 2 ^ sh := by
        rw [hbitEq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      rw [hdivNext] at hqW1
      rw [hdivBit]
      rcases hshCases with hsh | hsh | hsh <;>
        (have hlo : ((k.toList.getD wi 0#32).ushiftRight sh).toNat < 2 ^ (32 - sh) := by
           rw [hshr, hsh]; have := (k.toList.getD wi 0#32).isLt; omega
         have hor : ∀ (a b : BitVec 32), a.toNat < 2 ^ (32 - sh) →
             (a ||| (b <<< (32 - sh))).toNat % 2 ^ 4 =
               (a.toNat + (b.toNat % 2 ^ (sh - 28)) * 2 ^ (32 - sh)) % 16 := fun a b ha => by
           have hbv : (a ||| (b <<< (32 - sh))).toNat % 2 ^ 4 =
               (a.toNat % 16 ||| ((b.toNat % 16 * 2 ^ (32 - sh)) % 16)) % 16 := by
             rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
             apply Nat.eq_of_testBit_eq; intro i
             rw [Nat.testBit_mod_two_pow, show (16 : Nat) = 2 ^ 4 from rfl,
               Nat.testBit_mod_two_pow]
             by_cases hi : i < 4
             · simp only [hi, decide_true, Bool.true_and, Nat.testBit_or,
                 Nat.testBit_mod_two_pow]
               congr 1
               rw [show decide (i < 32) = true from decide_eq_true (by omega), Bool.true_and]
               by_cases hge : 32 - sh ≤ i
               · have hk : ∀ x : Nat, (x * 2 ^ (32 - sh)).testBit i = x.testBit (i - (32 - sh)) :=
                   by
                   intro x; rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
                     show decide (32 - sh ≤ i) = true from decide_eq_true hge, Bool.true_and]
                 rw [hk, hk, Nat.testBit_mod_two_pow,
                   show decide (i - (32 - sh) < 4) = true from decide_eq_true (by omega),
                   Bool.true_and]
               · have hk : ∀ x : Nat, (x * 2 ^ (32 - sh)).testBit i = false := by
                   intro x; rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
                     show decide (32 - sh ≤ i) = false from decide_eq_false hge, Bool.false_and]
                 rw [hk, hk]
             · simp only [hi, decide_false, Bool.false_and]
           rw [hbv]
           have haLt : a.toNat < 16 := by rw [hsh] at ha; omega
           rw [Nat.mod_eq_of_lt haLt]
           have hfin : ∀ (x : Fin 8) (y : Fin 16), x.val < 2 ^ (32 - sh) →
               (x.val ||| (y.val * 2 ^ (32 - sh) % 16)) % 16 =
                 (x.val + (y.val % 2 ^ (sh - 28)) * 2 ^ (32 - sh)) % 16 := by
             rw [hsh]; decide
           have h :=
             hfin ⟨a.toNat, by rw [hsh] at ha; omega⟩ ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩ ha
           have hbMod : b.toNat % 16 % 2 ^ (sh - 28) = b.toNat % 2 ^ (sh - 28) := by
             rw [hsh]; omega
           simpa only [hbMod] using h
         rw [hor _ _ hlo, hshr, hqW, hqW1, hsh]; omega)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
