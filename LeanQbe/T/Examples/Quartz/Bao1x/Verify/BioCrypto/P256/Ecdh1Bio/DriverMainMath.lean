/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.P256JacBridge

/-!
# 1-Core P-256 ECDH: Pure Main-Loop & Finalization Algebra (`DriverMainMath`)

Zero-Kraken-TCB mathematical bridges connecting:
1. Precomputation table `Tbl4Rep P T` (`1P, 2P, 3P, 4P` in Montgomery 2Y-scaled affine form).
2. Top-window initialization (`w =
  85`) to `Pt2Y.representsMont _ (affScalarMul (booth3Acc k 85) P)`.
3. Signed Booth `w = 3` main-loop step (`iter = 84..0`), including the exact `R == Q` detector at
   `iter = 0` (`k = n256 - 2`) and doubling correction (`2 • R = k • P`).
4. SafeGCD #2 finalization (`montMul X (montMul d d) % p256`) directly to `(p256ScalarMul k (x,
  y)).1`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath (p256MontMul)
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Montgomery / `Pt2Y` Helper Lemmas -/

theorem fromMont_mod_eq (a : Nat) : fromMont (a % p256) = fromMont a := by
  unfold fromMont; rw [Nat.mod_mul_mod]

theorem fromMont_congr {a b : Nat} (h : a % p256 = b % p256) : fromMont a = fromMont b := by
  rw [← fromMont_mod_eq a, h, fromMont_mod_eq b]

theorem fromMont_zero_iff (a : Nat) : fromMont a % p256 = 0 ↔ a % p256 = 0 := by
  have hlt : fromMont a < p256 := Nat.mod_lt _ p256_pos
  rw [Nat.mod_eq_of_lt hlt]
  constructor
  · intro h
    unfold fromMont at h
    have h1 : (a * p256RInv * p256R) % p256 = 0 := by
      rw [Nat.mul_mod (a * p256RInv), h]; simp
    have h2 : (a * (p256R * p256RInv)) % p256 = 0 := by
      simpa [show a * (p256R * p256RInv) = a * p256RInv * p256R by grind] using h1
    rw [Nat.mul_mod, p256R_mul_RInv, Nat.mul_one, Nat.mod_mod] at h2
    exact h2
  · intro h
    unfold fromMont; rw [Nat.mul_mod, h]; simp

theorem fromMont_p256R : fromMont p256R = 1 := by
  unfold fromMont; exact p256R_mul_RInv

theorem fromMont_toMont_fpCong (a : Nat) : FpCong (fromMont (montMul a p256R2) : Int) a := by
  unfold FpCong
  rw [← Int.natCast_emod, ← Int.natCast_emod]
  congr 1
  have h1 : fromMont (montMul a p256R2) = a % p256 := by
    unfold fromMont montMul p256MontMul
    rw [Nat.mod_mul_mod,
      show a * p256R2 * p256RInv * p256RInv = a * (p256R2 * p256RInv * p256RInv) by grind,
      Nat.mul_mod, show (p256R2 * p256RInv * p256RInv) % p256 = 1 by decide,
      Nat.mul_one, Nat.mod_mod]
  rw [h1, Nat.mod_mod]

theorem fromMont_fpCong_of_mod {a b : Nat} (h : a % p256 = b % p256) :
    FpCong (fromMont a : Int) (fromMont b : Int) := by
  rw [fromMont_congr h]

theorem pt2Y_represents_congr {P Q : Pt2Y} {A : AffPt}
    (hX : P.X % p256 = Q.X % p256) (hY : P.Y2 % p256 = Q.Y2 % p256)
    (hZ : P.Z % p256 = Q.Z % p256) (hP : P.represents A) : Q.represents A := by
  cases A with
  | inf => simpa [Pt2Y.represents, hZ] using hP
  | pt x y =>
    rcases hP with ⟨hZnz, hXp, hYp⟩
    have cX : FpCong (Q.X : Int) (P.X : Int) := by
      unfold FpCong; rw [← Int.natCast_emod, ← Int.natCast_emod, hX]
    have cY : FpCong (Q.Y2 : Int) (P.Y2 : Int) := by
      unfold FpCong; rw [← Int.natCast_emod, ← Int.natCast_emod, hY]
    have cZ : FpCong (P.Z : Int) (Q.Z : Int) := by
      unfold FpCong; rw [← Int.natCast_emod, ← Int.natCast_emod, hZ]
    refine ⟨by rwa [← hZ],
      fpCong_trans cX (fpCong_trans hXp (fpCong_mul (fpCong_mul (fpCong_refl _) cZ) cZ)),
      fpCong_trans cY (fpCong_trans hYp
        (fpCong_mul (fpCong_mul (fpCong_mul (fpCong_refl _) cZ) cZ) cZ))⟩

theorem pt2Y_representsMont_congr {P Q : Pt2Y} {A : AffPt}
    (hX : P.X % p256 = Q.X % p256) (hY : P.Y2 % p256 = Q.Y2 % p256)
    (hZ : P.Z % p256 = Q.Z % p256) (hP : P.representsMont A) : Q.representsMont A := by
  unfold Pt2Y.representsMont at hP ⊢
  rw [← fromMont_congr hX, ← fromMont_congr hY, ← fromMont_congr hZ]
  exact hP

theorem pt2Y_representsMont_evalBc9 (ops : List Bc9Op) {S S' : Fin 9 → Nat}
    (hS' : ∀ i, S' i % p256 = evalBc9Mont ops S i % p256) (i : Fin 9) :
    fromMont (S' i) % p256 = evalBc9Fp ops (fun j => fromMont (S j)) i % p256 := by
  rw [fromMont_congr (hS' i), fromMont_evalBc9Mont]

theorem pt2Y_representsMont_dbl {S S' : Fin 9 → Nat} {A : AffPt}
    (hA : A.onCurve) (hrep : Pt2Y.representsMont ⟨S 0, S 1, S 2⟩ A)
    (hS' : ∀ i, S' i % p256 = evalBc9Mont bcDbl2yProg S i % p256) :
    Pt2Y.representsMont ⟨S' 0, S' 1, S' 2⟩ (affAdd A A) := by
  have hfp := bcDbl2y_spec (S := fun j => fromMont (S j)) hA hrep
  unfold Pt2Y.representsMont
  refine pt2Y_represents_congr ?_ ?_ ?_ hfp
  · exact (pt2Y_representsMont_evalBc9 bcDbl2yProg hS' 0).symm
  · exact (pt2Y_representsMont_evalBc9 bcDbl2yProg hS' 1).symm
  · exact (pt2Y_representsMont_evalBc9 bcDbl2yProg hS' 2).symm

/-- Canonical all-zero `Fe8` constant. -/
def fe8Zero : Fe8 := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

theorem fe8Zero_val : fe8Zero.val = 0 := rfl

/-! ## 2. Precomputation Table Predicate (`Tbl4Rep`) & Top-Window Init (`w = 85`) -/

/-- The 4-entry precomputation table `T[0..3]` stores `1P, 2P, 3P, 4P` in Montgomery 2Y-scaled
affine form `(x·R, 2y·R)`. -/
def Tbl4Rep (P : AffPt) (T : Fin 4 → Fe8 × Fe8) : Prop :=
  ∀ j : Fin 4, ∃ xj yj : Nat,
    affScalarMul (j.val + 1) P = .pt xj yj ∧ (AffPt.pt xj yj).onCurve ∧
    FpCong (fromMont (T j).1.val : Int) xj ∧
    FpCong (fromMont (T j).2.val : Int) (2 * (yj : Int))

/-- `ct_scan_tbl` result for `1 ≤ mag ≤ 4` represents `affScalarMul mag P`. -/
theorem ctScanTbl_represents {P : AffPt} {T : Fin 4 → Fe8 × Fe8} {mag : Nat}
    {rx ry : Fe8} (hT : Tbl4Rep P T) (hlo : 1 ≤ mag) (hhi : mag ≤ 4)
    (hres : rx = (T ⟨mag - 1, by omega⟩).1 ∧ ry = (T ⟨mag - 1, by omega⟩).2) :
    ∃ xq yq : Nat,
      affScalarMul mag P = .pt xq yq ∧ (AffPt.pt xq yq).onCurve ∧
      FpCong (fromMont rx.val : Int) xq ∧ FpCong (fromMont ry.val : Int) (2 * (yq : Int)) := by
  obtain ⟨xq, yq, heq, hoc, hx, hy⟩ := hT ⟨mag - 1, by omega⟩
  rw [show mag - 1 + 1 = mag by omega] at heq
  rw [hres.1, hres.2]
  exact ⟨xq, yq, heq, hoc, hx, hy⟩

/-- Top-window initialization (`0x00d8..0x0102`): `(S0, S1, S2)` represents
`affScalarMul (booth3Acc k 85) P`. -/
theorem topWin_representsMont {P : AffPt} {T : Fin 4 → Fe8 × Fe8} {k : Nat}
    {s0 s1 s2 rFe : Fe8} (hT : Tbl4Rep P T) (hk : k < 2 ^ 256) (hrVal : rFe.val % p256 =
      p256R % p256)
    (hscan : let m := booth3Acc k 85
      if m = 0 then s0 = fe8Zero ∧ s1 = fe8Zero
      else s0 = (T ⟨m - 1, by
        have := booth3Acc_85 hk; dsimp only [booth3InitMag] at this; omega⟩).1 ∧
        s1 = (T ⟨m - 1, by
        have := booth3Acc_85 hk; dsimp only [booth3InitMag] at this; omega⟩).2)
    (hs2 : s2 = if booth3Acc k 85 = 0 then fe8Zero else rFe) :
    Pt2Y.representsMont ⟨s0.val, s1.val, s2.val⟩ (affScalarMul (booth3Acc k 85) P) := by
  have hacc85 := booth3Acc_85 hk
  have hle2 : booth3Acc k 85 ≤ 2 := by
    rw [hacc85]; unfold booth3InitMag
    have : k / 2 ^ 254 < 4 := by omega
    omega
  by_cases hm0 : booth3Acc k 85 = 0
  · rw [hm0, affScalarMul_zero]
    rw [ite_eq_left hm0] at hs2
    subst hs2
    unfold Pt2Y.representsMont Pt2Y.represents
    dsimp only; rw [fe8Zero_val]; decide
  · rw [ite_eq_right hm0] at hscan hs2
    obtain ⟨xq, yq, heq, _, hx, hy⟩ :=
      ctScanTbl_represents hT (by omega) (by omega) hscan
    rw [heq, hs2]
    have hR : fromMont rFe.val = 1 := (fromMont_congr hrVal).trans fromMont_p256R
    unfold Pt2Y.representsMont Pt2Y.represents
    dsimp only; rw [hR]
    refine ⟨by decide, ?_, ?_⟩
    · simpa [Int.mul_one] using hx
    · simpa [Int.mul_one] using hy

/-! ## 3. Conditional Negation of 2Y-Scaled Affine Point (`cneg_lazy`) -/

/-- Negating `2·y` modulo `p256` corresponds to `affNeg` on the elliptic curve. -/
theorem cneg_2y_represents {xq yq : Nat} {rx ry ry' : Fe8} {sign : Nat}
    (hoc : (AffPt.pt xq yq).onCurve)
    (hx : FpCong (fromMont rx.val : Int) xq) (hy : FpCong (fromMont ry.val : Int) (2 * (yq : Int)))
    (hsign : sign = 0 ∨ sign = 1)
    (hry' : ry'.val % p256 = if sign = 0 then ry.val % p256 else (p256 - ry.val % p256) % p256) :
    let Q := if sign = 0 then AffPt.pt xq yq else affNeg (.pt xq yq)
    ∃ xq' yq' : Nat, Q = .pt xq' yq' ∧ (AffPt.pt xq' yq').onCurve ∧
      FpCong (fromMont rx.val : Int) xq' ∧ FpCong (fromMont ry'.val : Int) (2 * (yq' : Int)) := by
  rcases hsign with rfl | rfl
  · simp only [↓reduceIte] at hry' ⊢
    exact ⟨xq, yq, rfl, hoc, hx, fpCong_trans (fromMont_fpCong_of_mod hry') hy⟩
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hry' ⊢
    have hnegOc : (affNeg (.pt xq yq)).onCurve := affNeg_onCurve hoc
    have hnegY : FpCong (fromMont ry'.val : Int) (-(fromMont ry.val : Int)) := by
      have hnegRaw : FpCong (ry'.val : Int) (-(ry.val : Int)) := by
        unfold FpCong
        rw [← Int.natCast_emod, hry']
        have hlt := Nat.mod_lt ry.val p256_pos
        by_cases h0 : ry.val % p256 = 0
        · rw [h0, Nat.sub_zero, Nat.mod_self]
          have hdm := Nat.div_add_mod ry.val p256
          have hdvd : (p256 : Int) ∣ (-(ry.val : Int)) :=
            ⟨-((ry.val / p256 : Nat) : Int), by grind⟩
          exact (Int.emod_eq_zero_of_dvd hdvd).symm
        · rw [Nat.mod_eq_of_lt (by omega)]
          have hdm := Nat.div_add_mod ry.val p256
          have hq : -(ry.val : Int) =
              (p256 : Int) * (-((ry.val / p256 : Nat) : Int) - 1) +
                ((p256 - ry.val % p256 : Nat) : Int) := by grind
          rw [hq, Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))]
      have hfm' : FpCong (fromMont ry'.val : Int) ((ry'.val : Int) * p256RInv) := by
        unfold FpCong fromMont
        rw [← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod, Int.natCast_mul]
      have hfm : FpCong (fromMont ry.val : Int) ((ry.val : Int) * p256RInv) := by
        unfold FpCong fromMont
        rw [← Int.natCast_emod, Nat.mod_mod, Int.natCast_emod, Int.natCast_mul]
      have hnegFm : FpCong (-(fromMont ry.val : Int)) (-((ry.val : Int) * p256RInv)) := by
        have := fpCong_sub (fpCong_refl (0 : Int)) hfm; simpa using this
      have hmul := fpCong_mul hnegRaw (fpCong_refl (p256RInv : Int))
      rw [show -(ry.val : Int) * p256RInv = -((ry.val : Int) * p256RInv) by grind] at hmul
      exact fpCong_trans hfm' (fpCong_trans hmul (fpCong_symm hnegFm))
    simp only [affNeg, Nat.mod_eq_of_lt hoc.1, fpOpp, Nat.mod_eq_of_lt hoc.2.1] at hnegOc ⊢
    by_cases hy0 : yq = 0
    · simp only [hy0, Nat.sub_zero, Nat.mod_self] at hnegOc ⊢
      refine ⟨xq, 0, rfl, hnegOc, hx, ?_⟩
      have h0 : FpCong (-(fromMont ry.val : Int)) (-(2 * (0 : Int))) := by
        have := fpCong_sub (fpCong_refl (0 : Int)) (by simpa [hy0] using hy)
        simpa using this
      exact fpCong_trans hnegY (by simpa using h0)
    · have hsubLt : p256 - yq < p256 := by have := hoc.2.1; omega
      simp only [Nat.mod_eq_of_lt hsubLt] at hnegOc ⊢
      refine ⟨xq, p256 - yq, rfl, hnegOc, hx, ?_⟩
      have hyLt : yq < p256 := hoc.2.1
      have hneg2 : FpCong (-(2 * (yq : Int))) (2 * ((p256 - yq : Nat) : Int)) := by
        unfold FpCong
        have : 2 * ((p256 - yq : Nat) : Int) = (p256 : Int) * 2 + (-(2 * (yq : Int))) := by omega
        rw [this, Int.mul_add_emod_self_left]
      have hnegRy : FpCong (-(fromMont ry.val : Int)) (-(2 * (yq : Int))) := by
        have := fpCong_sub (fpCong_refl (0 : Int)) hy; simpa using this
      exact fpCong_trans hnegY (fpCong_trans hnegRy hneg2)

/-! ## 4. Signed Booth `w = 3` Main-Loop Invariant & `iter = 0` Doubling Correction -/

/-- Relate `booth3Digit k w` to signed point addition `affAdd (affScalarMul (8 * acc) P) Q`. -/
private theorem affScalarMul_booth3_step {P : AffPt} (hP : P.onCurve)
    {k w : Nat} :
    let raw := booth3Raw k w
    let sign := booth3Sign raw
    let mag := booth3Mag raw
    let Q := if sign = 0 then affScalarMul mag P else affNeg (affScalarMul mag P)
    affAdd (affScalarMul (8 * booth3Acc k (w + 1)) P) Q = affScalarMul (booth3Acc k w) P := by
  dsimp only
  have hraw : booth3Raw k w < 16 := by
    unfold booth3Raw; split <;> exact Nat.mod_lt _ (by decide)
  have hstep := booth3Acc_step k w
  have hsign : booth3Sign (booth3Raw k w) = 0 ∨ booth3Sign (booth3Raw k w) = 1 := by
    unfold booth3Sign; omega
  have hdig : booth3Digit k w =
      if booth3Sign (booth3Raw k w) = 0 then (booth3Mag (booth3Raw k w) : Int)
      else -(booth3Mag (booth3Raw k w) : Int) := by
    unfold booth3Digit; dsimp only
    rcases hsign with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rcases hsign with hs0 | hs1
  · rw [ite_eq_left hs0]
    rw [ite_eq_left hs0] at hdig
    have hnat : booth3Acc k w = 8 * booth3Acc k (w + 1) + booth3Mag (booth3Raw k w) := by omega
    rw [hnat, affScalarMul_add _ _ hP]
  · rw [ite_eq_right (show booth3Sign (booth3Raw k w) ≠ 0 by omega)]
    rw [ite_eq_right (show booth3Sign (booth3Raw k w) ≠ 0 by omega)] at hdig
    have hnat : booth3Acc k w + booth3Mag (booth3Raw k w) = 8 * booth3Acc k (w + 1) := by omega
    have hmle : booth3Mag (booth3Raw k w) ≤ 8 * booth3Acc k (w + 1) := by omega
    rw [← hnat, affScalarMul_add _ _ hP,
      affAdd_assoc (affScalarMul_onCurve _ hP) (affScalarMul_onCurve _ hP)
        (affNeg_onCurve (affScalarMul_onCurve _ hP)),
      affAdd_neg_self (affScalarMul_onCurve _ hP), affAdd_inf_right]

/-- Two on-curve points `a • P` and `b • P` with `P ≠ .inf`, `n256 • P = .inf` have the same
x-coordinate iff `(a + b) % n256 = 0 ∨ (a - b) % n256 = 0` (for `b ≤ a`). -/
private theorem affScalarMul_x_ne_of_sum_diff {P : AffPt} {a b x1 y1 x2 y2 : Nat}
    (hP : P.onCurve) (hne : P ≠ .inf) (hOrd : affScalarMul n256 P = .inf)
    (ha : affScalarMul a P = .pt x1 y1) (hb : affScalarMul b P = .pt x2 y2)
    (hsum : (a + b) % n256 ≠ 0) (hdiff : ((a : Int) - b) % (n256 : Int) ≠ 0) :
    x1 ≠ x2 := by
  intro hx
  have h1oc : (AffPt.pt x1 y1).onCurve := ha ▸ affScalarMul_onCurve a hP
  have h2oc : (AffPt.pt x2 y2).onCurve := hb ▸ affScalarMul_onCurve b hP
  have hsq : y1 * y1 % p256 = y2 * y2 % p256 := h1oc.2.2.trans (hx ▸ h2oc.2.2).symm
  have hprod : FpCong (((y1 : Int) - y2) * ((y1 : Int) + y2)) 0 := by
    have h1i : (((y1 * y1 : Nat) : Int)) % (p256 : Int) =
      (((y2 * y2 : Nat) : Int)) % (p256 : Int) := by
      rw [← Int.natCast_emod, hsq, Int.natCast_emod]
    unfold FpCong
    rw [show ((y1 : Int) - y2) * (y1 + y2) =
      ((y1 * y1 : Nat) : Int) - ((y2 * y2 : Nat) : Int) by grind,
      Int.sub_emod, h1i, Int.sub_self, Int.zero_emod]
  rcases fpCong_mul_zero_iff hprod with hsub | hadd
  · have hy : y1 = y2 := fpCong_nat_eq h1oc.2.1 h2oc.2.1 (fpCong_zero_iff.mp hsub)
    have hEq : affScalarMul a P = affScalarMul b P := by rw [ha, hb, hx, hy]
    have h0 : affScalarMul (if b ≤ a then a - b else b - a) P = .inf := by
      by_cases hba : b ≤ a
      · rw [ite_eq_left hba]
        have hadd' : affAdd (affScalarMul (a - b) P) (affScalarMul b P) = affScalarMul a P := by
          rw [← affScalarMul_add _ _ hP, Nat.sub_add_cancel hba]
        have hsub' := congrArg (fun q => affAdd q (affNeg (affScalarMul b P))) (hadd'.trans hEq)
        rw [affAdd_assoc (affScalarMul_onCurve _ hP) (affScalarMul_onCurve _ hP)
            (affNeg_onCurve (affScalarMul_onCurve _ hP)),
          affAdd_neg_self (affScalarMul_onCurve _ hP), affAdd_inf_right] at hsub'
        exact hsub'
      · rw [ite_eq_right hba]
        have hadd' : affAdd (affScalarMul (b - a) P) (affScalarMul a P) = affScalarMul b P := by
          rw [← affScalarMul_add _ _ hP, Nat.sub_add_cancel (by omega)]
        have hsub' :=
          congrArg (fun q => affAdd q (affNeg (affScalarMul a P))) (hadd'.trans hEq.symm)
        rw [affAdd_assoc (affScalarMul_onCurve _ hP) (affScalarMul_onCurve _ hP)
            (affNeg_onCurve (affScalarMul_onCurve _ hP)),
          affAdd_neg_self (affScalarMul_onCurve _ hP), affAdd_inf_right] at hsub'
        exact hsub'
    have hmod0 : (if b ≤ a then a - b else b - a) % n256 = 0 :=
      Classical.byContradiction fun hnz => by
        have hneInf := affScalarMul_ne_inf_of_order_n256 hP hne hOrd
          (Nat.pos_of_ne_zero hnz) (Nat.mod_lt _ (by decide))
        rw [← affScalarMul_mod_n256 _ hP hOrd] at hneInf
        exact hneInf h0
    apply hdiff
    by_cases hba : b ≤ a
    · rw [ite_eq_left hba] at hmod0
      rw [show (a : Int) - b = ((a - b : Nat) : Int) by omega, ← Int.natCast_emod, hmod0]; rfl
    · rw [ite_eq_right hba] at hmod0
      have hdvd : (n256 : Int) ∣ ((b - a : Nat) : Int) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [← Int.natCast_emod, hmod0]; rfl)
      have hdvd' : (n256 : Int) ∣ ((a : Int) - b) := by
        rcases hdvd with ⟨c, hc⟩; exact ⟨-c, by grind⟩
      exact Int.emod_eq_zero_of_dvd hdvd'
  · have hmod : (y1 + y2) % p256 = 0 := by
      unfold FpCong at hadd
      rw [show (y1 : Int) + y2 = ((y1 + y2 : Nat) : Int) by omega, ← Int.natCast_emod] at hadd
      exact Int.ofNat.inj hadd
    have hneg : affAdd (.pt x1 y1) (.pt x2 y2) = .inf := by
      have hlt1 := h1oc.2.1; have hlt2 := h2oc.2.1
      have hsum' : y1 + y2 = 0 ∨ y1 + y2 = p256 := by
        have hdm := Nat.div_add_mod (y1 + y2) p256; rw [hmod, Nat.add_zero] at hdm
        have hq : (y1 + y2) / p256 < 2 := Nat.div_lt_of_lt_mul (by omega)
        match hqv : (y1 + y2) / p256 with
        | 0 => left; rw [hqv, Nat.mul_zero] at hdm; omega
        | 1 => right; rw [hqv, Nat.mul_one] at hdm; omega
        | _ + 2 => omega
      have hEqNeg : AffPt.pt x2 y2 = affNeg (.pt x1 y1) := by
        rcases hsum' with h0 | hp
        · have hy1 : y1 = 0 := by omega
          have hy2 : y2 = 0 := by omega
          subst hx; subst hy1; subst hy2; simp [affNeg, Nat.mod_eq_of_lt h1oc.1, fpOpp]
        · have hy1 : y1 ≠ 0 := by omega
          have hy2 : y2 = p256 - y1 := by omega
          subst hx
          simp only [affNeg, Nat.mod_eq_of_lt h1oc.1, fpOpp, Nat.mod_eq_of_lt hlt1,
            Nat.mod_eq_of_lt (show p256 - y1 < p256 by omega), hy2]
      rw [hEqNeg]; exact affAdd_neg_self h1oc
    have hinf : affScalarMul (a + b) P = .inf := by
      rw [affScalarMul_add _ _ hP, ha, hb, hneg]
    have hneInf := affScalarMul_ne_inf_of_order_n256 hP hne hOrd
      (Nat.pos_of_ne_zero hsum) (Nat.mod_lt _ (by decide))
    rw [← affScalarMul_mod_n256 _ hP hOrd] at hneInf
    exact hneInf hinf

/-- **Main-loop single-iteration correctness (`iter = 84..0`):**
After 3 doublings (`R`), Booth recode (`sign`, `mag`), `ct_scan_tbl` + `cneg_lazy` (`Q'`),
`bc_madd_2y` (`M`), and the constant-time `cmov` selections:
- For `1 ≤ iter ≤ 84`: `out` represents `affScalarMul (booth3Acc k iter) P`.
- For `iter = 0`:
  - `dblFlag = (M.Z % p256 == 0) && (M.S7 % p256 == 0) && !isZ && !isMag0` holds iff `k = n256 - 2`.
  - If `dblFlag = false`: `out` represents `affScalarMul k P`.
  - If `dblFlag = true`: `affAdd R_aff R_aff = affScalarMul k P` (where `R` represents `R_aff`). -/
theorem mainIter_step_math {x y k iter : Nat} {T : Fin 4 → Fe8 × Fe8}
    {R0 R1 R2 Qx Qy M0 M1 M2 M7 rFe : Fe8}
    (hP : (AffPt.pt x y).onCurve) (hOrd : affScalarMul n256 (.pt x y) = .inf)
    (hk : k < n256) (hiter : iter ≤ 84) (hT : Tbl4Rep (.pt x y) T)
    (hrVal : rFe.val % p256 = p256R % p256)
    (hR : Pt2Y.representsMont ⟨R0.val, R1.val, R2.val⟩
      (affScalarMul (8 * booth3Acc k (iter + 1)) (.pt x y)))
    (hQ : let raw := booth3Raw k iter
          let sign := booth3Sign raw
          let mag := booth3Mag raw
          mag ≠ 0 →
            let t := T ⟨mag - 1, by
              have hr : raw < 16 := by
                dsimp only [raw]; unfold booth3Raw; split <;> exact Nat.mod_lt _ (by decide)
              have := booth3Mag_le_four raw hr; omega⟩
            Qx = t.1 ∧ Qy.val % p256 =
              if sign = 0 then t.2.val % p256 else (p256 - t.2.val % p256) % p256)
    {S : Fin 9 → Nat}
    (hS0 : S 0 = R0.val) (hS1 : S 1 = R1.val) (hS2 : S 2 = R2.val)
    (hS3 : S 3 = Qx.val) (hS4 : S 4 = Qy.val)
    (hM : M0.val % p256 = evalBc9Mont bcMadd2yProg S 0 % p256 ∧
      M1.val % p256 = evalBc9Mont bcMadd2yProg S 1 % p256 ∧
      M2.val % p256 = evalBc9Mont bcMadd2yProg S 2 % p256 ∧
      M7.val % p256 = evalBc9Mont bcMadd2yProg S 7 % p256) :
    let raw := booth3Raw k iter
    let mag := booth3Mag raw
    let isZ : Bool := decide (R2.val % p256 = 0)
    let isMag0 : Bool := decide (mag = 0)
    let outX : Fe8 := if isMag0 then R0 else if isZ then Qx else M0
    let outY : Fe8 := if isMag0 then R1 else if isZ then Qy else M1
    let outZ : Fe8 := if isMag0 then R2 else if isZ then rFe else M2
    let dblFlag : Bool :=
      decide (M2.val % p256 = 0) && decide (M7.val % p256 = 0) && !isZ && !isMag0
    (1 ≤ iter → Pt2Y.representsMont ⟨outX.val, outY.val, outZ.val⟩
      (affScalarMul (booth3Acc k iter) (.pt x y))) ∧
    (iter = 0 →
      (dblFlag = true ↔ k = n256 - 2) ∧
      (dblFlag = false → Pt2Y.representsMont ⟨outX.val, outY.val, outZ.val⟩
        (affScalarMul k (.pt x y))) ∧
      (dblFlag = true →
        affAdd (affScalarMul (8 * booth3Acc k 1) (.pt x y))
          (affScalarMul (8 * booth3Acc k 1) (.pt x y)) = affScalarMul k (.pt x y))) := by
  dsimp only
  have hne : AffPt.pt x y ≠ .inf := fun h => by cases h
  have hraw : booth3Raw k iter < 16 := by
    unfold booth3Raw; split <;> exact Nat.mod_lt _ (by decide)
  have hmLe4 : booth3Mag (booth3Raw k iter) ≤ 4 := booth3Mag_le_four _ hraw
  have hsign : booth3Sign (booth3Raw k iter) = 0 ∨ booth3Sign (booth3Raw k iter) = 1 := by
    unfold booth3Sign; omega
  have hstepPt := affScalarMul_booth3_step hP (k := k) (w := iter)
  by_cases hm0 : booth3Mag (booth3Raw k iter) = 0
  · -- Case 1: mag = 0 (skip addition, keep R)
    have hdig0 : booth3Digit k iter = 0 := by
      unfold booth3Digit; dsimp only; split <;> omega
    have haccEq : booth3Acc k iter = 8 * booth3Acc k (iter + 1) := by
      have := booth3Acc_step k iter; omega
    have hisM : decide (booth3Mag (booth3Raw k iter) = 0) = true := decide_eq_true hm0
    simp only [hisM, ↓reduceIte, Bool.not_true, Bool.and_false]
    refine ⟨fun _ => by rw [haccEq]; exact hR, fun hi0 => ?_⟩
    subst hi0
    rw [booth3Acc_zero] at haccEq
    refine ⟨⟨(fun h => nomatch h), fun hkEq => ?_⟩, fun _ => by rw [haccEq]; exact hR,
      fun h => nomatch h⟩
    subst hkEq
    have : booth3Mag (booth3Raw (n256 - 2) 0) = 1 := by decide
    omega
  · -- Case 2: 1 ≤ mag ≤ 4
    have hisM : decide (booth3Mag (booth3Raw k iter) = 0) = false := decide_eq_false hm0
    have hQ := hQ hm0
    obtain ⟨xq0, yq0, hq0Eq, hq0Oc, hqx0, hqy0⟩ :=
      ctScanTbl_represents hT (by omega) hmLe4 ⟨rfl, rfl⟩
    obtain ⟨xq, yq, hqEq, hqOc, hqx, hqy⟩ :=
      cneg_2y_represents (rx := Qx) hq0Oc (by rw [hQ.1]; exact hqx0) hqy0 hsign hQ.2
    have hqFull : (if booth3Sign (booth3Raw k iter) = 0 then
        affScalarMul (booth3Mag (booth3Raw k iter)) (.pt x y)
        else affNeg (affScalarMul (booth3Mag (booth3Raw k iter)) (.pt x y))) = .pt xq yq := by
      rw [hq0Eq]; exact hqEq
    have hdigNz : booth3Digit k iter ≠ 0 := by
      unfold booth3Digit; dsimp only; split <;> omega
    by_cases hR0 : R2.val % p256 = 0
    · -- Subcase 2a: R is infinity (acc(iter+1) = 0)
      have hisZ : decide (R2.val % p256 = 0) = true := decide_eq_true hR0
      simp only [hisM, hisZ, ↓reduceIte, Bool.not_true, Bool.and_false]
      have hRinf : affScalarMul (8 * booth3Acc k (iter + 1)) (.pt x y) = .inf := by
        cases hEq : affScalarMul (8 * booth3Acc k (iter + 1)) (.pt x y) with
        | inf => rfl
        | pt xr yr =>
          rw [hEq] at hR
          have hz0 : fromMont R2.val % p256 = 0 := (fromMont_zero_iff R2.val).mpr hR0
          exact absurd hz0 hR.1
      have hQrep : Pt2Y.representsMont ⟨Qx.val, Qy.val, rFe.val⟩ (.pt xq yq) := by
        have hR1 : fromMont rFe.val = 1 := (fromMont_congr hrVal).trans fromMont_p256R
        unfold Pt2Y.representsMont Pt2Y.represents
        dsimp only; rw [hR1]
        exact ⟨by decide, by simpa [Int.mul_one] using hqx, by simpa [Int.mul_one] using hqy⟩
      have hRes : affScalarMul (booth3Acc k iter) (.pt x y) = .pt xq yq := by
        rw [← hstepPt, hRinf, hqFull, affAdd_inf_left]
      refine ⟨fun _ => by rw [hRes]; exact hQrep, fun hi0 => ?_⟩
      subst hi0
      rw [booth3Acc_zero] at hRes
      refine ⟨⟨(fun h => nomatch h), fun hkEq => ?_⟩, fun _ => by rw [hRes]; exact hQrep,
        fun h => nomatch h⟩
      subst hkEq
      have h8acc : 8 * booth3Acc (n256 - 2) 1 = n256 - 1 := by decide
      rw [h8acc] at hRinf
      exact False.elim (affScalarMul_ne_inf_of_order_n256 hP hne hOrd (by decide) (by decide) hRinf)
    · -- Subcase 2b: R is finite (acc(iter+1) > 0) and mag > 0
      have hisZ : decide (R2.val % p256 = 0) = false := decide_eq_false hR0
      simp only [hisM, hisZ, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
      have hRneInf : affScalarMul (8 * booth3Acc k (iter + 1)) (.pt x y) ≠ .inf := by
        intro hinf; rw [hinf] at hR
        exact hR0 ((fromMont_zero_iff R2.val).mp hR)
      have haccPos : 0 < booth3Acc k (iter + 1) :=
        Classical.byContradiction fun h0 => by
          have ha0 : booth3Acc k (iter + 1) = 0 := by omega
          rw [ha0, Nat.mul_zero, affScalarMul_zero] at hRneInf
          exact hRneInf rfl
      cases hReq : affScalarMul (8 * booth3Acc k (iter + 1)) (.pt x y) with
      | inf => exact absurd hReq hRneInf
      | pt xr yr =>
        rw [hReq] at hR
        have hRoc : (AffPt.pt xr yr).onCurve := hReq ▸ affScalarMul_onCurve _ hP
        have ⟨hM0, hM1, hM2, hM7⟩ := hM
        have hMspec := bcMadd2y_spec (S := fun j => fromMont (S j)) hRoc hqOc
          (by rw [hS0, hS1, hS2]; exact hR)
          (by rw [hS3]; exact hqx) (by rw [hS4]; exact hqy)
        have hfm0 : fromMont M0.val % p256 = evalBc9Fp bcMadd2yProg (fun j =>
          fromMont (S j)) 0 % p256 := by
          rw [fromMont_congr hM0, fromMont_evalBc9Mont]
        have hfm1 : fromMont M1.val % p256 = evalBc9Fp bcMadd2yProg (fun j =>
          fromMont (S j)) 1 % p256 := by
          rw [fromMont_congr hM1, fromMont_evalBc9Mont]
        have hfm2 : fromMont M2.val % p256 = evalBc9Fp bcMadd2yProg (fun j =>
          fromMont (S j)) 2 % p256 := by
          rw [fromMont_congr hM2, fromMont_evalBc9Mont]
        have hfm7 : fromMont M7.val % p256 = evalBc9Fp bcMadd2yProg (fun j =>
          fromMont (S j)) 7 % p256 := by
          rw [fromMont_congr hM7, fromMont_evalBc9Mont]
        have hMrep_of_ne : xr ≠ xq →
            Pt2Y.representsMont ⟨M0.val, M1.val, M2.val⟩
              (affScalarMul (booth3Acc k iter) (.pt x y)) := fun hneX => by
          rw [← hstepPt, hReq, hqFull]
          exact pt2Y_represents_congr hfm0.symm hfm1.symm hfm2.symm (hMspec.1 hneX)
        constructor
        · -- `1 ≤ iter`: exception-free (`xr ≠ xq`)
          intro hiter1
          have ⟨hs1, hs2, hle⟩ := booth3_window_ne_pm_of_pos hk hiter1 haccPos hdigNz
          have hxrNe : xr ≠ xq := by
            have hqX : xq = xq0 := by
              rcases hsign with hs0 | hs1'
              · rw [ite_eq_left hs0] at hqEq; cases hqEq; rfl
              · rw [ite_eq_right (show booth3Sign (booth3Raw k iter) ≠ 0 by omega)] at hqEq
                simp only [affNeg, Nat.mod_eq_of_lt hq0Oc.1] at hqEq
                cases hqEq; rfl
            rw [hqX]
            refine affScalarMul_x_ne_of_sum_diff hP hne hOrd hReq hq0Eq hs1 ?_
            rw [show ((8 * booth3Acc k (iter + 1) : Nat) : Int) - booth3Mag (booth3Raw k iter) =
              ((8 * booth3Acc k (iter + 1) - booth3Mag (booth3Raw k iter) : Nat) : Int) by omega,
              ← Int.natCast_emod]
            intro h0; exact hs2 (Int.ofNat.inj h0)
          exact hMrep_of_ne hxrNe
        · -- `iter = 0`: `dblFlag = true ↔ k = n256 - 2`
          intro hi0
          subst hi0
          have hk1 : 1 ≤ k :=
            Classical.byContradiction fun hk0 => by
              have : k = 0 := by omega
              subst this
              have : booth3Mag (booth3Raw 0 0) = 0 := by decide
              exact hm0 this
          have ⟨hsum0, ⟨hpos0, hlt0⟩, hdiffIff⟩ := booth3_win0_cases hk1 hk haccPos hdigNz
          have h4n : 4 < n256 := by decide
          have hqNeg : affScalarMul ((n256 - booth3Mag (booth3Raw k 0)) % n256) (.pt x y) =
              affNeg (.pt xq0 yq0) := by
            have h1 := affScalarMul_add (n256 - booth3Mag (booth3Raw k 0))
              (booth3Mag (booth3Raw k 0)) hP
            rw [Nat.sub_add_cancel (by omega), hOrd, hq0Eq] at h1
            have h2 := congrArg (fun q => affAdd q (affNeg (.pt xq0 yq0))) h1.symm
            rw [affAdd_assoc (affScalarMul_onCurve _ hP) hq0Oc (affNeg_onCurve hq0Oc),
              affAdd_neg_self hq0Oc, affAdd_inf_right, affAdd_inf_left] at h2
            rw [← affScalarMul_mod_n256 _ hP hOrd]
            exact h2
          have hqAsMul : ∃ b : Nat, b < n256 ∧
              affScalarMul b (.pt x y) = .pt xq yq ∧
              ((b : Int) % n256 = (booth3Digit k 0) % n256) := by
            have hdig0 : booth3Digit k 0 =
                if booth3Sign (booth3Raw k 0) = 0 then (booth3Mag (booth3Raw k 0) : Int)
                else -(booth3Mag (booth3Raw k 0) : Int) := by
              unfold booth3Digit; dsimp only
              rcases hsign with hs0 | hs1'
              · rw [hs0]; simp
              · rw [hs1']; simp
            rw [hdig0]
            rcases hsign with hs0 | hs1'
            · rw [ite_eq_left hs0] at hqEq ⊢
              refine ⟨booth3Mag (booth3Raw k 0), by omega, by rw [hq0Eq]; exact hqEq, rfl⟩
            · rw [ite_eq_right (show booth3Sign (booth3Raw k 0) ≠ 0 by omega)] at hqEq ⊢
              refine ⟨n256 - booth3Mag (booth3Raw k 0), by omega, ?_, ?_⟩
              · rw [← Nat.mod_eq_of_lt (show n256 - booth3Mag (booth3Raw k 0) < n256 by omega),
                  hqNeg]; exact hqEq
              · have : ((n256 - booth3Mag (booth3Raw k 0) : Nat) : Int) =
                    (n256 : Int) * 1 + (-(booth3Mag (booth3Raw k 0) : Int)) := by omega
                rw [this, Int.mul_add_emod_self_left]
          obtain ⟨bq, hbqLt, hbqEq, hbqMod⟩ := hqAsMul
          have hM2zero : M2.val % p256 = 0 ↔
              evalBc9Fp bcMadd2yProg (fun j => fromMont (S j)) 2 % p256 = 0 := by
            rw [← fromMont_zero_iff M2.val, hfm2]
          have hM7zero : M7.val % p256 = 0 ↔
              evalBc9Fp bcMadd2yProg (fun j => fromMont (S j)) 7 % p256 = 0 := by
            rw [← fromMont_zero_iff M7.val, hfm7]
          have hdblIff : (decide (M2.val % p256 = 0) && decide (M7.val % p256 = 0)) = true ↔
              k = n256 - 2 := by
            rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, hM2zero, hM7zero]
            constructor
            · rintro ⟨hz2, hz7⟩
              have hxrEq : xr = xq :=
                Classical.byContradiction fun hneX => by
                  cases hAdd : affAdd (.pt xr yr) (.pt xq yq) with
                  | inf => exact hneX ((affAdd_pt_eq_pt_iff hRoc hqOc).1.mp hAdd).1
                  | pt x3 y3 =>
                    have hr := hMspec.1 hneX
                    rw [hAdd] at hr
                    exact hr.1 hz2
              have hyrEq : yr = yq := (hMspec.2 hxrEq).2.mp hz7
              have hEqPt : affScalarMul (8 * booth3Acc k 1) (.pt x y) = affScalarMul bq (.pt x y) :=
                by
                rw [hReq, hbqEq, hxrEq, hyrEq]
              have hdiff0 : (((8 * booth3Acc k 1 : Nat) : Int) - booth3Digit k 0) % (n256 : Int) =
                0 := by
                have hdiffB : (((8 * booth3Acc k 1 : Nat) : Int) - bq) % (n256 : Int) = 0 :=
                  Classical.byContradiction fun hdnz => by
                    have hsumNz : (8 * booth3Acc k 1 + bq) % n256 ≠ 0 := by
                      intro hs0
                      have hsumI : (((8 * booth3Acc k 1 : Nat) : Int) +
                        booth3Digit k 0) % (n256 : Int) = 0 := by
                        rw [Int.add_emod, ← hbqMod, ← Int.add_emod,
                          show ((8 * booth3Acc k 1 : Nat) : Int) + bq =
                            ((8 * booth3Acc k 1 + bq : Nat) : Int) by omega,
                          ← Int.natCast_emod, hs0]; rfl
                      rw [hsum0, ← Int.natCast_emod, Nat.mod_eq_of_lt hk] at hsumI
                      have := Int.ofNat.inj hsumI; omega
                    exact absurd hxrEq
                      (affScalarMul_x_ne_of_sum_diff hP hne hOrd hReq hbqEq hsumNz hdnz)
                rw [Int.sub_emod, ← hbqMod, ← Int.sub_emod]; exact hdiffB
              exact hdiffIff.mp hdiff0
            · intro hkEq
              have hdiff0 := hdiffIff.mpr hkEq
              have hEqPt : affScalarMul (8 * booth3Acc k 1) (.pt x y) = affScalarMul bq (.pt x y) :=
                by
                have hmodEq : (8 * booth3Acc k 1) % n256 = bq % n256 := by
                  have h1 : (((8 * booth3Acc k 1 : Nat) : Int) - bq) % (n256 : Int) = 0 := by
                    rw [Int.sub_emod, hbqMod, ← Int.sub_emod]; exact hdiff0
                  have h2 : ((8 * booth3Acc k 1 : Nat) : Int) % n256 = (bq : Int) % n256 := by
                    have hd := Int.dvd_of_emod_eq_zero h1
                    rcases hd with ⟨c, hc⟩
                    rw [show ((8 * booth3Acc k 1 : Nat) : Int) = (n256 : Int) * c + bq by omega,
                      Int.mul_add_emod_self_left]
                  rw [← Int.natCast_emod, ← Int.natCast_emod] at h2
                  exact Int.ofNat.inj h2
                rw [affScalarMul_mod_n256 (8 * booth3Acc k 1) hP hOrd, hmodEq,
                  ← affScalarMul_mod_n256 bq hP hOrd]
              rw [hReq, hbqEq] at hEqPt
              cases hEqPt
              exact ⟨(hMspec.2 rfl).1, (hMspec.2 rfl).2.mpr rfl⟩
          refine ⟨hdblIff, fun hfalse => ?_, fun htrue => ?_⟩
          · have hkNe : k ≠ n256 - 2 := fun h => by rw [hdblIff.mpr h] at hfalse; cases hfalse
            have hxrNe : xr ≠ xq := by
              refine affScalarMul_x_ne_of_sum_diff hP hne hOrd hReq hbqEq ?_ ?_
              · intro hs0
                have hsumI : (((8 * booth3Acc k 1 : Nat) : Int) + booth3Digit k 0) % (n256 : Int) =
                  0 := by
                  rw [Int.add_emod, ← hbqMod, ← Int.add_emod,
                    show ((8 * booth3Acc k 1 : Nat) : Int) + bq =
                      ((8 * booth3Acc k 1 + bq : Nat) : Int) by omega,
                    ← Int.natCast_emod, hs0]; rfl
                rw [hsum0, ← Int.natCast_emod, Nat.mod_eq_of_lt hk] at hsumI
                have := Int.ofNat.inj hsumI; omega
              · intro hd0
                have : (((8 * booth3Acc k 1 : Nat) : Int) - booth3Digit k 0) % (n256 : Int) = 0 :=
                  by
                  rw [Int.sub_emod, ← hbqMod, ← Int.sub_emod]; exact hd0
                exact hkNe (hdiffIff.mp this)
            have hrep := hMrep_of_ne hxrNe
            rwa [booth3Acc_zero] at hrep
          · have hkEq := hdblIff.mp htrue
            subst hkEq
            have h8acc : 8 * booth3Acc (n256 - 2) 1 = n256 - 1 := by decide
            rw [h8acc, ← affScalarMul_add _ _ hP, affScalarMul_mod_n256 _ hP hOrd,
              show (n256 - 1 + (n256 - 1)) % n256 = n256 - 2 by decide]

/-! ## 5. Finalization (`safegcd_inv_p` #2 + `2 × fe_mul` + `fe_freeze` → `p256ScalarMul`) -/

/-- Connects SafeGCD #2 + `d²` + `X_fin · d²` + `fe_freeze` directly to
`(p256ScalarMul k (x, y)).1`! -/
theorem finalize_x_eq_p256ScalarMul {x y k : Nat} {Xfin Yfin Zfin dFe t1 t2 outFe : Fe8}
    (hk : k < n256)
    (hP : (AffPt.pt x y).onCurve)
    (hFin : Pt2Y.representsMont ⟨Xfin.val, Yfin.val, Zfin.val⟩ (affScalarMul k (.pt x y)))
    (hdNz : Zfin.val % p256 ≠ 0 →
      (dFe.val * (Zfin.val % p256)) % p256 = (2 ^ 600 * constE0Fin) % p256)
    (hdZ : Zfin.val % p256 = 0 → dFe.val % p256 = 0)
    (ht1 : t1.val % p256 = montMul dFe.val dFe.val % p256)
    (ht2 : t2.val % p256 = montMul Xfin.val t1.val % p256)
    (hout : outFe.val = t2.val % p256) :
    outFe.val = (p256ScalarMul k x y).1 := by
  have hk256 : k < 2 ^ 256 := Nat.lt_trans hk n256_lt_pow256
  have hbridge := (p256ScalarMul_eq_affScalarMul hk256 hP).1
  have ht2eq : outFe.val = montMul Xfin.val (montMul dFe.val dFe.val) := by
    rw [hout, ht2]
    unfold montMul p256MontMul at ht1 ⊢
    rw [Nat.mod_mod, Nat.mul_mod (Xfin.val * t1.val), Nat.mul_mod Xfin.val t1.val, ht1,
      Nat.mod_mod, ← Nat.mul_mod Xfin.val _, ← Nat.mul_mod (Xfin.val * _)]
    symm
    rw [Nat.mul_mod (Xfin.val * (dFe.val * dFe.val * p256RInv % p256)),
      Nat.mul_mod Xfin.val (dFe.val * dFe.val * p256RInv % p256), Nat.mod_mod,
      ← Nat.mul_mod Xfin.val _, ← Nat.mul_mod (Xfin.val * _)]
  cases hA : affScalarMul k (.pt x y) with
  | inf =>
    rw [hA] at hFin hbridge
    have hz0 : Zfin.val % p256 = 0 := (fromMont_zero_iff Zfin.val).mp hFin
    have hd0 : dFe.val % p256 = 0 := hdZ hz0
    have hmul0 : montMul Xfin.val (montMul dFe.val dFe.val) = 0 := by
      unfold montMul p256MontMul
      rw [Nat.mul_mod (dFe.val * dFe.val), Nat.mul_mod dFe.val dFe.val, hd0]
      simp
    rw [ht2eq, hmul0, hbridge]; simp [AffPt.toPair]
  | pt xOut yOut =>
    rw [hA] at hFin hbridge
    have hoc : (AffPt.pt xOut yOut).onCurve := hA ▸ affScalarMul_onCurve k hP
    rcases hFin with ⟨hZfmNz, hXfm, _⟩
    have hZmodNz : Zfin.val % p256 ≠ 0 := fun h => hZfmNz ((fromMont_zero_iff Zfin.val).mpr h)
    have hZm : FpCong (Zfin.val : Int) ((fromMont Zfin.val : Int) * p256R) := by
      unfold FpCong fromMont
      rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]
      congr 1
      rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod Zfin.val,
        show (p256RInv * p256R) % p256 = 1 by rw [Nat.mul_comm]; exact p256R_mul_RInv,
        Nat.mul_one, Nat.mod_mod]
    have hXm : FpCong (Xfin.val : Int)
        ((xOut : Int) * fromMont Zfin.val * fromMont Zfin.val * p256R) := by
      have hX1 : FpCong (Xfin.val : Int) ((fromMont Xfin.val : Int) * p256R) := by
        unfold FpCong fromMont
        rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]; congr 1
        rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod Xfin.val,
          show (p256RInv * p256R) % p256 = 1 by rw [Nat.mul_comm]; exact p256R_mul_RInv,
          Nat.mul_one, Nat.mod_mod]
      exact fpCong_trans hX1 (fpCong_mul hXfm (fpCong_refl _))
    have hdCong : FpCong ((dFe.val : Int) * Zfin.val) ((2 ^ 600 : Nat) * constE0Fin) := by
      unfold FpCong
      have h1 : (dFe.val * Zfin.val) % p256 = (dFe.val * (Zfin.val % p256)) % p256 := by
        rw [Nat.mul_mod dFe.val Zfin.val, Nat.mul_mod dFe.val (Zfin.val % p256), Nat.mod_mod]
      rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod, h1,
        hdNz hZmodNz]
    have hrec := safegcd_e0_fin_recovery hZfmNz hXm hZm hdCong
    rw [ht2eq, hrec, Nat.mod_eq_of_lt hoc.1, hbridge]; simp [AffPt.toPair, Nat.mod_eq_of_lt hoc.1]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
