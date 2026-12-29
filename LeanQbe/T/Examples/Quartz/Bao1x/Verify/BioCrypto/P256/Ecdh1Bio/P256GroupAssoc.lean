/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.P256GroupBase

/-!
# NIST P-256 Affine Associativity & Scalar Multiplication Laws (`P256.Ecdh1Bio.P256GroupAssoc`)

Zero-Kraken-TCB proof of unconditional elliptic curve associativity (`affAdd_assoc`) on
NIST P-256 (`E(F_{p256})`), scalar multiplication homomorphisms (`affScalarMul_add`,
`affScalarMul_mul`, `affScalarMul_neg`, `affScalarMul_mod_n256`), and the prime-order
subgroup theorem (`affScalarMul_ne_inf_of_order_n256`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

private theorem affAdd_assoc_general {x1 y1 x2 y2 x3 y3 x12 y12 x23 y23 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve)
    (h3 : (AffPt.pt x3 y3).onCurve)
    (h12 : affAdd (.pt x1 y1) (.pt x2 y2) = .pt x12 y12)
    (h23 : affAdd (.pt x2 y2) (.pt x3 y3) = .pt x23 y23)
    (hneA : x12 ≠ x3) (hneB : x23 ≠ x1) :
    affAdd (.pt x12 y12) (.pt x3 y3) = affAdd (.pt x1 y1) (.pt x23 y23) := by
  have hP12 : (AffPt.pt x12 y12).onCurve := h12 ▸ affAdd_onCurve h1 h2
  have hP23 : (AffPt.pt x23 y23).onCurve := h23 ▸ affAdd_onCurve h2 h3
  obtain ⟨hx12, _, l12, hs12⟩ := (affAdd_pt_eq_pt_iff h1 h2).2 x12 y12 h12
  obtain ⟨hx23, _, l23, hs23⟩ := (affAdd_pt_eq_pt_iff h2 h3).2 x23 y23 h23
  have hA_ne : affAdd (.pt x12 y12) (.pt x3 y3) ≠ .inf := fun h =>
    hneA ((affAdd_pt_eq_pt_iff hP12 h3).1.mp h).1
  have hB_ne : affAdd (.pt x1 y1) (.pt x23 y23) ≠ .inf := fun h =>
    hneB ((affAdd_pt_eq_pt_iff h1 hP23).1.mp h).1.symm
  cases hA : affAdd (.pt x12 y12) (.pt x3 y3) with
  | inf => exact absurd hA hA_ne
  | pt xA yA =>
    cases hB : affAdd (.pt x1 y1) (.pt x23 y23) with
    | inf => exact absurd hB hB_ne
    | pt xB yB =>
      obtain ⟨hxA, hyA, lA, hsA⟩ := (affAdd_pt_eq_pt_iff hP12 h3).2 xA yA hA
      obtain ⟨hxB, hyB, lB, hsB⟩ := (affAdd_pt_eq_pt_iff h1 hP23).2 xB yB hB
      let y1' : Int := y2 - l12 * (x2 - x1)
      let y3' : Int := y2 + l23 * (x3 - x2)
      let x12' : Int := l12 * l12 - x1 - x2
      let y12' : Int := l12 * (x1 - x12') - y1'
      let x23' : Int := l23 * l23 - x2 - x3
      let y23' : Int := l23 * (x2 - x23') - y2
      have cy1 : FpCong (y1 : Int) y1' := by
        have h := fpCong_sub (fpCong_refl (y2 : Int)) (fpCong_symm hs12.hline)
        have hL : (y2 : Int) - ((y2 : Int) - y1) = y1 := by omega
        have hR : (y2 : Int) - ((x2 : Int) - x1) * l12 = y1' := by dsimp only [y1']; grind
        rw [hL, hR] at h; exact h
      have cy3 : FpCong (y3 : Int) y3' := by
        have h := fpCong_add (fpCong_refl (y2 : Int)) (fpCong_symm hs23.hline)
        have hL : (y2 : Int) + ((y3 : Int) - y2) = y3 := by omega
        have hR : (y2 : Int) + ((x3 : Int) - x2) * l23 = y3' := by dsimp only [y3']; grind
        rw [hL, hR] at h; exact h
      have cx12 : FpCong (x12 : Int) x12' := hs12.hx3
      have cy12 : FpCong (y12 : Int) y12' :=
        fpCong_trans hs12.hy3 (fpCong_sub (fpCong_mul (fpCong_refl l12)
          (fpCong_sub (fpCong_refl (x1 : Int)) cx12)) cy1)
      have cx23 : FpCong (x23 : Int) x23' := hs23.hx3
      have cy23 : FpCong (y23 : Int) y23' :=
        fpCong_trans hs23.hy3 (fpCong_sub (fpCong_mul (fpCong_refl l23)
          (fpCong_sub (fpCong_refl (x2 : Int)) cx23)) (fpCong_refl (y2 : Int)))
      have hD : FpCong (2 * (y2 : Int) * (l23 - l12) +
          (-l12 * l12 * x1 + l12 * l12 * x2 - l23 * l23 * x2 + l23 * l23 * x3 +
           x1 * x1 + x1 * x2 - x2 * x3 - x3 * x3)) 0 := by
        have hE1 := fpCong_trans (fpCong_mul (fpCong_add (fpCong_refl (y2 : Int))
          (fpCong_symm cy1)) (fpCong_refl l12)) hs12.hslope
        have hE2 := fpCong_trans (fpCong_mul (fpCong_add (fpCong_symm cy3)
          (fpCong_refl (y2 : Int))) (fpCong_refl l23)) hs23.hslope
        have hsub := fpCong_zero_iff.mpr (fpCong_sub hE2 hE1)
        have heq : (y3' + y2) * l23 - (y2 + y1') * l12 -
            ((x3 * x3 + x2 * x3 + x2 * x2 - 3) - (x2 * x2 + x1 * x2 + x1 * x1 - 3)) =
            2 * (y2 : Int) * (l23 - l12) +
            (-l12 * l12 * x1 + l12 * l12 * x2 - l23 * l23 * x2 + l23 * l23 * x3 +
             x1 * x1 + x1 * x2 - x2 * x3 - x3 * x3) := by
          dsimp only [y1', y3']; grind
        rwa [heq] at hsub
      let denA : Int := x3 - x12'
      let numA : Int := y3' - y12'
      let denB : Int := x23' - x1
      let numB : Int := y23' - y1'
      have hdenA_nz : ¬ FpCong denA 0 := fun h0 => by
        have h := fpCong_trans (fpCong_sub (fpCong_refl (x3 : Int)) cx12) h0
        exact hneA (fpCong_nat_eq h3.1 hx12 (fpCong_zero_iff.mp h)).symm
      have hdenB_nz : ¬ FpCong denB 0 := fun h0 => by
        have h := fpCong_trans (fpCong_sub cx23 (fpCong_refl (x1 : Int))) h0
        exact hneB (fpCong_nat_eq hx23 h1.1 (fpCong_zero_iff.mp h))
      have hlA : FpCong (denA * lA) numA :=
        fpCong_trans (fpCong_mul (fpCong_sub (fpCong_refl (x3 : Int)) (fpCong_symm cx12))
          (fpCong_refl lA)) (fpCong_trans hsA.hline (fpCong_sub cy3 cy12))
      have hlB : FpCong (denB * lB) numB :=
        fpCong_trans (fpCong_mul (fpCong_sub (fpCong_symm cx23) (fpCong_refl (x1 : Int)))
          (fpCong_refl lB)) (fpCong_trans hsB.hline (fpCong_sub cy23 cy1))
      have hxAB : FpCong (xA : Int) (xB : Int) := by
        have hpx := poly_assoc_x x1 x2 x3 y2 l12 l23
        dsimp only at hpx
        have hR0 : FpCong (numA * numA * (denB * denB) - numB * numB * (denA * denA) -
            denA * denA * (denB * denB) * (x12' + x3 - x1 - x23')) 0 := by
          rw [hpx]; simpa using fpCong_mul (fpCong_refl _) hD
        have hsub : FpCong (denA * denA * (denB * denB) * ((xA : Int) - (xB : Int))) 0 := by
          have h1' :=
            fpCong_sub (fpCong_trans hsA.hx3 (fpCong_sub (fpCong_sub (fpCong_refl (lA * lA))
            cx12) (fpCong_refl (x3 : Int))))
            (fpCong_trans hsB.hx3 (fpCong_sub (fpCong_sub (fpCong_refl (lB * lB))
              (fpCong_refl (x1 : Int))) cx23))
          have h2' := fpCong_mul (fpCong_refl (denA * denA * (denB * denB))) h1'
          have h3' : denA * denA * (denB * denB) *
              ((lA * lA - x12' - x3) - (lB * lB - x1 - x23')) =
              (denA * lA) * (denA * lA) * (denB * denB) -
              (denB * lB) * (denB * lB) * (denA * denA) -
              denA * denA * (denB * denB) * (x12' + x3 - x1 - x23') := by grind
          rw [h3'] at h2'
          have h4 := fpCong_sub (fpCong_sub
            (fpCong_mul (fpCong_mul hlA hlA) (fpCong_refl (denB * denB)))
            (fpCong_mul (fpCong_mul hlB hlB) (fpCong_refl (denA * denA))))
            (fpCong_refl (denA * denA * (denB * denB) * (x12' + x3 - x1 - x23')))
          exact fpCong_trans h2' (fpCong_trans h4 hR0)
        have hden_nz : ¬ FpCong (denA * denA * (denB * denB)) 0 := fun h0 => by
          rcases fpCong_mul_zero_iff h0 with hA2 | hB2
          · exact (fpCong_mul_zero_iff hA2).elim hdenA_nz hdenA_nz
          · exact (fpCong_mul_zero_iff hB2).elim hdenB_nz hdenB_nz
        exact fpCong_zero_iff.mp ((fpCong_mul_zero_iff hsub).resolve_left hden_nz)
      have hyAB : FpCong (yA : Int) (yB : Int) := by
        have hpy := poly_assoc_y x1 x2 x3 y2 l12 l23
        dsimp only at hpy
        have hRy0 : FpCong ((numA * denB - numB * denA) * (-(numB * numB - denB * denB * (x1 +
          x23'))) +
            denB * denB * (numA * denB * x12' - numB * denA * x1 + (y1' - y12') * denA * denB)) 0 :=
              by
          rw [hpy]; simpa using fpCong_mul (fpCong_refl _) hD
        have hxB' : FpCong (denB * denB * (xB : Int)) (numB * numB - denB * denB * (x1 + x23')) :=
          by
          have h1' := fpCong_trans hsB.hx3 (fpCong_sub (fpCong_sub (fpCong_refl (lB * lB))
            (fpCong_refl (x1 : Int))) cx23)
          have h2' := fpCong_mul (fpCong_refl (denB * denB)) h1'
          have h3' : denB * denB * (lB * lB - x1 - x23') =
              (denB * lB) * (denB * lB) - denB * denB * (x1 + x23') := by grind
          rw [h3'] at h2'
          exact fpCong_trans h2' (fpCong_sub (fpCong_mul hlB hlB) (fpCong_refl _))
        have hsub : FpCong (denA * (denB * denB * denB) * ((yA : Int) - (yB : Int))) 0 := by
          have hya : FpCong (yA : Int) (lA * (x12' - xB) - y12') :=
            fpCong_trans hsA.hy3 (fpCong_sub (fpCong_mul (fpCong_refl lA)
              (fpCong_sub cx12 hxAB)) cy12)
          have hyb : FpCong (yB : Int) (lB * (x1 - xB) - y1') :=
            fpCong_trans hsB.hy3 (fpCong_sub (fpCong_mul (fpCong_refl lB)
              (fpCong_sub (fpCong_refl (x1 : Int)) (fpCong_refl (xB : Int)))) cy1)
          have h1' := fpCong_mul (fpCong_refl (denA * (denB * denB * denB))) (fpCong_sub hya hyb)
          have h2' : denA * (denB * denB * denB) *
              ((lA * (x12' - xB) - y12') - (lB * (x1 - xB) - y1')) =
              ((denA * lA) * denB - (denB * lB) * denA) * (-(denB * denB * xB)) +
              denB * denB * ((denA * lA) * denB * x12' - (denB * lB) * denA * x1 +
                (y1' - y12') * denA * denB) := by grind
          rw [h2'] at h1'
          have h3' := fpCong_add
            (fpCong_mul (fpCong_sub (fpCong_mul hlA (fpCong_refl denB))
              (fpCong_mul hlB (fpCong_refl denA))) (fpCong_neg hxB'))
            (fpCong_mul (fpCong_refl (denB * denB))
              (fpCong_add (fpCong_sub (fpCong_mul (fpCong_mul hlA (fpCong_refl denB))
                (fpCong_refl x12'))
                (fpCong_mul (fpCong_mul hlB (fpCong_refl denA)) (fpCong_refl (x1 : Int))))
                (fpCong_refl ((y1' - y12') * denA * denB))))
          exact fpCong_trans h1' (fpCong_trans h3' hRy0)
        have hden_nz : ¬ FpCong (denA * (denB * denB * denB)) 0 := fun h0 => by
          rcases fpCong_mul_zero_iff h0 with hA0 | hB3
          · exact hdenA_nz hA0
          · rcases fpCong_mul_zero_iff hB3 with hB2 | hB0
            · exact (fpCong_mul_zero_iff hB2).elim hdenB_nz hdenB_nz
            · exact hdenB_nz hB0
        exact fpCong_zero_iff.mp ((fpCong_mul_zero_iff hsub).resolve_left hden_nz)
      rw [fpCong_nat_eq hxA hxB hxAB, fpCong_nat_eq hyA hyB hyAB]

/-- Case 4a (`y2 = 0`): `2 * (P + Q) = 2 * P` when `Q = (x2, 0)` has order 2. -/
private theorem affAdd_assoc_eq_R_y2zero {x1 y1 x2 x12 y12 : Nat}
    (hP : (AffPt.pt x1 y1).onCurve) (hQ : (AffPt.pt x2 0).onCurve)
    (h12 : affAdd (.pt x1 y1) (.pt x2 0) = .pt x12 y12) :
    affAdd (.pt x12 y12) (.pt x12 y12) = affAdd (.pt x1 y1) (.pt x1 y1) := by
  have hP12 : (AffPt.pt x12 y12).onCurve := h12 ▸ affAdd_onCurve hP hQ
  obtain ⟨hx12, hy12, l12, hs12⟩ := (affAdd_pt_eq_pt_iff hP hQ).2 x12 y12 h12
  have hnegQ : affNeg (.pt x2 0) = .pt x2 0 := by simp [affNeg, Nat.mod_eq_of_lt hQ.1, fpOpp]
  have h23P : affAdd (.pt x2 0) (.pt x12 y12) = .pt x1 y1 := by
    rw [← hnegQ, ← h12, affAdd_comm hP hQ]
    exact affAdd_neg_cancel_left hQ hP
  by_cases hy1z : y1 = 0
  · have hdx12 : x1 ≠ x2 := fun heq => by
      have h := (affAdd_pt_eq_pt_iff hP hQ).1.mpr ⟨heq, Or.inr hy1z⟩
      rw [h12] at h; cases h
    have hl0 : FpCong l12 0 := by
      have h := hs12.hline; rw [hy1z] at h
      have hne : ¬ FpCong ((x2 : Int) - x1) 0 := fun h0 =>
        hdx12 (fpCong_nat_eq hQ.1 hP.1 (fpCong_zero_iff.mp h0)).symm
      exact (fpCong_mul_zero_iff h).resolve_left hne
    have hy12z : y12 = 0 := fpCong_nat_eq hy12 p256_pos (fpCong_trans hs12.hy3 (by
      rw [hy1z]; simpa using fpCong_mul hl0 (fpCong_refl _)))
    simp [affAdd, hy1z, hy12z]
  · have hy12_ne : y12 ≠ 0 := by
      intro hy12z
      have hdx_ne : x12 ≠ x2 := fun heq => by
        have h := (affAdd_pt_eq_pt_iff hQ hP12).1.mpr ⟨heq.symm, Or.inr rfl⟩
        rw [h23P] at h; cases h
      obtain ⟨_, _, l23, hs23⟩ := (affAdd_pt_eq_pt_iff hQ hP12).2 x1 y1 h23P
      have hl23z : FpCong l23 0 := by
        have hl := hs23.hline; rw [hy12z] at hl
        have hne : ¬ FpCong ((x12 : Int) - x2) 0 := fun h0 =>
          hdx_ne (fpCong_nat_eq hx12 hQ.1 (fpCong_zero_iff.mp h0))
        exact (fpCong_mul_zero_iff hl).resolve_left hne
      have hy10 : y1 = 0 := fpCong_nat_eq hP.2.1 p256_pos (fpCong_trans hs23.hy3 (by
        simpa using fpCong_mul hl23z (fpCong_refl _)))
      exact hy1z hy10
    cases hA : affAdd (.pt x12 y12) (.pt x12 y12) with
    | inf => exact absurd ((affAdd_pt_eq_pt_iff hP12 hP12).1.mp hA).2 (by simp [hy12_ne])
    | pt xA yA =>
      cases hB : affAdd (.pt x1 y1) (.pt x1 y1) with
      | inf => exact absurd ((affAdd_pt_eq_pt_iff hP hP).1.mp hB).2 (by simp [hy1z])
      | pt xB yB =>
        obtain ⟨hxA, hyA, lA, hsA⟩ := (affAdd_pt_eq_pt_iff hP12 hP12).2 xA yA hA
        obtain ⟨hxB, hyB, lB, hsB⟩ := (affAdd_pt_eq_pt_iff hP hP).2 xB yB hB
        let y1' : Int := l12 * (x1 - x2)
        let x12' : Int := l12 * l12 - x1 - x2
        let y12' : Int := l12 * (x1 - x12') - y1'
        let three : Int := x2 * x2 + x1 * x2 + x1 * x1 - l12 * l12 * (x1 - x2)
        let numA : Int := 3 * x12' * x12' - three
        let denA : Int := 2 * y12'
        let numP : Int := 3 * (x1 : Int) * x1 - three
        let denP : Int := 2 * y1'
        have cy1 : FpCong (y1 : Int) y1' := by
          have h := fpCong_sub (fpCong_refl (0 : Int)) (fpCong_symm hs12.hline)
          simp only [Int.natCast_zero] at h
          have hL : (0 : Int) - ((0 : Int) - y1) = y1 := by omega
          have hR : (0 : Int) - ((x2 : Int) - x1) * l12 = y1' := by dsimp only [y1']; grind
          rw [hL, hR] at h
          exact h
        have cx12 : FpCong (x12 : Int) x12' := hs12.hx3
        have cy12 : FpCong (y12 : Int) y12' :=
          fpCong_trans hs12.hy3 (fpCong_sub (fpCong_mul (fpCong_refl l12)
            (fpCong_sub (fpCong_refl (x1 : Int)) cx12)) cy1)
        have cthree : FpCong three 3 := by
          have hE1 := fpCong_trans (fpCong_mul (fpCong_add (fpCong_refl (0 : Int))
            (fpCong_symm cy1)) (fpCong_refl l12)) hs12.hslope
          have heq : three - 3 =
              (x2 * x2 + x1 * x2 + x1 * x1 - 3) - (0 + y1') * l12 := by
            dsimp only [three, y1']; grind
          exact fpCong_zero_iff.mp (by rw [heq]; exact fpCong_zero_iff.mpr (fpCong_symm hE1))
        have hdenA_nz : ¬ FpCong denA 0 := fun h0 => by
          have h := fpCong_trans (fpCong_mul (fpCong_refl 2) cy12) h0
          exact hy12_ne (fpCong_nat_eq hy12 p256_pos
            ((fpCong_mul_zero_iff h).resolve_left fpCong_two_ne_zero))
        have hdenP_nz : ¬ FpCong denP 0 := fun h0 => by
          have h := fpCong_trans (fpCong_mul (fpCong_refl 2) cy1) h0
          exact hy1z (fpCong_nat_eq hP.2.1 p256_pos
            ((fpCong_mul_zero_iff h).resolve_left fpCong_two_ne_zero))
        have hlA : FpCong (denA * lA) numA := by
          have h1 := fpCong_trans (fpCong_mul (fpCong_add (fpCong_symm cy12)
            (fpCong_symm cy12)) (fpCong_refl lA)) hsA.hslope
          have h2 : FpCong ((x12 : Int) * x12 + x12 * x12 + x12 * x12 - 3) numA := by
            have := fpCong_sub (fpCong_mul (fpCong_refl 3) (fpCong_mul cx12 cx12))
              (fpCong_symm cthree)
            simpa [numA, show (x12 : Int) * x12 + x12 * x12 + x12 * x12 - 3 =
              3 * ((x12 : Int) * x12) - 3 by grind,
              show 3 * (x12' * x12') = 3 * x12' * x12' by grind] using this
          simpa [denA, show y12' + y12' = 2 * y12' by omega] using fpCong_trans h1 h2
        have hlB : FpCong (denP * lB) numP := by
          have h1 := fpCong_trans (fpCong_mul (fpCong_add (fpCong_symm cy1)
            (fpCong_symm cy1)) (fpCong_refl lB)) hsB.hslope
          have h2 : FpCong ((x1 : Int) * x1 + x1 * x1 + x1 * x1 - 3) numP := by
            have := fpCong_sub (fpCong_refl (3 * (x1 : Int) * x1)) (fpCong_symm cthree)
            simpa [numP, show (x1 : Int) * x1 + x1 * x1 + x1 * x1 - 3 =
              3 * (x1 : Int) * x1 - 3 by grind] using this
          simpa [denP, show y1' + y1' = 2 * y1' by omega] using fpCong_trans h1 h2
        have cxA : FpCong (denA * denA * (xA : Int)) (numA * numA - denA * denA * (2 * x12')) := by
          have h1 := fpCong_mul (fpCong_refl (denA * denA))
            (fpCong_trans hsA.hx3 (fpCong_sub (fpCong_sub (fpCong_refl _) cx12) cx12))
          have h2 : denA * denA * (lA * lA - x12' - x12') =
              (denA * lA) * (denA * lA) - denA * denA * (2 * x12') := by grind
          rw [h2] at h1; exact fpCong_trans h1 (fpCong_sub (fpCong_mul hlA hlA) (fpCong_refl _))
        have cxB : FpCong (denP * denP * (xB : Int)) (numP * numP - denP * denP * (2 * x1)) := by
          have h1 := fpCong_mul (fpCong_refl (denP * denP)) hsB.hx3
          have h2 : denP * denP * (lB * lB - x1 - x1) =
              (denP * lB) * (denP * lB) - denP * denP * (2 * x1) := by grind
          rw [h2] at h1; exact fpCong_trans h1 (fpCong_sub (fpCong_mul hlB hlB) (fpCong_refl _))
        have hpy0 := poly_case4_y2zero x1 x2 l12; dsimp only at hpy0
        have hxEq : xA = xB := by
          refine fpCong_nat_eq hxA hxB ?_
          have h1 := fpCong_mul cxA (fpCong_refl (denP * denP))
          have h2 := fpCong_mul cxB (fpCong_refl (denA * denA))
          have h3 : FpCong ((denA * denA * (denP * denP)) * (xA : Int))
              ((denA * denA * (denP * denP)) * (xB : Int)) := by
            have hm := fpCong_trans h1 (fpCong_trans (by
              simpa [numA, denA, numP, denP, x12', y12', y1', three] using
                congrArg (fun v : Int => v % (p256 : Int)) hpy0.1) (fpCong_symm h2))
            simpa [show denA * denA * (xA : Int) * (denP * denP) =
                (denA * denA * (denP * denP)) * (xA : Int) by grind,
              show denP * denP * (xB : Int) * (denA * denA) =
                (denA * denA * (denP * denP)) * (xB : Int) by grind] using hm
          have hnz : ¬ FpCong (denA * denA * (denP * denP)) 0 := fun h0 => by
            rcases fpCong_mul_zero_iff h0 with hA2 | hP2
            · exact (fpCong_mul_zero_iff hA2).elim hdenA_nz hdenA_nz
            · exact (fpCong_mul_zero_iff hP2).elim hdenP_nz hdenP_nz
          exact fpCong_cancel_left hnz h3
        have cyA : FpCong (denA * denA * denA * (yA : Int))
            (numA * (denA * denA * x12' - (numA * numA - denA * denA * (2 * x12'))) -
              y12' * denA * denA * denA) := by
          have h1 := fpCong_mul (fpCong_refl (denA * denA * denA))
            (fpCong_trans hsA.hy3 (fpCong_sub (fpCong_mul (fpCong_refl lA)
              (fpCong_sub cx12 (fpCong_refl (xA : Int)))) cy12))
          have h2 : denA * denA * denA * (lA * (x12' - xA) - y12') =
              (denA * lA) * (denA * denA * x12' - denA * denA * xA) -
              y12' * denA * denA * denA := by grind
          rw [h2] at h1
          exact fpCong_trans h1 (fpCong_sub (fpCong_mul hlA
            (fpCong_sub (fpCong_refl _) cxA)) (fpCong_refl _))
        have cyB : FpCong (denP * denP * denP * (yB : Int))
            (numP * (denP * denP * x1 - (numP * numP - denP * denP * (2 * x1))) -
              y1' * denP * denP * denP) := by
          have h1 := fpCong_mul (fpCong_refl (denP * denP * denP))
            (fpCong_trans hsB.hy3 (fpCong_sub (fpCong_refl _) cy1))
          have h2 : denP * denP * denP * (lB * (x1 - xB) - y1') =
              (denP * lB) * (denP * denP * x1 - denP * denP * xB) -
              y1' * denP * denP * denP := by grind
          rw [h2] at h1
          exact fpCong_trans h1 (fpCong_sub (fpCong_mul hlB
            (fpCong_sub (fpCong_refl _) cxB)) (fpCong_refl _))
        have hyEq : yA = yB := by
          refine fpCong_nat_eq hyA hyB ?_
          have h1 := fpCong_mul cyA (fpCong_refl (denP * denP * denP))
          have h2 := fpCong_mul cyB (fpCong_refl (denA * denA * denA))
          have h3 : FpCong ((denA * denA * denA * (denP * denP * denP)) * (yA : Int))
              ((denA * denA * denA * (denP * denP * denP)) * (yB : Int)) := by
            have hm := fpCong_trans h1 (fpCong_trans (by
              simpa [numA, denA, numP, denP, x12', y12', y1', three] using
                congrArg (fun v : Int => v % (p256 : Int)) hpy0.2) (fpCong_symm h2))
            simpa [show denA * denA * denA * (yA : Int) * (denP * denP * denP) =
                (denA * denA * denA * (denP * denP * denP)) * (yA : Int) by grind,
              show denP * denP * denP * (yB : Int) * (denA * denA * denA) =
                (denA * denA * denA * (denP * denP * denP)) * (yB : Int) by grind] using hm
          have hnz : ¬ FpCong (denA * denA * denA * (denP * denP * denP)) 0 := fun h0 => by
            rcases fpCong_mul_zero_iff h0 with hA3 | hP3
            · rcases fpCong_mul_zero_iff hA3 with hA2 | hA0
              · exact (fpCong_mul_zero_iff hA2).elim hdenA_nz hdenA_nz
              · exact hdenA_nz hA0
            · rcases fpCong_mul_zero_iff hP3 with hP2 | hP0
              · exact (fpCong_mul_zero_iff hP2).elim hdenP_nz hdenP_nz
              · exact hdenP_nz hP0
          exact fpCong_cancel_left hnz h3
        rw [hxEq, hyEq]

/-- Case 4 (`P + Q = R`): `2 * (P + Q) = P + (Q + (P + Q))`. -/
private theorem affAdd_assoc_eq_R {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve)
    (hPQ_ne : affAdd P Q ≠ .inf) :
    affAdd (affAdd P Q) (affAdd P Q) = affAdd P (affAdd Q (affAdd P Q)) := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf => simp [affAdd_inf_right, affAdd_inf_left]
    | pt x2 y2 =>
      cases h12 : affAdd (.pt x1 y1) (.pt x2 y2) with
      | inf => exact absurd h12 hPQ_ne
      | pt x12 y12 =>
        have hP12 : (AffPt.pt x12 y12).onCurve := h12 ▸ affAdd_onCurve hP hQ
        obtain ⟨hx12, hy12, l12, hs12⟩ := (affAdd_pt_eq_pt_iff hP hQ).2 x12 y12 h12
        by_cases h23_inf : affAdd (.pt x2 y2) (.pt x12 y12) = .inf
        · rw [h23_inf, affAdd_inf_right]
          have hneg := affAdd_eq_inf_imp_neg hQ hP12 h23_inf
          have hP_eq : .pt x1 y1 = affAdd (affNeg (.pt x2 y2)) (.pt x12 y12) := by
            have hc := affAdd_neg_cancel_left hQ hP
            rw [affAdd_comm hQ hP, h12] at hc; exact hc.symm
          rw [← hneg] at hP_eq; exact hP_eq.symm
        · cases h23 : affAdd (.pt x2 y2) (.pt x12 y12) with
          | inf => exact absurd h23 h23_inf
          | pt x23 y23 =>
            by_cases hy2z : y2 = 0
            · subst hy2z
              have hnegQ : affNeg (.pt x2 0) = .pt x2 0 := by
                simp [affNeg, Nat.mod_eq_of_lt hQ.1, fpOpp]
              have h23P : affAdd (.pt x2 0) (.pt x12 y12) = .pt x1 y1 := by
                rw [← hnegQ, ← h12, affAdd_comm hP hQ]; exact affAdd_neg_cancel_left hQ hP
              rw [h23] at h23P; rw [h23P]
              exact affAdd_assoc_eq_R_y2zero hP hQ h12
            · have hP23 : (AffPt.pt x23 y23).onCurve := h23 ▸ affAdd_onCurve hQ hP12
              obtain ⟨hx23, _, l23, hs23⟩ := (affAdd_pt_eq_pt_iff hQ hP12).2 x23 y23 h23
              have hdx_ne : x12 ≠ x2 := fun heq => by
                have hy : y2 = y12 ∧ y2 ≠ 0 := by
                  have hne : ¬ (x2 = x12 ∧ (y2 ≠ y12 ∨ y2 = 0)) := fun hc => by
                    have h := (affAdd_pt_eq_pt_iff hQ hP12).1.mpr hc
                    rw [h23] at h; cases h
                  grind
                have hP0 := affAdd_neg_cancel_left hQ hP
                rw [affAdd_comm hQ hP, h12, heq, ← hy.1, affAdd_comm (affNeg_onCurve hQ) hQ,
                  affAdd_neg_self hQ] at hP0
                cases hP0
              let y1' : Int := y2 - l12 * (x2 - x1)
              let x12' : Int := l12 * l12 - x1 - x2
              let y12' : Int := l12 * (x1 - x12') - y1'
              let dx : Int := x12' - x2
              let num23 : Int := y12' - y2
              let x23d : Int := num23 * num23 - dx * dx * (x2 + x12')
              let y23d : Int := num23 * (dx * dx * x2 - x23d) - y2 * dx * dx * dx
              let denBd : Int := x23d - x1 * dx * dx
              let numBd : Int := y23d - y1' * dx * dx * dx
              let three : Int := x2 * x2 + x1 * x2 + x1 * x1 + l12 * l12 * (x2 - x1) - 2 * y2 * l12
              have cy1 : FpCong (y1 : Int) y1' := by
                have h := fpCong_sub (fpCong_refl (y2 : Int)) (fpCong_symm hs12.hline)
                have hL : (y2 : Int) - ((y2 : Int) - y1) = y1 := by omega
                have hR : (y2 : Int) - ((x2 : Int) - x1) * l12 = y1' := by dsimp only [y1']; grind
                rw [hL, hR] at h; exact h
              have cx12 : FpCong (x12 : Int) x12' := hs12.hx3
              have cy12 : FpCong (y12 : Int) y12' :=
                fpCong_trans hs12.hy3 (fpCong_sub (fpCong_mul (fpCong_refl l12)
                  (fpCong_sub (fpCong_refl (x1 : Int)) cx12)) cy1)
              have cthree : FpCong three 3 := by
                have hE1 := fpCong_trans (fpCong_mul (fpCong_add (fpCong_refl (y2 : Int))
                  (fpCong_symm cy1)) (fpCong_refl l12)) hs12.hslope
                have heq : three - 3 =
                    (x2 * x2 + x1 * x2 + x1 * x1 - 3) - (y2 + y1') * l12 := by
                  dsimp only [three, y1']; grind
                exact fpCong_zero_iff.mp (by rw [heq]; exact fpCong_zero_iff.mpr (fpCong_symm hE1))
              have hdx_nz : ¬ FpCong dx 0 := fun h0 =>
                hdx_ne (fpCong_nat_eq hx12 hQ.1 (fpCong_zero_iff.mp
                  (fpCong_trans (fpCong_sub cx12 (fpCong_refl (x2 : Int))) h0)))
              have cl23 : FpCong (dx * l23) num23 :=
                fpCong_trans (fpCong_mul (fpCong_sub (fpCong_symm cx12) (fpCong_refl (x2 : Int)))
                  (fpCong_refl l23)) (fpCong_trans hs23.hline (fpCong_sub cy12 (fpCong_refl _)))
              have cx23 : FpCong (dx * dx * (x23 : Int)) x23d := by
                have h1 := fpCong_mul (fpCong_refl (dx * dx))
                  (fpCong_trans hs23.hx3 (fpCong_sub (fpCong_sub (fpCong_refl (l23 * l23))
                    (fpCong_refl (x2 : Int))) cx12))
                have h2 : dx * dx * (l23 * l23 - x2 - x12') =
                    (dx * l23) * (dx * l23) - dx * dx * (x2 + x12') := by grind
                rw [h2] at h1
                exact fpCong_trans h1 (fpCong_sub (fpCong_mul cl23 cl23) (fpCong_refl _))
              have cy23 : FpCong (dx * dx * dx * (y23 : Int)) y23d := by
                have h1 := fpCong_mul (fpCong_refl (dx * dx * dx)) hs23.hy3
                have h2 : dx * dx * dx * (l23 * (x2 - x23) - y2) =
                    (dx * l23) * (dx * dx * x2 - dx * dx * x23) - y2 * dx * dx * dx := by grind
                rw [h2] at h1
                exact fpCong_trans h1 (fpCong_sub (fpCong_mul cl23
                  (fpCong_sub (fpCong_refl _) cx23)) (fpCong_refl _))
              have cdenBd : FpCong (dx * dx * ((x23 : Int) - x1)) denBd := by
                have h : dx * dx * ((x23 : Int) - x1) = dx * dx * x23 - x1 * dx * dx := by grind
                rw [h]; exact fpCong_sub cx23 (fpCong_refl _)
              have cnumBd : FpCong (dx * dx * dx * ((y23 : Int) - y1)) numBd := by
                have h : dx * dx * dx * ((y23 : Int) - y1) =
                    dx * dx * dx * y23 - y1 * dx * dx * dx := by grind
                rw [h]
                exact fpCong_sub cy23 (fpCong_mul (fpCong_mul (fpCong_mul cy1 (fpCong_refl dx))
                  (fpCong_refl dx)) (fpCong_refl dx))
              have hfac : denBd = -4 * (y2 : Int) * y12' := (poly_case4_x x1 x2 y2 l12).1
              by_cases hy12z : y12 = 0
              · have hLHS : affAdd (.pt x12 y12) (.pt x12 y12) = .inf := by simp [affAdd, hy12z]
                rw [hLHS]
                have hy12c : FpCong y12' 0 :=
                  fpCong_trans (fpCong_symm cy12) (by rw [hy12z]; rfl)
                have hden0 : FpCong denBd 0 := by
                  rw [hfac]; simpa using fpCong_mul (fpCong_refl (-4 * (y2 : Int))) hy12c
                have hx23_1 : x23 = x1 := by
                  have h := fpCong_trans cdenBd hden0
                  have hdx2 : ¬ FpCong (dx * dx) 0 := fun h0 =>
                    (fpCong_mul_zero_iff h0).elim hdx_nz hdx_nz
                  exact fpCong_nat_eq hx23 hP.1 (fpCong_zero_iff.mp
                    ((fpCong_mul_zero_iff h).resolve_left hdx2))
                have hne : y1 ≠ y23 ∨ y1 = 0 := by
                  by_cases hy10 : y1 = 0
                  · exact Or.inr hy10
                  · left; intro hyEq
                    have h1 : affAdd (.pt x1 y1) (.pt x2 y2) =
                        affAdd (affNeg (.pt x2 y2)) (.pt x1 y1) := by
                      have h := affAdd_neg_cancel_left hQ hP12
                      rw [h23, hx23_1, ← hyEq] at h; rw [h12, h]
                    have h2 := congrArg (affAdd (affNeg (.pt x1 y1))) h1
                    rw [affAdd_neg_cancel_left hP hQ,
                      affAdd_comm (affNeg_onCurve hQ) hP,
                      affAdd_neg_cancel_left hP (affNeg_onCurve hQ)] at h2
                    have hy2e : y2 = fpOpp y2 := by
                      have := congrArg (fun p => match p with | .pt _ y => y | .inf => 0) h2
                      simpa [affNeg] using this
                    exact hy2z ((fpOpp_eq_self_iff hQ.2.1).mp hy2e.symm)
                exact ((affAdd_pt_eq_pt_iff hP hP23).1.mpr ⟨hx23_1.symm, hne⟩).symm
              · have h4nz : ¬ FpCong (-4 : Int) 0 := by decide
                have hy2nz : ¬ FpCong (y2 : Int) 0 := fun h0 =>
                  hy2z (fpCong_nat_eq hQ.2.1 p256_pos h0)
                have hy12nz : ¬ FpCong y12' 0 := fun h0 =>
                  hy12z (fpCong_nat_eq hy12 p256_pos (fpCong_trans cy12 h0))
                have hdenBd_nz : ¬ FpCong denBd 0 := by
                  rw [hfac]; intro h0
                  rcases fpCong_mul_zero_iff h0 with h1 | h2
                  · exact (fpCong_mul_zero_iff h1).elim h4nz hy2nz
                  · exact hy12nz h2
                have hx23_ne : x23 ≠ x1 := fun heq => hdenBd_nz (by
                  have h := cdenBd; rw [heq, Int.sub_self, Int.mul_zero] at h
                  exact fpCong_symm h)
                cases hA : affAdd (.pt x12 y12) (.pt x12 y12) with
                | inf =>
                  exact absurd ((affAdd_pt_eq_pt_iff hP12 hP12).1.mp hA).2 (by simp [hy12z])
                | pt xA yA =>
                  cases hB : affAdd (.pt x1 y1) (.pt x23 y23) with
                  | inf =>
                    exact absurd ((affAdd_pt_eq_pt_iff hP hP23).1.mp hB).1 (Ne.symm hx23_ne)
                  | pt xB yB =>
                    obtain ⟨hxA, hyA, lA, hsA⟩ := (affAdd_pt_eq_pt_iff hP12 hP12).2 xA yA hA
                    obtain ⟨hxB, hyB, lB, hsB⟩ := (affAdd_pt_eq_pt_iff hP hP23).2 xB yB hB
                    let numA := 3 * x12' * x12' - three
                    let denA := 2 * y12'
                    have hdenA_nz : ¬ FpCong denA 0 := fun h0 =>
                      (fpCong_mul_zero_iff h0).elim fpCong_two_ne_zero hy12nz
                    have hlA : FpCong (denA * lA) numA := by
                      have h1 := fpCong_trans (fpCong_mul (fpCong_add (fpCong_symm cy12)
                        (fpCong_symm cy12)) (fpCong_refl lA)) hsA.hslope
                      have h2 : FpCong ((x12 : Int) * x12 + x12 * x12 + x12 * x12 - 3) numA := by
                        have := fpCong_sub (fpCong_mul (fpCong_refl 3) (fpCong_mul cx12 cx12))
                          (fpCong_symm cthree)
                        simpa [numA, show (x12 : Int) * x12 + x12 * x12 + x12 * x12 - 3 =
                          3 * ((x12 : Int) * x12) - 3 by grind,
                          show 3 * (x12' * x12') = 3 * x12' * x12' by grind] using this
                      simpa [denA, show y12' + y12' = 2 * y12' by omega] using fpCong_trans h1 h2
                    have hlB : FpCong (denBd * dx * lB) numBd := by
                      have h1 := fpCong_mul (fpCong_refl (dx * dx * dx)) hsB.hline
                      have h2 : dx * dx * dx * (((x23 : Int) - x1) * lB) =
                          (dx * dx * ((x23 : Int) - x1)) * dx * lB := by grind
                      rw [h2] at h1
                      exact fpCong_trans (fpCong_mul (fpCong_mul (fpCong_symm cdenBd)
                        (fpCong_refl dx)) (fpCong_refl lB)) (fpCong_trans h1 cnumBd)
                    have cxA : FpCong (denA * denA * (xA : Int))
                        (numA * numA - denA * denA * (2 * x12')) := by
                      have h1 := fpCong_mul (fpCong_refl (denA * denA))
                        (fpCong_trans hsA.hx3 (fpCong_sub (fpCong_sub (fpCong_refl _) cx12) cx12))
                      have h2 : denA * denA * (lA * lA - x12' - x12') =
                          (denA * lA) * (denA * lA) - denA * denA * (2 * x12') := by grind
                      rw [h2] at h1
                      exact fpCong_trans h1 (fpCong_sub (fpCong_mul hlA hlA) (fpCong_refl _))
                    have cxB : FpCong (denBd * denBd * dx * dx * (xB : Int))
                        (numBd * numBd - denBd * denBd * (x1 * dx * dx + x23d)) := by
                      have h1 := fpCong_mul (fpCong_refl (denBd * denBd * dx * dx)) hsB.hx3
                      have h2 : denBd * denBd * dx * dx * (lB * lB - x1 - x23) =
                          (denBd * dx * lB) * (denBd * dx * lB) -
                          denBd * denBd * (x1 * dx * dx + dx * dx * x23) := by grind
                      rw [h2] at h1
                      exact fpCong_trans h1 (fpCong_sub (fpCong_mul hlB hlB)
                        (fpCong_mul (fpCong_refl (denBd *
                          denBd)) (fpCong_add (fpCong_refl _) cx23)))
                    have hpx := (poly_case4_x x1 x2 y2 l12).2
                    have hxEq : xA = xB := by
                      refine fpCong_nat_eq hxA hxB ?_
                      have h1 := fpCong_mul cxA (fpCong_refl (denBd * denBd * dx * dx))
                      have h2 := fpCong_mul cxB (fpCong_refl (denA * denA))
                      have h3 : FpCong ((denA * denA * (denBd * denBd * dx * dx)) * (xA : Int))
                          ((denA * denA * (denBd * denBd * dx * dx)) * (xB : Int)) := by
                        have hm := fpCong_trans h1 (fpCong_trans (by
                          simpa [numA, denA, denBd, numBd, x23d, y23d, dx, num23, x12', y12',
                            y1', three] using congrArg (fun v : Int => v % (p256 : Int)) hpx)
                          (fpCong_symm h2))
                        simpa [show denA * denA * (xA : Int) * (denBd * denBd * dx * dx) =
                            (denA * denA * (denBd * denBd * dx * dx)) * (xA : Int) by grind,
                          show denBd * denBd * dx * dx * (xB : Int) * (denA * denA) =
                            (denA * denA * (denBd * denBd * dx * dx)) * (xB : Int) by grind]
                          using hm
                      have hnz : ¬ FpCong (denA * denA * (denBd * denBd * dx * dx)) 0 :=
                        fun h0 => by
                        rcases fpCong_mul_zero_iff h0 with hA2 | hB2
                        · exact (fpCong_mul_zero_iff hA2).elim hdenA_nz hdenA_nz
                        · rcases fpCong_mul_zero_iff hB2 with hB1 | hD1
                          · rcases fpCong_mul_zero_iff hB1 with hB0 | hD0
                            · exact (fpCong_mul_zero_iff hB0).elim hdenBd_nz hdenBd_nz
                            · exact hdx_nz hD0
                          · exact hdx_nz hD1
                      exact fpCong_cancel_left hnz h3
                    have hpy := poly_case4_y x1 x2 y2 l12; dsimp only at hpy
                    have cyA : FpCong (denA * denA * denA * (yA : Int))
                        (numA * (denA * denA * x12' - (numA * numA - denA * denA * (2 * x12'))) -
                          y12' * denA * denA * denA) := by
                      have h1 := fpCong_mul (fpCong_refl (denA * denA * denA))
                        (fpCong_trans hsA.hy3 (fpCong_sub (fpCong_mul (fpCong_refl lA)
                          (fpCong_sub cx12 (fpCong_refl (xA : Int)))) cy12))
                      have h2 : denA * denA * denA * (lA * (x12' - xA) - y12') =
                          (denA * lA) * (denA * denA * x12' - denA * denA * xA) -
                          y12' * denA * denA * denA := by grind
                      rw [h2] at h1
                      exact fpCong_trans h1 (fpCong_sub (fpCong_mul hlA
                        (fpCong_sub (fpCong_refl _) cxA)) (fpCong_refl _))
                    have cyB : FpCong (denA * denA * denA * (denBd * dx) * (yB : Int))
                        (numBd * (denA * denA * x1 - (numA * numA -
                          denA * denA * (2 * x12'))) * denA -
                          y1' * denA * denA * denA * (denBd * dx)) := by
                      have h1 := fpCong_mul (fpCong_refl (denA * denA * denA * (denBd * dx)))
                        (fpCong_trans hsB.hy3 (fpCong_sub (fpCong_mul (fpCong_refl lB)
                          (fpCong_sub (fpCong_refl (x1 : Int))
                            (show FpCong (xB : Int) (xA : Int) by rw [hxEq])))
                          cy1))
                      have h2 : denA * denA * denA * (denBd * dx) * (lB * (x1 - xA) - y1') =
                          (denBd * dx * lB) * (denA * denA * x1 - denA * denA * xA) * denA -
                          y1' * denA * denA * denA * (denBd * dx) := by grind
                      rw [h2] at h1
                      exact fpCong_trans h1 (fpCong_sub (fpCong_mul (fpCong_mul hlB
                        (fpCong_sub (fpCong_refl _) cxA)) (fpCong_refl denA)) (fpCong_refl _))
                    have hyEq : yA = yB := by
                      refine fpCong_nat_eq hyA hyB ?_
                      have h1 := fpCong_mul cyA (fpCong_refl (denBd * dx))
                      have h3 : FpCong ((denA * denA * denA * (denBd * dx)) * (yA : Int))
                          ((denA * denA * denA * (denBd * dx)) * (yB : Int)) := by
                        have hm := fpCong_trans h1 (fpCong_trans (by
                          simpa [numA, denA, denBd, numBd, x23d, y23d, dx, num23, x12', y12',
                            y1', three] using congrArg (fun v : Int => v % (p256 : Int)) hpy)
                          (fpCong_symm cyB))
                        simpa [show denA * denA * denA * (yA : Int) * (denBd * dx) =
                            (denA * denA * denA * (denBd * dx)) * (yA : Int) by grind] using hm
                      have hnz : ¬ FpCong (denA * denA * denA * (denBd * dx)) 0 := fun h0 => by
                        rcases fpCong_mul_zero_iff h0 with hA3 | hBD
                        · rcases fpCong_mul_zero_iff hA3 with hA2 | hA0
                          · exact (fpCong_mul_zero_iff hA2).elim hdenA_nz hdenA_nz
                          · exact hdenA_nz hA0
                        · exact (fpCong_mul_zero_iff hBD).elim hdenBd_nz hdx_nz
                      exact fpCong_cancel_left hnz h3
                    rw [hxEq, hyEq]

@[expose] public section

/-- **Full Unconditional Elliptic Curve Associativity on NIST P-256 (`affAdd_assoc`):**
`(P + Q) + R = P + (Q + R)` for ALL on-curve points `P, Q, R ∈ E(F_{p256})`. -/
theorem affAdd_assoc {P Q R : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve) :
    affAdd (affAdd P Q) R = affAdd P (affAdd Q R) := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf => simp [affAdd_inf_left, affAdd_inf_right]
    | pt x2 y2 =>
      cases R with
      | inf => simp [affAdd_inf_right]
      | pt x3 y3 =>
        cases h12 : affAdd (.pt x1 y1) (.pt x2 y2) with
        | inf =>
          have hQneg := affAdd_eq_inf_imp_neg hP hQ h12
          rw [affAdd_inf_left, hQneg]
          have hc := affAdd_neg_cancel_left (affNeg_onCurve hP) hR
          rw [affNeg_affNeg hP] at hc; exact hc.symm
        | pt x12 y12 =>
          cases h23 : affAdd (.pt x2 y2) (.pt x3 y3) with
          | inf =>
            have hRneg := affAdd_eq_inf_imp_neg hQ hR h23
            rw [affAdd_inf_right, hRneg,
              affAdd_comm (h12 ▸ affAdd_onCurve hP hQ) (affNeg_onCurve hQ),
              ← h12, affAdd_comm hP hQ]
            exact affAdd_neg_cancel_left hQ hP
          | pt x23 y23 =>
            have hP12 : (AffPt.pt x12 y12).onCurve := h12 ▸ affAdd_onCurve hP hQ
            have hP23 : (AffPt.pt x23 y23).onCurve := h23 ▸ affAdd_onCurve hQ hR
            by_cases hA : x12 = x3
            · by_cases hAinf : affAdd (.pt x12 y12) (.pt x3 y3) = .inf
              · have hRneg := affAdd_eq_inf_imp_neg hP12 hR hAinf
                rw [hAinf]
                have h23Eq : .pt x23 y23 = affNeg (.pt x1 y1) := by
                  rw [← h23, hRneg, ← h12, affNeg_affAdd hP hQ,
                    affAdd_comm (affNeg_onCurve hP) (affNeg_onCurve hQ)]
                  have hc := affAdd_neg_cancel_left (affNeg_onCurve hQ) (affNeg_onCurve hP)
                  rw [affNeg_affNeg hQ] at hc; exact hc
                rw [h23Eq, affAdd_neg_self hP]
              · have hy123 : y12 = y3 := by
                  have hne : ¬ (x12 = x3 ∧ (y12 ≠ y3 ∨ y12 = 0)) := fun hc =>
                    hAinf ((affAdd_pt_eq_pt_iff hP12 hR).1.mpr hc)
                  grind
                have hReq : .pt x3 y3 = affAdd (.pt x1 y1) (.pt x2 y2) := by rw [h12, hA, hy123]
                rw [← h23, ← h12, hReq]
                exact affAdd_assoc_eq_R hP hQ (by rw [h12]; exact fun h => by cases h)
            · by_cases hB : x23 = x1
              · by_cases hBinf : affAdd (.pt x1 y1) (.pt x23 y23) = .inf
                · have hPneg : .pt x1 y1 = affNeg (.pt x23 y23) := by
                    have h := affAdd_eq_inf_imp_neg hP hP23 hBinf
                    have h2 := congrArg affNeg h
                    rw [affNeg_affNeg hP] at h2; exact h2.symm
                  exfalso
                  have hP12_eq : affAdd (.pt x1 y1) (.pt x2 y2) = affNeg (.pt x3 y3) := by
                    rw [hPneg, ← h23, affNeg_affAdd hQ hR,
                      affAdd_comm (affAdd_onCurve (affNeg_onCurve hQ) (affNeg_onCurve hR)) hQ]
                    have hc := affAdd_neg_cancel_left (affNeg_onCurve hQ) (affNeg_onCurve hR)
                    rw [affNeg_affNeg hQ] at hc; exact hc
                  rw [h12] at hP12_eq
                  have := congrArg (fun p => match p with | .pt x _ => x | .inf => 0) hP12_eq
                  simp only [affNeg, Nat.mod_eq_of_lt hR.1] at this
                  exact hA this
                · have hy231 : y23 = y1 := by
                    have hne : ¬ (x1 = x23 ∧ (y1 ≠ y23 ∨ y1 = 0)) := fun hc =>
                      hBinf ((affAdd_pt_eq_pt_iff hP hP23).1.mpr hc)
                    grind
                  have hPeq : .pt x1 y1 = affAdd (.pt x3 y3) (.pt x2 y2) := by
                    rw [affAdd_comm hR hQ, h23, hB, hy231]
                  rw [← h12, ← h23, affAdd_comm hP hQ, affAdd_comm (affAdd_onCurve hQ hP) hR,
                    affAdd_comm hP (affAdd_onCurve hQ hR), affAdd_comm hQ hR, hPeq]
                  exact (affAdd_assoc_eq_R hR hQ (by
                    rw [affAdd_comm hR hQ, h23]; exact fun h => by cases h)).symm
              · exact affAdd_assoc_general hP hQ hR h12 h23 hA hB

/-! ## Scalar Multiplication Homomorphisms & Prime-Order Subgroup Lemma -/

theorem affScalarMul_zero (P : AffPt) : affScalarMul 0 P = .inf := by
  unfold affScalarMul; simp

theorem affScalarMul_onCurve (k : Nat) {P : AffPt} (hP : P.onCurve) :
    (affScalarMul k P).onCurve := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold affScalarMul
    split
    · trivial
    · rename_i hk0
      have hhalf := ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide))
      have hdbl := affAdd_onCurve hhalf hhalf
      split
      · exact affAdd_onCurve hdbl hP
      · exact hdbl

theorem affScalarMul_one {P : AffPt} : affScalarMul 1 P = P := by
  unfold affScalarMul
  simp [affScalarMul_zero, affAdd_inf_left]

theorem affScalarMul_inf (k : Nat) : affScalarMul k .inf = .inf := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold affScalarMul
    split
    · rfl
    · rename_i hk0
      rw [ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide))]
      split <;> rfl

theorem affScalarMul_two_mul (k : Nat) (P : AffPt) :
    affScalarMul (2 * k) P = affAdd (affScalarMul k P) (affScalarMul k P) := by
  by_cases hk : k = 0
  · subst hk
    simp [affScalarMul_zero, affAdd_inf_left]
  · rw [affScalarMul]
    have h2k : 2 * k ≠ 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    have hmod : (2 * k) % 2 = 0 := by omega
    simp [h2k, hdiv, hmod]

theorem affScalarMul_two_mul_add_one (k : Nat) (P : AffPt) :
    affScalarMul (2 * k + 1) P = affAdd (affAdd (affScalarMul k P) (affScalarMul k P)) P := by
  rw [affScalarMul]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]

theorem affScalarMul_add (a b : Nat) {P : AffPt} (hP : P.onCurve) :
    affScalarMul (a + b) P = affAdd (affScalarMul a P) (affScalarMul b P) := by
  suffices h : ∀ s a b, a + b = s →
      affScalarMul (a + b) P = affAdd (affScalarMul a P) (affScalarMul b P) from
    h (a + b) a b rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hsum
    by_cases ha : a = 0
    · subst ha
      simp [affScalarMul_zero, affAdd_inf_left]
    · by_cases hb : b = 0
      · subst hb
        simp [affScalarMul_zero, affAdd_inf_right]
      · have hlt : a / 2 + b / 2 < s := by omega
        have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        have haC := affScalarMul_onCurve (a / 2) hP
        have hbC := affScalarMul_onCurve (b / 2) hP
        have h2ab : affAdd (affAdd (affScalarMul (a / 2) P) (affScalarMul (b / 2) P))
            (affAdd (affScalarMul (a / 2) P) (affScalarMul (b / 2) P)) =
            affAdd (affAdd (affScalarMul (a / 2) P) (affScalarMul (a / 2) P))
              (affAdd (affScalarMul (b / 2) P) (affScalarMul (b / 2) P)) := by
          rw [← affAdd_assoc (affAdd_onCurve haC hbC) haC hbC,
            affAdd_assoc haC hbC haC, affAdd_comm hbC haC,
            ← affAdd_assoc haC haC hbC, affAdd_assoc (affAdd_onCurve haC haC) hbC hbC]
        have hma : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hmb : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases hma with ha0 | ha1 <;> rcases hmb with hb0 | hb1
        · have heq : a + b = 2 * (a / 2 + b / 2) := by omega
          have hae : affScalarMul a P = affAdd (affScalarMul (a / 2) P) (affScalarMul (a / 2) P) :=
            by
            rw [← affScalarMul_two_mul]; congr 1; omega
          have hbe : affScalarMul b P = affAdd (affScalarMul (b / 2) P) (affScalarMul (b / 2) P) :=
            by
            rw [← affScalarMul_two_mul]; congr 1; omega
          rw [heq, affScalarMul_two_mul, hrec, h2ab, ← hae, ← hbe]
        · have heq : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
          have hae : affScalarMul a P = affAdd (affScalarMul (a / 2) P) (affScalarMul (a / 2) P) :=
            by
            rw [← affScalarMul_two_mul]; congr 1; omega
          have hbe : affScalarMul b P =
              affAdd (affAdd (affScalarMul (b / 2) P) (affScalarMul (b / 2) P)) P := by
            rw [← affScalarMul_two_mul_add_one]; congr 1; omega
          rw [heq, affScalarMul_two_mul_add_one, hrec, h2ab,
            affAdd_assoc (affAdd_onCurve haC haC) (affAdd_onCurve hbC hbC) hP, ← hae, ← hbe]
        · have heq : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
          have hae : affScalarMul a P =
              affAdd (affAdd (affScalarMul (a / 2) P) (affScalarMul (a / 2) P)) P := by
            rw [← affScalarMul_two_mul_add_one]; congr 1; omega
          have hbe : affScalarMul b P = affAdd (affScalarMul (b / 2) P) (affScalarMul (b / 2) P) :=
            by
            rw [← affScalarMul_two_mul]; congr 1; omega
          rw [heq, affScalarMul_two_mul_add_one, hrec, h2ab,
            affAdd_assoc (affAdd_onCurve haC haC) (affAdd_onCurve hbC hbC) hP,
            affAdd_comm (affAdd_onCurve hbC hbC) hP,
            ← affAdd_assoc (affAdd_onCurve haC haC) hP (affAdd_onCurve hbC hbC), ← hae, ← hbe]
        · have heq : a + b = 2 * (a / 2 + b / 2 + 1) := by omega
          have hae : affScalarMul a P =
              affAdd (affAdd (affScalarMul (a / 2) P) (affScalarMul (a / 2) P)) P := by
            rw [← affScalarMul_two_mul_add_one]; congr 1; omega
          have hbe : affScalarMul b P =
              affAdd (affAdd (affScalarMul (b / 2) P) (affScalarMul (b / 2) P)) P := by
            rw [← affScalarMul_two_mul_add_one]; congr 1; omega
          have hrec2 := ih (a / 2 + b / 2 + 1) (by omega) (a / 2 + b / 2) 1 rfl
          rw [heq, affScalarMul_two_mul, hrec2, affScalarMul_one, hrec]
          have hAB := affAdd_onCurve haC hbC
          have hstep : affAdd (affAdd (affAdd (affScalarMul (a / 2) P) (affScalarMul (b / 2) P)) P)
              (affAdd (affAdd (affScalarMul (a / 2) P) (affScalarMul (b / 2) P)) P) =
              affAdd (affAdd (affAdd (affScalarMul (a / 2) P) (affScalarMul (a / 2) P)) P)
                (affAdd (affAdd (affScalarMul (b / 2) P) (affScalarMul (b / 2) P)) P) := by
            rw [← affAdd_assoc (affAdd_onCurve hAB hP) hAB hP,
              affAdd_assoc hAB hP hAB, affAdd_comm hP hAB,
              ← affAdd_assoc hAB hAB hP, h2ab,
              affAdd_assoc (affAdd_onCurve haC haC) (affAdd_onCurve hbC hbC) hP,
              affAdd_comm (affAdd_onCurve hbC hbC) hP,
              ← affAdd_assoc (affAdd_onCurve haC haC) hP (affAdd_onCurve hbC hbC),
              affAdd_assoc (affAdd_onCurve (affAdd_onCurve haC haC) hP) (affAdd_onCurve hbC hbC) hP,
              affAdd_comm hP (affAdd_onCurve hbC hbC)]
          rw [hstep, ← hae, ← hbe]

theorem affScalarMul_mul (a b : Nat) {P : AffPt} (hP : P.onCurve) :
    affScalarMul (a * b) P = affScalarMul a (affScalarMul b P) := by
  induction a with
  | zero => simp [affScalarMul_zero]
  | succ k ih =>
    rw [Nat.succ_mul, affScalarMul_add _ _ hP, ih,
      affScalarMul_add k 1 (affScalarMul_onCurve b hP), affScalarMul_one]

theorem affScalarMul_neg (k : Nat) {P : AffPt} (hP : P.onCurve) :
    affScalarMul k (affNeg P) = affNeg (affScalarMul k P) := by
  induction k with
  | zero => simp [affScalarMul_zero, affNeg]
  | succ m ih =>
    rw [affScalarMul_add m 1 (affNeg_onCurve hP), affScalarMul_one, ih,
      affScalarMul_add m 1 hP, affScalarMul_one, affNeg_affAdd (affScalarMul_onCurve m hP) hP]

theorem affScalarMul_mod_n256 (k : Nat) {P : AffPt} (hP : P.onCurve)
    (hord : affScalarMul n256 P = .inf) :
    affScalarMul k P = affScalarMul (k % n256) P := by
  have h1 : affScalarMul (n256 * (k / n256) + k % n256) P = affScalarMul (k % n256) P := by
    rw [affScalarMul_add _ _ hP, Nat.mul_comm, affScalarMul_mul _ _ hP, hord, affScalarMul_inf,
      affAdd_inf_left]
  rwa [Nat.div_add_mod] at h1

private theorem affScalarMul_ne_inf_of_prime_order {p : Nat} (hp : Boot0.IsPrime p)
    {P : AffPt} (hP : P.onCurve) (hne : P ≠ .inf)
    (hord : affScalarMul p P = .inf) {m : Nat} (hm1 : 1 ≤ m) (hmp : m < p) :
    affScalarMul m P ≠ .inf := by
  intro hm0
  have hgcd_zero : ∀ a b : Nat, affScalarMul a P = .inf → affScalarMul b P = .inf →
      affScalarMul (Nat.gcd a b) P = .inf := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro b ha hb
      by_cases ha0 : a = 0
      · subst ha0
        simpa [Nat.gcd_zero_left] using hb
      · rw [Nat.gcd_rec]
        refine ih (b % a) (Nat.mod_lt b (Nat.pos_of_ne_zero ha0)) a ?_ ha
        have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
        rw [hdiv, affScalarMul_add _ _ hP, Nat.mul_comm, affScalarMul_mul _ _ hP, ha,
          affScalarMul_inf, affAdd_inf_left] at hb
        exact hb
  have hgcd1 : Nat.gcd m p = 1 := by
    rcases hp.2 (Nat.gcd m p) (Nat.gcd_dvd_right m p) with h1 | h2
    · exact h1
    · exfalso
      have hd : p ∣ m := h2 ▸ Nat.gcd_dvd_left m p
      have hle : p ≤ m := Nat.le_of_dvd (by omega) hd
      omega
  have h1 := hgcd_zero m p hm0 hord
  rw [hgcd1, affScalarMul_one] at h1
  exact hne h1

/-- **Prime-order subgroup theorem (`affScalarMul_ne_inf_of_order_n256`):**
Any non-infinity on-curve point `P` satisfying NIST SP 800-56A full public-key validation
(`n256 • P = O`) has exact prime order `n256`: `m • P ≠ O` for every `1 ≤ m < n256`. -/
theorem affScalarMul_ne_inf_of_order_n256 {P : AffPt} (hP : P.onCurve) (hne : P ≠ .inf)
    (hord : affScalarMul n256 P = .inf) {m : Nat} (hm1 : 1 ≤ m) (hmn : m < n256) :
    affScalarMul m P ≠ .inf :=
  affScalarMul_ne_inf_of_prime_order n256_isPrime hP hne hord hm1 hmn

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
