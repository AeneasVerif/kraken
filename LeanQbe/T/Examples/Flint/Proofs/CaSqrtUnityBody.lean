/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtReuse
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc WP Soundness Proof for `ca_root_of_unity` (`Flint/Proofs/CaSqrtUnity.lean`)

`Γ`-parametric WP soundness (`<= std3`, `0` `sorry`)
for Fn 44 (`ca_root_of_unity`) of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps

/-! ## 0. Private Pure-Kernel Algebra, Trig, & WP Combinator Micro-Kit -/

private theorem nat_fin_gcd {q : Nat} (P : Nat → Prop)
    (h : ∀ k : Fin q, Nat.gcd k.1 q = 1 → P k.1) {p : Nat} (hp : p < q) (hg : Nat.gcd p q = 1) :
    P p :=
  h ⟨p, hp⟩ hg

private theorem r_sub_from_add {a b c : Rat} (h : a + b = c) : a = c + -b := by
  have h1 := congrArg (· + -b) h
  rwa [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1

private theorem r_qlt_one (a b : Nat) (hb : Nat.ble 1 b = true)
    (h : Nat.ble (a * 1 + 1) (1 * b) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b < 1 := by
  have h1 := r_qlt a b 1 1 hb rfl h; rwa [r_div_one] at h1

private theorem r_two_div_eq (p q a b : Nat) (hq : Nat.ble 1 q = true)
    (hb : Nat.ble 1 b = true) (h : (2 * p * b == a * q) = true) :
    2 * (p : Rat) / (q : Rat) = OfNat.ofNat a / OfNat.ofNat b := by
  change ((2 : Nat) : Rat) * (p : Rat) / (q : Rat) = OfNat.ofNat a / OfNat.ofNat b
  rw [← Rat.natCast_mul]
  exact r_qeq (2 * p) q a b hq hb h

private theorem r_two_div_nat (p q a b : Nat) (hq : Nat.ble 1 q = true)
    (hb : Nat.ble 1 b = true) (h : (2 * p * b == a * q) = true) :
    2 * (p : Rat) / OfNat.ofNat q = OfNat.ofNat a / OfNat.ofNat b :=
  r_two_div_eq p q a b hq hb h

private theorem r_q_one_sub (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : (a * d + c * b == b * d) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = 1 + -(OfNat.ofNat c / OfNat.ofNat d) :=
  r_sub_from_add ((r_qadd a b c d 1 1 hb hd rfl (by simpa [Nat.mul_one, Nat.one_mul] using h)).trans
    (r_div_one 1))

private theorem r_q_one_add (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : ((d + c) * b == a * d) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = 1 + OfNat.ofNat c / OfNat.ofNat d :=
  ((r_qadd 1 1 c d a b rfl hd hb (by simpa [Nat.one_mul] using h)).symm.trans (by rw [r_div_one]))

private theorem r_q_two_sub (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : (a * d + c * b == 2 * (b * d)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b = 2 + -(OfNat.ofNat c / OfNat.ofNat d) :=
  r_sub_from_add ((r_qadd a b c d 2 1 hb hd rfl (by simpa [Nat.mul_one] using h)).trans
    (r_div_one 2))

private theorem cr_two_ne_zero : CReal.ofRat 2 ≠ 0 := fun h =>
  r_two_ne ((CReal.ofRat_inj (p := 2) (q := 0)).mp h)

private theorem cr_ofRat_neg_one : CReal.ofRat ((-1 : Int) : Rat) = -1 := by
  rw [show ((-1 : Int) : Rat) = -1 from rfl, CReal.ofRat_neg, CReal.ofRat_one]

private theorem cr_half_mul_two : CReal.ofRat (1 / 2) * CReal.ofRat 2 = 1 := by
  rw [← CReal.ofRat_mul, r_half_mul_two, CReal.ofRat_one]

private theorem cr_div_mul_cancel {a b : CReal} (hb : b ≠ 0) : a / b * b = a := by
  rw [CReal.div_eq_mul_inv, CReal.mul_assoc, CReal.inv_mul_cancel hb, CReal.mul_one]

private theorem cr_inv_mul_self {a : CReal} (ha : a ≠ 0) : a⁻¹ * a⁻¹ = (a * a)⁻¹ := by
  have haa : a * a ≠ 0 := fun h => (CReal.mul_eq_zero_iff.mp h).elim ha ha
  have h1 : (a * a) * (a⁻¹ * a⁻¹) = (a * a) * (a * a)⁻¹ := by
    rw [CReal.mul_inv_cancel haa, CReal.mul_assoc a a (a⁻¹ * a⁻¹),
      ← CReal.mul_assoc a a⁻¹ a⁻¹, CReal.mul_inv_cancel ha, CReal.one_mul,
      CReal.mul_inv_cancel ha]
  have h2 := congrArg ((a * a)⁻¹ * ·) h1
  rwa [← CReal.mul_assoc, CReal.inv_mul_cancel haa, CReal.one_mul,
    ← CReal.mul_assoc, CReal.inv_mul_cancel haa, CReal.one_mul] at h2

private theorem cr_div_sq {a b : CReal} (hb : b ≠ 0) :
    (a / b) * (a / b) = (a * a) / (b * b) := by
  rw [CReal.div_eq_mul_inv, CReal.div_eq_mul_inv, CReal.mul_assoc a b⁻¹,
    ← CReal.mul_assoc b⁻¹ a b⁻¹, CReal.mul_comm b⁻¹ a, CReal.mul_assoc a b⁻¹ b⁻¹,
    ← CReal.mul_assoc a a (b⁻¹ * b⁻¹), cr_inv_mul_self hb]

private theorem cr_lt_of_add_pos {a b d : CReal} (hd : (0 : CReal) < d) (h : a + d = b) :
    a < b := by
  refine ⟨?_, fun heq => hd.2 ?_⟩
  · have h1 := CReal.add_le_add_left a hd.1; rwa [CReal.add_zero, h] at h1
  · have h1 := congrArg (-a + ·) (heq.trans h.symm)
    rwa [CReal.neg_add_cancel, ← CReal.add_assoc, CReal.neg_add_cancel, CReal.zero_add] at h1

private theorem cr_add_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a + b :=
  cr_lt_trans ha (cr_lt_of_add_pos hb rfl)

private theorem cr_rat_pi_lt (hT : CaTransLaws) {r s : Rat} (hrs : r < s) :
    CReal.ofRat r * cPi < CReal.ofRat s * cPi :=
  CReal.mul_lt_mul_of_pos_right ((cReal_ofRat_lt_iff r s).mpr hrs) hT.cPi_pos

private theorem cr_rat_pi_lt_pi (hT : CaTransLaws) {r : Rat} (hr : r < 1) :
    CReal.ofRat r * cPi < cPi := by
  have h1 := cr_rat_pi_lt hT hr
  rwa [CReal.ofRat_one, CReal.one_mul] at h1

private theorem cr_sqrt_pos {r : Rat} (hr : 0 < r) : (0 : CReal) < cSqrt (CReal.ofRat r) := by
  refine ⟨cSqrt_nonneg _, fun h0 => ?_⟩
  have hsq := cSqrt_mul_self ((CReal.ofRat_le_iff 0 r).mpr (Rat.le_of_lt hr))
  rw [← h0, CReal.zero_mul] at hsq
  exact ((cReal_ofRat_lt_iff 0 r).mpr hr).2 hsq

private theorem cr_sub_sub_cancel (a b c d : CReal) :
    (a + b - c) - (b + d - 1) = a - (c + d) + 1 := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
    CReal.neg_add, CReal.neg_add, CReal.neg_neg,
    CReal.add_assoc a b (-c), CReal.add_assoc a (b + -c),
    ← CReal.add_assoc (b + -c) (-b + -d) 1, CReal.add_assoc b (-c) (-b + -d),
    CReal.add_comm (-c) (-b + -d), ← CReal.add_assoc b (-b + -d) (-c),
    ← CReal.add_assoc b (-b) (-d), CReal.add_neg_cancel, CReal.zero_add,
    CReal.add_comm (-d) (-c), ← CReal.neg_add, ← CReal.add_assoc a (-(c + d)) 1,
    ← CReal.sub_eq_add_neg]

private theorem cr_sub_sub_eq (a b c : CReal) :
    (a - b) - (c - a) = (a + a) - (c + b) := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
    CReal.neg_add, CReal.neg_neg, CReal.add_comm (-c) a,
    CReal.add_assoc a (-b), CReal.add_comm (-b) (a + -c),
    ← CReal.add_assoc a (a + -c) (-b), ← CReal.add_assoc a a (-c),
    CReal.add_assoc (a + a) (-c) (-b), ← CReal.neg_add, ← CReal.sub_eq_add_neg]

private theorem cr_triple_cos_factor (c s : CReal) (hpy : s * s + c * c = 1)
    (h3 : -1 = (c * c - s * s) * c - (s * c + c * s) * s) :
    (CReal.ofRat 2 * c - 1) * (CReal.ofRat 2 * c - 1) * (c + 1) = 0 := by
  let u := c * c
  let v := CReal.ofRat 2 * c
  let w := CReal.ofRat 2 * u
  have hs2 : s * s = 1 - u := by
    have h1 := congrArg (· + -u) hpy
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg] at h1
  have hvc : v * c = w := CReal.mul_assoc (CReal.ofRat 2) c c
  have h1 : (u - s * s) * c = v * u - c := by
    rw [hs2, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
      CReal.add_comm (-1) u, ← CReal.add_assoc, ← cr_two_mul, CReal.add_mul,
      CReal.neg_mul, CReal.one_mul, ← CReal.sub_eq_add_neg, ← CReal.mul_assoc,
      CReal.mul_assoc (CReal.ofRat 2 * c) c c]
  have h2 : (s * c + c * s) * s = v - v * u := by
    rw [CReal.mul_comm s c, ← cr_two_mul, CReal.mul_assoc, CReal.mul_assoc,
      hs2, ← CReal.mul_assoc, CReal.mul_sub, CReal.mul_one]
  rw [h1, h2, cr_sub_sub_eq] at h3
  have hstep1 : (v - 1) * (c + 1) = w + c - 1 := by
    rw [CReal.sub_mul, CReal.mul_add, CReal.mul_one, CReal.one_mul, hvc,
      CReal.sub_eq_add_neg, CReal.neg_add, ← CReal.add_assoc, CReal.add_assoc w]
    dsimp only [v]
    rw [cr_two_mul c, CReal.add_assoc c c (-c), CReal.add_neg_cancel, CReal.add_zero,
      ← CReal.sub_eq_add_neg]
  have hvw : v * w = v * u + v * u := by dsimp only [w]; rw [cr_two_mul u, CReal.mul_add]
  rw [CReal.mul_assoc, hstep1, CReal.sub_mul, CReal.mul_sub, CReal.mul_add, CReal.mul_one,
    CReal.one_mul, hvc, cr_sub_sub_cancel, hvw, ← h3, CReal.neg_add_cancel]

private theorem caRoot_exp_pure_im (hT : CaTransLaws) (θ : CReal) :
    caComplexExp (0, θ) = (cCos θ, cSin θ) := by
  unfold caComplexExp; dsimp only; rw [hT.cExp_zero, CReal.one_mul, CReal.one_mul]

private theorem caRoot_exp_two_sub (hT : CaTransLaws) (r : Rat) :
    caComplexExp (0, CReal.ofRat (2 + -r) * cPi) =
      (cCos (CReal.ofRat r * cPi), -cSin (CReal.ofRat r * cPi)) := by
  rw [CReal.ofRat_add, CReal.ofRat_neg, CReal.add_mul, CReal.neg_mul, caRoot_exp_pure_im hT]
  have ha := hT.cSin_cCos_add (CReal.ofRat 2 * cPi) (-(CReal.ofRat r * cPi))
  rw [hT.cSin_neg, hT.cCos_neg, hT.cSin_cCos_two_pi.1, hT.cSin_cCos_two_pi.2] at ha
  apply CComplex.ext <;> dsimp only
  · rw [ha.2, CReal.one_mul, CReal.zero_mul, CReal.sub_zero]
  · rw [ha.1, CReal.zero_mul, CReal.zero_add, CReal.one_mul]

private theorem caRoot_quadrant_div (hT : CaTransLaws) {r : Rat} {c s d x y : CReal}
    (hcs : cCos (CReal.ofRat r * cPi) = c ∧ cSin (CReal.ofRat r * cPi) = s)
    (hcd : c * d = x) (hsd : s * d = y) (hd : d ≠ 0) :
    (∀ θq : Rat, θq = r →
      caComplexDiv (x, y) (d, 0) = caComplexExp (0, CReal.ofRat θq * cPi)) ∧
    (∀ θq : Rat, θq = 1 + -r →
      caComplexDiv (-x, y) (d, 0) = caComplexExp (0, CReal.ofRat θq * cPi)) ∧
    (∀ θq : Rat, θq = 1 + r →
      caComplexDiv (-x, -y) (d, 0) = caComplexExp (0, CReal.ofRat θq * cPi)) ∧
    (∀ θq : Rat, θq = 2 + -r →
      caComplexDiv (x, -y) (d, 0) = caComplexExp (0, CReal.ofRat θq * cPi)) := by
  have hdC : (d, (0 : CReal)) ≠ (0, 0) := fun h => hd (congrArg Prod.fst h)
  have hmul : ∀ a b : CReal, CComplex.cMul (a, b) (d, 0) = (a * d, b * d) := fun a b => by
    apply CComplex.ext <;> dsimp only [CComplex.cMul]
    · rw [CReal.mul_zero, CReal.sub_zero]
    · rw [CReal.mul_zero, CReal.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ rfl; rw [cComplex_cDiv_eq_iff hdC, caRoot_exp_pure_im hT, hcs.1, hcs.2, hmul, hcd, hsd]
  · rintro _ rfl
    rw [cComplex_cDiv_eq_iff hdC, CReal.ofRat_add, CReal.ofRat_one, CReal.ofRat_neg, CReal.add_mul,
      CReal.one_mul, CReal.neg_mul, caRoot_exp_pure_im hT]
    have ha := hT.cSin_cCos_add cPi (-(CReal.ofRat r * cPi))
    rw [hT.cSin_neg, hT.cCos_neg, hT.cSin_cCos_pi.1, hT.cSin_cCos_pi.2, hcs.1, hcs.2] at ha
    rw [ha.1, ha.2, hmul]; apply CComplex.ext <;> dsimp only
    · rw [CReal.neg_mul, CReal.one_mul, CReal.zero_mul, CReal.sub_zero, CReal.neg_mul, hcd]
    · rw [CReal.zero_mul, CReal.zero_add, CReal.neg_mul, CReal.mul_neg, CReal.one_mul,
        CReal.neg_neg, hsd]
  · rintro _ rfl
    rw [cComplex_cDiv_eq_iff hdC, CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul,
      caRoot_exp_pure_im hT]
    have ha := hT.cSin_cCos_add cPi (CReal.ofRat r * cPi)
    rw [hT.cSin_cCos_pi.1, hT.cSin_cCos_pi.2, hcs.1, hcs.2] at ha
    rw [ha.1, ha.2, hmul]; apply CComplex.ext <;> dsimp only
    · rw [CReal.neg_mul, CReal.one_mul, CReal.zero_mul, CReal.sub_zero, CReal.neg_mul, hcd]
    · rw [CReal.zero_mul, CReal.zero_add, CReal.neg_mul, CReal.one_mul, CReal.neg_mul, hsd]
  · rintro _ rfl
    rw [cComplex_cDiv_eq_iff hdC, caRoot_exp_two_sub hT, hcs.1, hcs.2, hmul]
    apply CComplex.ext <;> dsimp only
    · exact hcd.symm
    · rw [CReal.neg_mul, hsd]

private theorem cc_q36_lhs (x re im : CReal) :
    CComplex.cAdd (CComplex.cMul (CComplex.cMul (x, 0) (0, 1)) (im, 0)) (re, 0) =
      (re, x * im) := by
  apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul]
  · simp only [CReal.mul_zero, CReal.zero_mul, CReal.sub_self, CReal.zero_add]
  · simp only [CReal.mul_zero, CReal.mul_one, CReal.add_zero, CReal.zero_add]

private theorem cc_q8_lhs (re im : CReal) :
    CComplex.cAdd (CComplex.cMul (0, 1) (im, 0)) (re, 0) = (re, im) := by
  apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul]
  · simp only [CReal.mul_zero, CReal.zero_mul, CReal.sub_self, CReal.zero_add]
  · simp only [CReal.mul_zero, CReal.one_mul, CReal.zero_add, CReal.add_zero]

private theorem cc_q12_lhs (x re im : CReal) :
    CComplex.cAdd (CComplex.cMul (x, 0) (re, 0)) (CComplex.cMul (0, 1) (im, 0)) =
      (x * re, im) := by
  apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul]
  · simp only [CReal.mul_zero, CReal.zero_mul, CReal.sub_zero, CReal.sub_self, CReal.add_zero]
  · simp only [CReal.mul_zero, CReal.zero_mul, CReal.one_mul, CReal.add_zero, CReal.zero_add]

private theorem cc_pm1_ne_zero {z : Int} (h : z = 1 ∨ z = -1) :
    CReal.ofRat (z : Rat) ≠ 0 := by
  rcases h with rfl | rfl
  · exact CReal.one_ne_zero
  · exact fun h0 => absurd ((CReal.ofRat_inj (p := -1) (q := 0)).mp h0) (by decide)

private theorem cc_ite_pm1 (c : Prop) [Decidable c] :
    (if c then (1 : Int) else -1) = 1 ∨ (if c then (1 : Int) else -1) = -1 := by
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem evalZPolyC_quad_im (c : Int) (z : CComplex) :
    (evalZPolyC [c, 0, 1] z).2 = z.1 * z.2 + z.2 * z.1 := by
  change (CComplex.cAdd (CReal.ofRat (c : Rat), 0)
    (CComplex.cMul z (CComplex.cAdd (CReal.ofRat ((0 : Int) : Rat), 0)
      (CComplex.cMul z (CComplex.cAdd (CReal.ofRat ((1 : Int) : Rat), 0)
        (CComplex.cMul z (0, 0))))))).2 = z.1 * z.2 + z.2 * z.1
  dsimp only [CComplex.cAdd, CComplex.cMul]
  simp only [show ((0 : Int) : Rat) = 0 from rfl, show ((1 : Int) : Rat) = 1 from rfl,
    CReal.ofRat_zero, CReal.ofRat_one, CReal.mul_zero,
    CReal.add_zero, CReal.zero_add, CReal.sub_zero, CReal.mul_one]

/-! ### Pure `sep_assoc`/`sep_comm` Separation Combinators -/

private theorem sep_assoc_mem {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m :=
  (sep_assoc A B C) ▸ h

private theorem sep_comm_l_mem {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m :=
  (sep_comm_l A B C) ▸ h

private theorem sep_swap_r {C A B D : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ A ⋆ (B ⋆ D)) m) : (C ⋆ B ⋆ (A ⋆ D)) m := by
  rw [sep_assoc C A, sep_comm_l A B, ← sep_assoc C B] at h; exact h

private theorem sep_group_mid {C A B1 B2 E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ A ⋆ (B1 ⋆ (B2 ⋆ E))) m) : (C ⋆ A ⋆ ((B1 ⋆ B2) ⋆ E)) m := by
  rw [← sep_assoc B1 B2 E] at h; exact h

private theorem sep_to_fail {C A B D E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ A ⋆ (B ⋆ (D ⋆ E))) m) : (C ⋆ (A ⋆ B) ⋆ D ⋆ E) m := by
  rw [sep_assoc C A, ← sep_assoc A B, ← sep_assoc C (A ⋆ B),
    ← sep_assoc (C ⋆ (A ⋆ B))] at h
  exact h

private theorem sep_to_fail2 {C A B1 B2 D E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ A ⋆ (B1 ⋆ (B2 ⋆ (D ⋆ E)))) m) : (C ⋆ (A ⋆ (B1 ⋆ B2)) ⋆ D ⋆ E) m :=
  sep_to_fail (sep_group_mid h)

private theorem sep_rot_12 {C A B1 B2 E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ A ⋆ ((B1 ⋆ B2) ⋆ E)) m) : (C ⋆ B1 ⋆ (A ⋆ (B2 ⋆ E))) m := by
  rw [sep_assoc B1 B2 E] at h; exact sep_swap_r h

private theorem sep_rot_13 {C A B1 B2 E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ A ⋆ ((B1 ⋆ B2) ⋆ E)) m) : (C ⋆ B2 ⋆ ((A ⋆ B1) ⋆ E)) m := by
  rw [sep_comm B1 B2] at h; exact sep_group_mid (sep_rot_12 h)

private theorem sep_mono_rot12 {C A B B' D E : Mem 64 → Prop} {m : Mem 64}
    (hM : ∀ m', B m' → B' m') (h : (C ⋆ A ⋆ ((B ⋆ D) ⋆ E)) m) :
    (C ⋆ B' ⋆ (A ⋆ (D ⋆ E))) m :=
  Std.ExtHashMap.sep_mono
    (fun _ hc => Std.ExtHashMap.sep_mono (fun _ x => x) hM hc) (fun _ x => x) (sep_rot_12 h)

private theorem sep_init_t {C R1 R2 R3 R4 R5 : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ R1 ⋆ R2 ⋆ R3 ⋆ R4 ⋆ R5) m) : (C ⋆ R4 ⋆ ((R3 ⋆ R2) ⋆ (R1 ⋆ R5))) m := by
  rw [sep_assoc (C ⋆ R1 ⋆ R2 ⋆ R3), sep_assoc (C ⋆ R1 ⋆ R2), sep_assoc (C ⋆ R1), sep_assoc C,
    sep_comm_l R3 R4, sep_comm_l R2 R4, sep_comm_l R1 R4, ← sep_assoc C R4,
    sep_comm_l R1 R2, sep_comm_l R1 R3, sep_comm_l R2 R3, ← sep_assoc R3 R2] at h
  exact h

private theorem sep_init_ic {C R1 R2 R3 R4 R5 : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ R1 ⋆ R2 ⋆ R3 ⋆ R4 ⋆ R5) m) : (C ⋆ R2 ⋆ ((R3 ⋆ R4) ⋆ (R1 ⋆ R5))) m := by
  rw [sep_assoc (C ⋆ R1 ⋆ R2 ⋆ R3), sep_assoc (C ⋆ R1 ⋆ R2), sep_assoc (C ⋆ R1), sep_assoc C,
    sep_comm_l R1 R2, ← sep_assoc C R2,
    sep_comm_l R1 R3, sep_comm_l R1 R4, ← sep_assoc R3 R4] at h
  exact h

private theorem sep_to_div_si {C A B D E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ A ⋆ (B ⋆ (D ⋆ E))) m) : (C ⋆ D ⋆ (A ⋆ (B ⋆ E))) m := by
  rw [sep_comm_l B D] at h; exact sep_swap_r h

private theorem sep_from_div_si {C A B D E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ D ⋆ (A ⋆ (B ⋆ E))) m) : (C ⋆ (A ⋆ B) ⋆ D ⋆ E) m := by
  rw [sep_assoc C D, sep_comm_l D A, sep_comm_l D B, ← sep_assoc A B,
    ← sep_assoc C (A ⋆ B), ← sep_assoc (C ⋆ (A ⋆ B))] at h
  exact h

private theorem sep_q8_div_pre {C S T Ic Ic' Res R : Mem 64 → Prop} {m : Mem 64}
    (hM : ∀ m', Ic m' → Ic' m') (h : (C ⋆ S ⋆ ((T ⋆ Ic) ⋆ (Res ⋆ R))) m) :
    (C ⋆ Res ⋆ (Ic' ⋆ (S ⋆ (T ⋆ R)))) m := by
  rw [sep_comm T Ic] at h
  have h1 := sep_mono_rot12 hM h
  rw [sep_comm_l T Res, sep_comm_l S Res] at h1
  exact sep_swap_r h1

private theorem sep_from_div {C Res A B D E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ Res ⋆ (A ⋆ (B ⋆ (D ⋆ E)))) m) : (C ⋆ (A ⋆ B ⋆ D) ⋆ Res ⋆ E) m := by
  rw [sep_assoc C Res, sep_comm_l Res A, sep_comm_l Res B, sep_comm_l Res D,
    ← sep_assoc A B, ← sep_assoc (A ⋆ B) D, ← sep_assoc C (A ⋆ B ⋆ D),
    ← sep_assoc (C ⋆ (A ⋆ B ⋆ D))] at h
  exact h

private theorem sep_ctx_unary_self {L : CaCtxLayout} {ctx dst : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st dst x ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst dst x F) m :=
  Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hO => by
    unfold CaUnaryPre; simp only [↓reduceIte]
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hO
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, fun h => absurd rfl h, h2⟩) (sep_assoc_mem hm)

private theorem sep_ctx_bin_self {L : CaCtxLayout} {ctx acc yPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {xa y : CaElemRef}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st acc xa ⋆ (CaFullAt st yPtr y ⋆ P)) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs acc acc yPtr xa y (CaFullAt st yPtr y ⋆ P)) m :=
  Std.ExtHashMap.sep_mono (fun _ h => h)
    (fun _ hO => caFullAt_caReads_to_binPre_self hO (fun _ hR => caFullAt_to_caReads hR))
    (sep_assoc_mem hm)

private theorem wp_chk_rc1 {Γ : Env} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    {m : Mem 64} (hk : wp Γ Q X k m) :
    wp Γ Q X
      (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var 1#64, Arg.imm 0, ()) } fun b =>
       .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) k) m :=
  ⟨fun h => Bool.noConfusion h, fun _ => hk⟩

private theorem wp_chk_rc0 {Γ : Env} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    {m : Mem 64} (hq : Q (0#64, ()) m) :
    wp Γ Q X
      (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var 0#64, Arg.imm 0, ()) } fun b =>
       .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) k) m :=
  ⟨fun _ => hq, fun h => Bool.noConfusion h⟩

private theorem wp_ca_set_si_chk {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    {L : CaCtxLayout} {ctx resPtr dst v : BitVec 64}
    {st0 st : PoolState} {ar0 ar : ArenaState} {cs0 cs : CaCtxState}
    {q : Rat} {P R : Mem 64 → Prop} {k : Expr Val Cont [i64]} {m : Mem 64}
    (hStep : CaStep st0 st ar0 ar cs0 cs) (hv : (v.toInt : Rat) = q)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ (P ⋆ (CaFullSlot resPtr ⋆ R))) m)
    (hFail : ∀ st' ar' cs' F m', CaStep st0 st' ar0 ar' cs0 cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ F ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ st1 ar1 m1, CaStep st0 st1 ar0 ar1 cs0 cs → PoolState.Extends st st1 →
      (CaCtxFullAt L ctx st1 ar1 cs ⋆ CaFullAt st1 dst (.rat q) ⋆
        (P ⋆ (CaFullSlot resPtr ⋆ R))) m1 → wp Γ Q X k m1) :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
         (Arg.var ctx, Arg.var dst, Arg.var v, ()) fun r =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r.1, Arg.imm 0, ()) } fun b =>
       .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) k) m := by
  refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, P ⋆ (CaFullSlot resPtr ⋆ R), hStep.1, hStep.2.2.1, hm,
    fun rc st1 ar1 m1 _ hP1 => ?_⟩
  have hS1 := CaStep.trans hStep (CaStep.of_poly hP1)
  exact ⟨fun _ hm1 => wp_chk_rc1 (hK st1 ar1 m1 hS1 hP1.2.1 (hv ▸ hm1)),
    fun _ hm1 => wp_chk_rc0 (hFail st1 ar1 cs _ m1 hS1 (sep_to_fail hm1))⟩

private theorem wp_ca_sqrt_rat_chk {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    {L : CaCtxLayout} {ctx resPtr dst src : BitVec 64}
    {st0 st : PoolState} {ar0 ar : ArenaState} {cs0 cs : CaCtxState}
    {q : Rat} {P R : Mem 64 → Prop} {k : Expr Val Cont [i64]} {m : Mem 64}
    (hStep : CaStep st0 st ar0 ar cs0 cs) (hq : 0 ≤ q)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆
      (CaFullAt st src (.rat q) ⋆ (P ⋆ (CaFullSlot resPtr ⋆ R)))) m)
    (hFail : ∀ st' ar' cs' F m', CaStep st0 st' ar0 ar' cs0 cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ F ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ st1 ar1 cs1 sE m1, CaStep st0 st1 ar0 ar1 cs0 cs1 → CaStep st st1 ar ar1 cs cs1 →
      CaElemWf cs1 sE → caFieldScale cs1 (caElemFieldIdx sE) = 1 →
      caDen cs1.toRef sE = some (cSqrt (CReal.ofRat q), 0) →
      (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 dst sE ⋆
        ((CaFullAt st src (.rat q) ⋆ P) ⋆ (CaFullSlot resPtr ⋆ R))) m1 → wp Γ Q X k m1) :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt"
         (Arg.var ctx, Arg.var dst, Arg.var src, ()) fun r =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r.1, Arg.imm 0, ()) } fun b =>
       .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) k) m := by
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack (sep_assoc_mem hm)).1
  have hPre := caFullSlot_readable_to_unaryPre_ctx hm (fun _ hR => Or.inl (caFullAt_to_caReads hR))
  refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, .rat q, _, hStep.1, hStep.2.2.1, trivial, Or.inl ⟨_, rfl⟩, hPre,
    fun rc st1 ar1 cs1 sE m1 _ hSt => ?_⟩
  have hS1 := CaStep.trans hStep hSt
  exact ⟨fun _ hwf hsc hRat _ _ hm1 => wp_chk_rc1 (hK st1 ar1 cs1 sE m1 hS1 hSt hwf
    (hsc (caFieldScale_zero hcsWf))
    (by rw [hRat q rfl, caComplexSqrt_real_nonneg ((CReal.ofRat_le_iff 0 q).mpr hq)])
    (sep_group_mid hm1)),
    fun _ hm1 => wp_chk_rc0 (hFail st1 ar1 cs1 _ m1 hS1 (sep_to_fail2 hm1))⟩

private theorem wp_ca_sqrt3_init {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic s t : BitVec 64}
    {st : PoolState} {ar ar1 : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]} {m0 : Mem 64}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆
            CaFullSlot s ⋆ CaFullSlot t ⋆ R) m0)
    (hFail : ∀ st' ar' cs' F m', CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ F ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ st1 st2 ar3 cs2 sE m2, CaStep st st2 ar ar3 cs cs2 →
      CaElemWf cs2 sE → caFieldScale cs2 (caElemFieldIdx sE) = 1 →
      caDen cs2.toRef sE = some (cSqrt (CReal.ofRat 3), 0) →
      (CaCtxFullAt L ctx st2 ar3 cs2 ⋆ CaFullAt st2 s sE ⋆
        ((CaFullAt st1 t (.rat 3) ⋆ CaFullSlot ic) ⋆ (CaFullSlot resPtr ⋆ R))) m2 →
      wp Γ Q X k m2) :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
         (Arg.var ctx, Arg.var t, Arg.var (BitVec.signExtend 64 (3#32)), ()) fun r1 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
       .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt"
            (Arg.var ctx, Arg.var s, Arg.var t, ()) fun r2 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
          .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ())) k)) m0 := by
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  refine wp_ca_set_si_chk hSetSi hStep01
    (by decide : ((BitVec.signExtend 64 (3#32)).toInt : Rat) = 3)
    (sep_init_t hm0) hFail fun st1 ar2 m1 hStep1 _ hm1 => ?_
  exact wp_ca_sqrt_rat_chk hSqrt hStep1 (by decide) (sep_rot_12 hm1) hFail
    fun st2 ar3 cs2 sE m2 hStep12 _ hwfS hscS1 hDenS hm2 =>
      hK st1 st2 ar3 cs2 sE m2 hStep12 hwfS hscS1 hDenS hm2

private theorem wp_ca_i_chk {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hI : Γ.Has "ca_i" caIFullSpec)
    {L : CaCtxLayout} {ctx resPtr dst : BitVec 64}
    {st0 st : PoolState} {ar0 ar : ArenaState} {cs0 cs : CaCtxState}
    {P R : Mem 64 → Prop} {k : Expr Val Cont [i64]} {m : Mem 64}
    (hStep : CaStep st0 st ar0 ar cs0 cs)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ (P ⋆ (CaFullSlot resPtr ⋆ R))) m)
    (hFail : ∀ st' ar' cs' F m', CaStep st0 st' ar0 ar' cs0 cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ F ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ st1 ar1 cs1 icE m1, CaStep st0 st1 ar0 ar1 cs0 cs1 → CaStep st st1 ar ar1 cs cs1 →
      CaElemWf cs1 icE → caFieldScale cs1 (caElemFieldIdx icE) = 1 →
      caDen cs1.toRef icE = some (0, 1) →
      (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 dst icE ⋆
        (P ⋆ (CaFullSlot resPtr ⋆ R))) m1 → wp Γ Q X k m1) :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_i"
         (Arg.var ctx, Arg.var dst, ()) fun r =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r.1, Arg.imm 0, ()) } fun b =>
       .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) k) m := by
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, P ⋆ (CaFullSlot resPtr ⋆ R), hStep.1, hStep.2.2.1, hm,
    fun rc st1 ar1 cs1 icE m1 _ hSt => ?_⟩
  have hS1 := CaStep.trans hStep hSt
  exact ⟨fun _ hwf hsc hDen hm1 => wp_chk_rc1 (hK st1 ar1 cs1 icE m1 hS1 hSt hwf hsc hDen hm1),
    fun _ hm1 => wp_chk_rc0 (hFail st1 ar1 cs1 _ m1 hS1 (sep_to_fail hm1))⟩

private theorem wp_ca_scalar_self_chk {Γ : Env} {Q : Post [i64]} {X : XPost} {fn : Sym}
    {op : CComplex → Int → CComplex}
    (hFn : Γ.Has fn (caScalarOpSpec (fun _ => True) op))
    {L : CaCtxLayout} {ctx resPtr dst v : BitVec 64}
    {st0 st : PoolState} {ar0 ar : ArenaState} {cs0 cs : CaCtxState}
    {x : CaElemRef} {zx : CComplex} {P R : Mem 64 → Prop} {k : Expr Val Cont [i64]} {m : Mem 64}
    (hStep : CaStep st0 st ar0 ar cs0 cs) (hwf : CaElemWf cs x)
    (hsc : caFieldScale cs (caElemFieldIdx x) = 1)
    (hDen : caDen cs.toRef x = some zx) (hnz : zx ≠ (0, 0))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st dst x ⋆ (P ⋆ (CaFullSlot resPtr ⋆ R))) m)
    (hFail : ∀ st' ar' cs' F m', CaStep st0 st' ar0 ar' cs0 cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ F ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ st1 ar1 cs1 x1 m1, CaStep st0 st1 ar0 ar1 cs0 cs1 → CaStep st st1 ar ar1 cs cs1 →
      CaElemWf cs1 x1 → caFieldScale cs1 (caElemFieldIdx x1) = 1 →
      caDen cs1.toRef x1 = some (op zx v.toInt) →
      (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 dst x1 ⋆
        (P ⋆ (CaFullSlot resPtr ⋆ R))) m1 → wp Γ Q X k m1) :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) fn
         (Arg.var ctx, Arg.var dst, Arg.var dst, Arg.var v, ()) fun r =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r.1, Arg.imm 0, ()) } fun b =>
       .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) k) m := by
  refine wp_call_spec hFn ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, x, P ⋆ (CaFullSlot resPtr ⋆ R), hStep.1, hStep.2.2.1, hwf, trivial,
    sep_ctx_unary_self hm, fun rc st1 ar1 cs1 x1 m1 _ hSt => ?_⟩
  have hS1 := CaStep.trans hStep hSt
  exact ⟨fun _ hwf1 hsc1 hDen1 _ hm1 => wp_chk_rc1 (hK st1 ar1 cs1 x1 m1 hS1 hSt hwf1
    (hsc1 hsc) (hDen1 zx hDen (fun _ => hnz)) hm1),
    fun _ hm1 => wp_chk_rc0 (hFail st1 ar1 cs1 _ m1 hS1 (sep_to_fail hm1))⟩

private theorem wp_ca_div_si2_ret {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    {L : CaCtxLayout} {ctx resPtr src : BitVec 64}
    {st0 st : PoolState} {ar0 ar : ArenaState} {cs0 cs : CaCtxState}
    {x : CaElemRef} {zx target : CComplex} {P R : Mem 64 → Prop} {m : Mem 64}
    (hStep : CaStep st0 st ar0 ar cs0 cs) (hwf : CaElemWf cs x)
    (hsc : caFieldScale cs (caElemFieldIdx x) = 1)
    (hDen : caDen cs.toRef x = some zx)
    (hEq : caComplexDiv zx (CReal.ofRat 2, 0) = target)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st src x ⋆ (P ⋆ (CaFullSlot resPtr ⋆ R))) m)
    (hFail : ∀ st' ar' cs' F m', CaStep st0 st' ar0 ar' cs0 cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ F ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ st' ar' cs' xr F m', CaStep st0 st' ar0 ar' cs0 cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 → caDen cs'.toRef xr = some target →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ F ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (.let_ { code := .sext 32 64, args := (Arg.imm (2#32), ()) } fun p2 =>
       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
         (Arg.var ctx, Arg.var resPtr, Arg.var src, Arg.var p2.1, ()) fun r =>
       .ret (Arg.var r.1, ())) m := by
  have hPre := caFullSlot_readable_to_unaryPre_ctx (sep_to_div_si hm)
    (fun _ hR => Or.inl (caFullAt_to_caReads hR))
  refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, x, _, hStep.1, hStep.2.2.1, hwf, by decide, hPre,
    fun rc st1 ar1 cs1 xr m1 _ hSt => ?_⟩
  have hS1 := CaStep.trans hStep hSt
  dsimp only; refine ⟨fun h1 hwfR hscR hDenR _ hm1 => ?_, fun h0 hm1 => ?_⟩
  · subst h1
    have hD := hDenR zx hDen (fun h => absurd h (by decide))
    exact hSucc st1 ar1 cs1 xr (CaFullAt st src x ⋆ P) m1 hS1 hwfR (hscR hsc)
      (hD.trans (congrArg some hEq)) (sep_from_div_si hm1)
  · subst h0
    exact hFail st1 ar1 cs1 (CaFullAt st src x ⋆ P) m1 hS1 (sep_from_div_si hm1)

public section

/-! ## 1. Pure Cyclotomic & Trigonometric Soundness Lemmas -/

theorem caRoot_exp_add_two_pi_int (hT : CaTransLaws) (θ : CReal) (k : Int) :
    caComplexExp (0, θ + CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) =
      caComplexExp (0, θ) := by
  have h1 : (0, θ + CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) =
      CComplex.cAdd (0, θ) (CComplex.cMul (CReal.ofRat (k : Rat), 0) (0, CReal.ofRat 2 * cPi)) := by
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul]
    · rw [CReal.mul_zero, CReal.zero_mul, CReal.sub_self, CReal.add_zero]
    · rw [CReal.zero_mul, CReal.add_zero]
  rw [h1, hT.caComplexExp_add, hT.caComplexExp_mul_int]
  have h2pi : caComplexExp (0, CReal.ofRat 2 * cPi) = (1, 0) := by
    rw [caRoot_exp_pure_im hT, hT.cSin_cCos_two_pi.1, hT.cSin_cCos_two_pi.2]
  rw [h2pi]
  have hpow1 : ∀ n : Nat, caComplexPow ((1 : CReal), (0 : CReal)) n = (1, 0) := fun n => by
    induction n with
    | zero => rfl
    | succ t iht =>
      change CComplex.cMul (caComplexPow (1, 0) t) (1, 0) = (1, 0)
      rw [iht, cMul_one_pair]
  have hinv1 : caComplexInv ((1 : CReal), (0 : CReal)) = (1, 0) := by
    have h := cComplex_mul_cInv_self (z := ((1 : CReal), (0 : CReal)))
      (fun h => CReal.one_ne_zero (congrArg Prod.fst h))
    rwa [one_cMul_pair] at h
  have hz1 : caComplexZPow ((1 : CReal), (0 : CReal)) k = (1, 0) := by
    unfold caComplexZPow
    by_cases hk : 0 ≤ k <;> simp only [hk, ↓reduceIte, hpow1, hinv1]
  rw [hz1, cMul_one_pair]

private theorem caRoot_half_pi_lt_pi (hT : CaTransLaws) : CReal.ofRat (1 / 2) * cPi < cPi :=
  cr_rat_pi_lt_pi hT (r_qlt_one 1 2 rfl rfl)

private theorem caRoot_cos_pos_of_pos_lt_half_pi (hT : CaTransLaws) {θ : CReal}
    (h0 : (0 : CReal) < θ) (hlt : θ < CReal.ofRat (1 / 2) * cPi) : (0 : CReal) < cCos θ := by
  have hsub : cSin (CReal.ofRat (1 / 2) * cPi - θ) = cCos θ := by
    have ha := (hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (-θ)).1
    rw [← CReal.sub_eq_add_neg, hT.cSin_neg, hT.cCos_neg, hT.cSin_cCos_half_pi.1,
      hT.cSin_cCos_half_pi.2, CReal.one_mul, CReal.zero_mul, CReal.add_zero] at ha
    exact ha
  rw [← hsub]
  refine hT.cSin_pos_of_pos_lt_pi _
    ⟨CReal.sub_nonneg_iff.mpr hlt.1, fun h => hlt.2 (CReal.sub_eq_zero_iff.mp h.symm).symm⟩ ?_
  have hltH : CReal.ofRat (1 / 2) * cPi - θ < CReal.ofRat (1 / 2) * cPi :=
    cr_lt_of_add_pos h0 (by rw [CReal.sub_eq_add_neg, CReal.add_assoc, CReal.neg_add_cancel,
      CReal.add_zero])
  exact cr_lt_trans hltH (caRoot_half_pi_lt_pi hT)

private theorem caRoot_cos_sin_third_pi (hT : CaTransLaws) :
    cCos (CReal.ofRat (1 / 3) * cPi) = CReal.ofRat (1 / 2) ∧
    cSin (CReal.ofRat (1 / 3) * cPi) = cSqrt (CReal.ofRat 3) / CReal.ofRat 2 := by
  let α := CReal.ofRat (1 / 3) * cPi
  have hα0 : (0 : CReal) < α :=
    cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 3)).mpr (r_qpos 1 3 rfl rfl)) hT.cPi_pos
  have hcPos : (0 : CReal) < cCos α :=
    caRoot_cos_pos_of_pos_lt_half_pi hT hα0 (cr_rat_pi_lt hT (r_qlt 1 3 1 2 rfl rfl rfl))
  have hsPos : (0 : CReal) < cSin α :=
    hT.cSin_pos_of_pos_lt_pi α hα0 (cr_rat_pi_lt_pi hT (r_qlt_one 1 3 rfl rfl))
  have h2 := hT.cSin_cCos_add α α
  have h3 := (hT.cSin_cCos_add (α + α) α).2
  have h3α : (α + α) + α = cPi := by
    dsimp only [α]
    rw [← CReal.add_mul, ← CReal.add_mul, ← CReal.ofRat_add, ← CReal.ofRat_add,
      r_qadd 1 3 1 3 2 3 rfl rfl rfl rfl, r_qadd 2 3 1 3 1 1 rfl rfl rfl rfl, r_div_one,
      CReal.ofRat_one, CReal.one_mul]
  rw [h3α, hT.cSin_cCos_pi.2, h2.1, h2.2] at h3
  have hpy := hT.cSin_sq_add_cCos_sq α
  have hfac := cr_triple_cos_factor (cCos α) (cSin α) hpy h3
  have hc1Ne : cCos α + 1 ≠ 0 := (cr_add_pos hcPos CReal.zero_lt_one).2.symm
  have hcEq : cCos α = CReal.ofRat (1 / 2) := by
    have hsq0 := (CReal.mul_eq_zero_iff.mp hfac).resolve_right hc1Ne
    have hlin := (CReal.mul_eq_zero_iff.mp hsq0).elim id id
    have h2c : CReal.ofRat 2 * cCos α = 1 := CReal.sub_eq_zero_iff.mp hlin
    have hm := congrArg (CReal.ofRat (1 / 2) * ·) h2c
    rwa [← CReal.mul_assoc, cr_half_mul_two, CReal.one_mul, CReal.mul_one] at hm
  have hsEq : cSin α = cSqrt (CReal.ofRat 3) / CReal.ofRat 2 := by
    have hrnn : 0 ≤ cSqrt (CReal.ofRat 3) / CReal.ofRat 2 := by
      rw [CReal.div_eq_mul_inv]
      exact CReal.mul_nonneg (cSqrt_nonneg _) (cr_inv_pos cr_ofRat_two_pos).1
    apply CReal.eq_of_sq_eq hsPos.1 hrnn
    have hsqL : cSin α * cSin α = CReal.ofRat (3 / 4) := by
      rw [hcEq, ← CReal.ofRat_mul, r_half_sq] at hpy
      have h1 := congrArg (· + -CReal.ofRat (1 / 4)) hpy
      rw [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, ← CReal.ofRat_one,
        ← CReal.ofRat_neg, ← CReal.ofRat_add] at h1
      rwa [(r_q_one_sub 3 4 1 4 rfl rfl rfl).symm] at h1
    have hsqR : (cSqrt (CReal.ofRat 3) / CReal.ofRat 2) *
        (cSqrt (CReal.ofRat 3) / CReal.ofRat 2) = CReal.ofRat (3 / 4) := by
      rw [cr_div_sq cr_two_ne_zero, cSqrt_mul_self ((CReal.ofRat_le_iff 0 3).mpr (by decide)),
        ← CReal.ofRat_mul, r_nmul 2 2 4 rfl, ← CReal.ofRat_div]
    rw [hsqL, hsqR]
  exact ⟨hcEq, hsEq⟩

private theorem caRoot_cos_sin_quarter_pi (hT : CaTransLaws) :
    cCos (CReal.ofRat (1 / 4) * cPi) = 1 / cSqrt (CReal.ofRat 2) ∧
    cSin (CReal.ofRat (1 / 4) * cPi) = 1 / cSqrt (CReal.ofRat 2) := by
  let β := CReal.ofRat (1 / 4) * cPi
  have hβ0 : (0 : CReal) < β :=
    cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 4)).mpr (r_qpos 1 4 rfl rfl)) hT.cPi_pos
  have hcPos :=
    caRoot_cos_pos_of_pos_lt_half_pi hT hβ0 (cr_rat_pi_lt hT (r_qlt 1 4 1 2 rfl rfl rfl))
  have hsPos :=
    hT.cSin_pos_of_pos_lt_pi β hβ0 (cr_rat_pi_lt_pi hT (r_qlt_one 1 4 rfl rfl))
  have h2 := (hT.cSin_cCos_add β β).2
  have h2β : β + β = CReal.ofRat (1 / 2) * cPi := by
    dsimp only [β]
    rw [← CReal.add_mul, ← CReal.ofRat_add, r_qadd 1 4 1 4 1 2 rfl rfl rfl rfl]
  rw [h2β, hT.cSin_cCos_half_pi.2] at h2
  have hcsEq : cCos β * cCos β = cSin β * cSin β := CReal.sub_eq_zero_iff.mp h2.symm
  have hpy := hT.cSin_sq_add_cCos_sq β
  have hsqS : cSin β * cSin β = CReal.ofRat (1 / 2) := by
    rw [hcsEq, ← cr_two_mul] at hpy
    have hm := congrArg (CReal.ofRat (1 / 2) * ·) hpy
    rwa [← CReal.mul_assoc, cr_half_mul_two, CReal.one_mul, CReal.mul_one] at hm
  have hs2 := cSqrt_mul_self ((CReal.ofRat_le_iff 0 2).mpr (by decide))
  have hs2Pos : (0 : CReal) < cSqrt (CReal.ofRat 2) := cr_sqrt_pos (by decide)
  have hrnn : 0 ≤ 1 / cSqrt (CReal.ofRat 2) := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]; exact (cr_inv_pos hs2Pos).1
  have hsqR : (1 / cSqrt (CReal.ofRat 2)) * (1 / cSqrt (CReal.ofRat 2)) = CReal.ofRat (1 / 2) := by
    rw [cr_div_sq hs2Pos.2.symm, CReal.one_mul, hs2, ← CReal.ofRat_one, ← CReal.ofRat_div]
  exact ⟨CReal.eq_of_sq_eq hcPos.1 hrnn (hcsEq.trans (hsqS.trans hsqR.symm)),
    CReal.eq_of_sq_eq hsPos.1 hrnn (hsqS.trans hsqR.symm)⟩

private theorem caRoot_cos_sin_sixth_pi (hT : CaTransLaws) :
    cCos (CReal.ofRat (1 / 6) * cPi) = cSqrt (CReal.ofRat 3) / CReal.ofRat 2 ∧
    cSin (CReal.ofRat (1 / 6) * cPi) = CReal.ofRat (1 / 2) := by
  have h3 := caRoot_cos_sin_third_pi hT
  have h16 : (1 / 2 : Rat) + -(1 / 3 : Rat) = 1 / 6 :=
    (r_sub_from_add (r_qadd 1 6 1 3 1 2 rfl rfl rfl rfl)).symm
  have hsub : CReal.ofRat (1 / 6) * cPi =
      CReal.ofRat (1 / 2) * cPi + (-(CReal.ofRat (1 / 3) * cPi)) := by
    rw [← CReal.neg_mul, ← CReal.add_mul, ← CReal.ofRat_neg, ← CReal.ofRat_add, h16]
  rw [hsub]
  have ha := hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (-(CReal.ofRat (1 / 3) * cPi))
  rw [hT.cSin_neg, hT.cCos_neg, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2, h3.1, h3.2] at ha
  refine ⟨?_, ?_⟩
  · rw [ha.2, CReal.zero_mul, CReal.one_mul, CReal.zero_sub, CReal.neg_neg]
  · rw [ha.1, CReal.one_mul, CReal.zero_mul, CReal.add_zero]

private theorem caRoot_exact_q36 (hT : CaTransLaws) {p q : Nat}
    (hq : q = 3 ∨ q = 6) (hp : p < q) (hgcd : Nat.gcd p q = 1) :
    let p6 := if q = 3 then 2 * p else p
    let reS : Int := if p6 = 1 ∨ p6 = 5 then 1 else -1
    let imS : Int := if p6 = 1 ∨ p6 = 2 then 1 else -1
    caComplexDiv
      (CComplex.cAdd
        (CComplex.cMul (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (0, 1))
          (CReal.ofRat (imS : Rat), 0))
        (CReal.ofRat (reS : Rat), 0))
      (CReal.ofRat 2, 0) =
    caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi) := by
  intro p6 reS imS
  rw [cc_q36_lhs]
  have hQ := caRoot_quadrant_div hT (caRoot_cos_sin_third_pi hT)
    cr_half_mul_two (cr_div_mul_cancel cr_two_ne_zero) cr_two_ne_zero
  have hp6 : (q = 3 ∧ p = 1) ∨ (q = 3 ∧ p = 2) ∨ (q = 6 ∧ p = 1) ∨ (q = 6 ∧ p = 5) := by
    rcases hq with rfl | rfl
    · rcases nat_fin_gcd (fun k => k = 1 ∨ k = 2) (by decide) hp hgcd with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases nat_fin_gcd (fun k => k = 1 ∨ k = 5) (by decide) hp hgcd with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  rcases hp6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show reS = -1 by decide, show imS = 1 by decide, cr_ofRat_neg_one,
      show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one, CReal.mul_one]
    exact hQ.2.1 _ ((r_two_div_eq 1 3 2 3 rfl rfl rfl).trans (r_q_one_sub 2 3 1 3 rfl rfl rfl))
  · rw [show reS = -1 by decide, show imS = -1 by decide, cr_ofRat_neg_one,
      CReal.mul_neg, CReal.mul_one]
    exact hQ.2.2.1 _ ((r_two_div_eq 2 3 4 3 rfl rfl rfl).trans (r_q_one_add 4 3 1 3 rfl rfl rfl))
  · rw [show reS = 1 by decide, show imS = 1 by decide, show ((1 : Int) : Rat) = 1 from rfl,
      CReal.ofRat_one, CReal.mul_one]
    exact hQ.1 _ (r_two_div_eq 1 6 1 3 rfl rfl rfl)
  · rw [show reS = 1 by decide, show imS = -1 by decide, cr_ofRat_neg_one,
      show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one, CReal.mul_neg, CReal.mul_one]
    exact hQ.2.2.2 _ ((r_two_div_eq 5 6 5 3 rfl rfl rfl).trans (r_q_two_sub 5 3 1 3 rfl rfl rfl))

private theorem caRoot_exact_q8 (hT : CaTransLaws) {p : Nat}
    (hp : p < 8) (hgcd : Nat.gcd p 8 = 1) :
    let reS : Int := if p = 1 ∨ p = 7 then 1 else -1
    let imS : Int := if p = 1 ∨ p = 3 then 1 else -1
    caComplexDiv
      (CComplex.cAdd (CComplex.cMul (0, 1) (CReal.ofRat (imS : Rat), 0))
        (CReal.ofRat (reS : Rat), 0))
      (cSqrt (CReal.ofRat 2), 0) =
    caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (8 : Rat)) * cPi) := by
  intro reS imS
  rw [cc_q8_lhs]
  have hs2Ne : cSqrt (CReal.ofRat 2) ≠ 0 := (cr_sqrt_pos (by decide)).2.symm
  have hQ := caRoot_quadrant_div hT (caRoot_cos_sin_quarter_pi hT)
    (cr_div_mul_cancel hs2Ne) (cr_div_mul_cancel hs2Ne) hs2Ne
  have hp8 := nat_fin_gcd (fun k => k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) (by decide) hp hgcd
  rcases hp8 with rfl | rfl | rfl | rfl
  · rw [show reS = 1 by decide, show imS = 1 by decide, show ((1 : Int) : Rat) = 1 from rfl,
      CReal.ofRat_one]
    exact hQ.1 _ (r_two_div_nat 1 8 1 4 rfl rfl rfl)
  · rw [show reS = -1 by decide, show imS = 1 by decide, cr_ofRat_neg_one,
      show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one]
    exact hQ.2.1 _ ((r_two_div_nat 3 8 3 4 rfl rfl rfl).trans (r_q_one_sub 3 4 1 4 rfl rfl rfl))
  · rw [show reS = -1 by decide, show imS = -1 by decide, cr_ofRat_neg_one]
    exact hQ.2.2.1 _ ((r_two_div_nat 5 8 5 4 rfl rfl rfl).trans (r_q_one_add 5 4 1 4 rfl rfl rfl))
  · rw [show reS = 1 by decide, show imS = -1 by decide, cr_ofRat_neg_one,
      show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one]
    exact hQ.2.2.2 _ ((r_two_div_nat 7 8 7 4 rfl rfl rfl).trans (r_q_two_sub 7 4 1 4 rfl rfl rfl))

private theorem caRoot_exact_q12 (hT : CaTransLaws) {p : Nat}
    (hp : p < 12) (hgcd : Nat.gcd p 12 = 1) :
    let reS : Int := if p = 1 ∨ p = 11 then 1 else -1
    let imS : Int := if p = 1 ∨ p = 5 then 1 else -1
    caComplexDiv
      (CComplex.cAdd
        (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (CReal.ofRat (reS : Rat), 0))
        (CComplex.cMul (0, 1) (CReal.ofRat (imS : Rat), 0)))
      (CReal.ofRat 2, 0) =
    caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (12 : Rat)) * cPi) := by
  intro reS imS
  rw [cc_q12_lhs]
  have hQ := caRoot_quadrant_div hT (caRoot_cos_sin_sixth_pi hT)
    (cr_div_mul_cancel cr_two_ne_zero) cr_half_mul_two cr_two_ne_zero
  have hp12 := nat_fin_gcd (fun k => k = 1 ∨ k = 5 ∨ k = 7 ∨ k = 11) (by decide) hp hgcd
  rcases hp12 with rfl | rfl | rfl | rfl
  · rw [show reS = 1 by decide, show imS = 1 by decide, show ((1 : Int) : Rat) = 1 from rfl,
      CReal.ofRat_one, CReal.mul_one]
    exact hQ.1 _ (r_two_div_nat 1 12 1 6 rfl rfl rfl)
  · rw [show reS = -1 by decide, show imS = 1 by decide, cr_ofRat_neg_one,
      show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one, CReal.mul_neg, CReal.mul_one]
    exact hQ.2.1 _ ((r_two_div_nat 5 12 5 6 rfl rfl rfl).trans (r_q_one_sub 5 6 1 6 rfl rfl rfl))
  · rw [show reS = -1 by decide, show imS = -1 by decide, cr_ofRat_neg_one,
      CReal.mul_neg, CReal.mul_one]
    exact hQ.2.2.1 _ ((r_two_div_nat 7 12 7 6 rfl rfl rfl).trans (r_q_one_add 7 6 1 6 rfl rfl rfl))
  · rw [show reS = 1 by decide, show imS = -1 by decide, cr_ofRat_neg_one,
      show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one, CReal.mul_one]
    exact hQ.2.2.2 _
      ((r_two_div_nat 11 12 11 6 rfl rfl rfl).trans (r_q_two_sub 11 6 1 6 rfl rfl rfl))

private theorem rat_natCast_sub {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have h1 := congrArg (fun n : Nat => (n : Rat) - (b : Rat)) (Nat.sub_add_cancel h)
  rwa [Rat.natCast_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1

private theorem caRoot_sin_two_pi_frac_pos (hT : CaTransLaws) {x q : Nat}
    (hx0 : 0 < x) (h2x : 2 * x < q) :
    (0 : CReal) < cSin (CReal.ofRat (2 * (x : Rat) / (q : Rat)) * cPi) := by
  have hqPos : (0 : Rat) < (q : Rat) :=
    Rat.natCast_pos.mpr (Nat.lt_trans (Nat.mul_pos (by decide) hx0) h2x)
  have hpos : (0 : CReal) < CReal.ofRat (2 * (x : Rat) / (q : Rat)) * cPi := by
    refine cReal_mul_pos ((cReal_ofRat_lt_iff 0 _).mpr ?_) hT.cPi_pos
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr hx0)) (Rat.inv_pos.mpr hqPos)
  have hr1 : 2 * (x : Rat) / (q : Rat) < 1 := by
    have h1 : 2 * (x : Rat) < (q : Rat) := by
      have := Rat.natCast_lt_natCast.mpr h2x; rw [Rat.natCast_mul] at this; exact this
    have hm := Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr hqPos)
    rwa [← Rat.div_def, Rat.mul_inv_cancel (q : Rat) (Rat.ne_of_gt hqPos)] at hm
  exact hT.cSin_pos_of_pos_lt_pi _ hpos (cr_rat_pi_lt_pi hT hr1)

private theorem caRoot_sin_two_pi_frac_ne_zero (hT : CaTransLaws) {r q : Nat}
    (hr0 : 0 < r) (hrq : r < q) (h2r : 2 * r ≠ q) :
    cSin (CReal.ofRat (2 * (r : Rat) / (q : Rat)) * cPi) ≠ 0 := by
  have hqPos : (0 : Rat) < (q : Rat) := Rat.natCast_pos.mpr (Nat.lt_trans hr0 hrq)
  have hqNe : (q : Rat) ≠ 0 := Rat.ne_of_gt hqPos
  by_cases hlt : 2 * r < q
  · exact (caRoot_sin_two_pi_frac_pos hT hr0 hlt).2.symm
  · have hgt : q < 2 * r := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) h2r.symm
    let s := q - r
    have hs0 : 0 < s := Nat.sub_pos_of_lt hrq
    have h2s : 2 * s < q := by
      have h1 : 2 * s + 2 * r = q + q := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hrq), Nat.two_mul]
      exact Nat.lt_of_add_lt_add_right (h1.symm ▸ Nat.add_lt_add_left hgt q)
    have hsinS := caRoot_sin_two_pi_frac_pos hT hs0 h2s
    have hEqRat : 2 * (r : Rat) / (q : Rat) = 2 + -(2 * (s : Rat) / (q : Rat)) := by
      have hsRat : (s : Rat) = (q : Rat) - (r : Rat) := rat_natCast_sub (Nat.le_of_lt hrq)
      rw [hsRat, Rat.div_def, Rat.div_def, Rat.sub_eq_add_neg, Rat.mul_add, Rat.add_mul,
        Rat.neg_add, Rat.mul_neg, Rat.neg_mul, Rat.neg_neg, Rat.mul_assoc 2 (q : Rat),
        Rat.mul_inv_cancel (q : Rat) hqNe, Rat.mul_one, ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add]
    have hSinEq : cSin (CReal.ofRat (2 * (r : Rat) / (q : Rat)) * cPi) =
        -cSin (CReal.ofRat (2 * (s : Rat) / (q : Rat)) * cPi) := by
      have h := congrArg Prod.snd (caRoot_exp_two_sub hT (2 * (s : Rat) / (q : Rat)))
      rw [← hEqRat, caRoot_exp_pure_im hT] at h
      exact h
    rw [hSinEq]; intro h0
    have h1 := congrArg Neg.neg h0
    rw [CReal.neg_neg, CReal.neg_zero] at h1
    exact hsinS.2 h1.symm

theorem caRoot_prim_not_canon_quad (hT : CaTransLaws) {P : FmpzPoly} {p q : Nat}
    (hq5 : 5 ≤ q) (hpLt : p < q) (hgcd : Nat.gcd p q = 1)
    (hRoot : evalZPolyC P (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi)) =
      (0, 0)) :
    (P = [1, 0, 1] → False) ∧ (∀ d : Int, 0 < d → P = [-d, 0, 1] → False) := by
  let θ := CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi
  let z := caComplexExp (0, θ)
  have hzRe : z.1 = cCos θ := by dsimp only [z]; rw [caRoot_exp_pure_im hT]
  have hzIm : z.2 = cSin θ := by dsimp only [z]; rw [caRoot_exp_pure_im hT]
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq5
  have hpPos : 0 < p := Nat.pos_of_ne_zero fun hp0 => by
    subst hp0; rw [Nat.gcd_zero_left] at hgcd
    exact absurd (hgcd ▸ hq5) (by decide)
  have hdvd_of_gcd : ∀ c : Nat, q ∣ c * p → q ∣ c := fun c hd => by
    have h1 := Nat.gcd_mul_left c p q
    rw [hgcd, Nat.mul_one] at h1
    rw [← h1]; exact Nat.dvd_gcd hd (Nat.dvd_mul_left q c)
  have hqGt2 : ¬ q ≤ 2 := Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 5) hq5)
  have h2pNeQ : 2 * p ≠ q := fun h =>
    hqGt2 (Nat.le_of_dvd (by decide) (hdvd_of_gcd 2 ⟨1, (Nat.mul_one q).trans h.symm |>.symm⟩))
  have hSinNe : cSin θ ≠ 0 := caRoot_sin_two_pi_frac_ne_zero hT hpPos hpLt h2pNeQ
  have hCosNe : cCos θ ≠ 0 := by
    intro hCos0
    have hSin2 : cSin (θ + θ) = 0 := by
      rw [(hT.cSin_cCos_add θ θ).1, hCos0, CReal.mul_zero, CReal.zero_mul, CReal.add_zero]
    let r := (2 * p) % q
    have hqPos : (0 : Rat) < (q : Rat) := Rat.natCast_pos.mpr hq0
    have hqNe : (q : Rat) ≠ 0 := Rat.ne_of_gt hqPos
    have hrLt : r < q := Nat.mod_lt _ hq0
    have hrPos : 0 < r := Nat.pos_of_ne_zero fun hr0 =>
      hqGt2 (Nat.le_of_dvd (by decide) (hdvd_of_gcd 2 (Nat.dvd_of_mod_eq_zero hr0)))
    have h2rNeQ : 2 * r ≠ q := by
      intro h2r
      have hdvd : q ∣ 4 * p := by
        have hmod : q * ((2 * p) / q) + r = 2 * p := Nat.div_add_mod (2 * p) q
        exact ⟨2 * ((2 * p) / q) + 1, by
          calc 4 * p = 2 * (2 * p) := Nat.mul_assoc 2 2 p
            _ = 2 * (q * ((2 * p) / q) + r) := congrArg (2 * ·) hmod.symm
            _ = q * (2 * ((2 * p) / q) + 1) := by
              rw [Nat.mul_add 2, h2r, Nat.mul_add q, Nat.mul_one, ← Nat.mul_assoc,
                Nat.mul_comm 2 q, Nat.mul_assoc]⟩
      exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 4 < 5) hq5)
        (Nat.le_of_dvd (by decide) (hdvd_of_gcd 4 hdvd))
    have hSinR : cSin (CReal.ofRat (2 * (r : Rat) / (q : Rat)) * cPi) = 0 := by
      let k := (2 * p) / q
      have hkEq : 2 * p = q * k + r := (Nat.div_add_mod (2 * p) q).symm
      have hArg : θ + θ = CReal.ofRat (2 * (r : Rat) / (q : Rat)) * cPi +
          CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi) := by
        dsimp only [θ]
        rw [← CReal.add_mul, ← CReal.mul_assoc, ← CReal.ofRat_add, ← CReal.ofRat_mul,
          ← CReal.add_mul, ← CReal.ofRat_add]
        congr 1
        have hnat : 2 * (p : Rat) = (q : Rat) * (k : Rat) + (r : Rat) := by
          have h0 := congrArg (fun n : Nat => (n : Rat)) hkEq
          rw [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul] at h0
          simpa only [show ((2 : Nat) : Rat) = 2 from rfl] using h0
        rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, hnat, ← r_two_mul, Rat.mul_add, Rat.add_mul,
          Rat.mul_comm 2 ((q : Rat) * (k : Rat)), Rat.mul_assoc (q : Rat) (k : Rat) 2,
          Rat.mul_assoc (q : Rat) ((k : Rat) * 2), Rat.mul_comm ((k : Rat) * 2) (q : Rat)⁻¹,
          ← Rat.mul_assoc (q : Rat) (q : Rat)⁻¹, Rat.mul_inv_cancel (q : Rat) hqNe, Rat.one_mul,
          Rat.add_comm]
      have hExp := caRoot_exp_add_two_pi_int hT (k := (k : Int))
        (CReal.ofRat (2 * (r : Rat) / (q : Rat)) * cPi)
      have hIm := congrArg Prod.snd hExp
      simp only [Rat.intCast_natCast] at hIm
      rw [← hArg, caRoot_exp_pure_im hT, caRoot_exp_pure_im hT, hSin2] at hIm
      exact hIm.symm
    exact caRoot_sin_two_pi_frac_ne_zero hT hrPos hrLt h2rNeQ hSinR
  have hProdNe : cCos θ * cSin θ ≠ 0 := fun h0 =>
    (CReal.mul_eq_zero_iff.mp h0).elim hCosNe hSinNe
  have hQuad : ∀ c : Int, evalZPolyC [c, 0, 1] z = (0, 0) → False := fun c hR => by
    have hIm := (evalZPolyC_quad_im c z).symm.trans (congrArg Prod.snd hR)
    rw [hzRe, hzIm, CReal.mul_comm (cSin θ) (cCos θ), ← cr_two_mul] at hIm
    exact hProdNe ((CReal.mul_eq_zero_iff.mp hIm).resolve_left cr_two_ne_zero)
  exact ⟨fun h => hQuad 1 (h ▸ hRoot), fun d _ h => hQuad (-d) (h ▸ hRoot)⟩

theorem caRoot_cyc_not_canon_quad (hT : CaTransLaws) {P : FmpzPoly} {q : Nat}
    (hq5 : 5 ≤ q)
    (h1Root : evalZPolyC P (caComplexExp (0, CReal.ofRat (2 * (1 : Rat) / (q : Rat)) * cPi)) =
      (0, 0)) :
    (P = [1, 0, 1] → False) ∧ (∀ d : Int, 0 < d → P = [-d, 0, 1] → False) :=
  caRoot_prim_not_canon_quad hT hq5 (Nat.lt_of_lt_of_le (by decide) hq5) (Nat.gcd_one_left q) h1Root

/-! ## 2. Sub-branch WP Helpers for `ca_root_of_unity` -/

theorem caRoot_q36_wp (Γ : Env) (hT : CaTransLaws)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hAddSi : Γ.Has "ca_add_si" caAddSiFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic s t : BitVec 64} {st : PoolState} {ar ar1 : ArenaState}
    {cs : CaCtxState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {p q : Nat} {reW imW : BitVec 32}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hq : q = 3 ∨ q = 6) (hp : p < q) (hgcd : Nat.gcd p q = 1)
    (hRe : (BitVec.signExtend 64 reW).toInt =
      if (if q = 3 then 2 * p else p) = 1 ∨ (if q = 3 then 2 * p else p) = 5 then 1 else -1)
    (hIm : (BitVec.signExtend 64 imW).toInt =
      if (if q = 3 then 2 * p else p) = 1 ∨ (if q = 3 then 2 * p else p) = 2 then 1 else -1)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆
            CaFullSlot s ⋆ CaFullSlot t ⋆ R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    let reS := BitVec.signExtend 64 reW
    let imS := BitVec.signExtend 64 imW
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
         (Arg.var ctx, Arg.var t, Arg.var (BitVec.signExtend 64 (3#32)), ()) fun r1 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
       .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt"
            (Arg.var ctx, Arg.var s, Arg.var t, ()) fun r2 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
          .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64]) (bs := [i64]) "ca_i"
               (Arg.var ctx, Arg.var ic, ()) fun r3 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
             .jnz (Arg.var b3.1) (.ret (Arg.imm 0, ()))
               (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                  (Arg.var ctx, Arg.var s, Arg.var s, Arg.var ic, ()) fun r4 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var r4.1, Arg.imm 0, ()) }
                    fun b4 =>
                .jnz (Arg.var b4.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
                     (Arg.var ctx, Arg.var s, Arg.var s, Arg.var imS, ()) fun r5 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var r5.1, Arg.imm 0, ()) }
                       fun b5 =>
                   .jnz (Arg.var b5.1) (.ret (Arg.imm 0, ()))
                     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add_si"
                        (Arg.var ctx, Arg.var s, Arg.var s, Arg.var reS, ()) fun r6 =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args := (Arg.var r6.1, Arg.imm 0, ()) }
                          fun b6 =>
                      .jnz (Arg.var b6.1) (.ret (Arg.imm 0, ()))
                        (.let_ { code := .sext 32 64, args := (Arg.imm (2#32), ()) } fun p2 =>
                         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                           (Arg.var ctx, Arg.var resPtr, Arg.var s, Arg.var p2.1, ()) fun r7 =>
                         .ret (Arg.var r7.1, ())))))))) m0 := by
  intro reS imS
  refine wp_ca_sqrt3_init hSetSi hSqrt hst har1 hExt1 hm0 hFail
    fun st1 st2 ar3 cs2 sE m2 hStep12 hwfS hscS1 hDenS hm2 => ?_
  have hcs2Wf : cs2.Wf L := (caCtxFullAt_unpack (sep_assoc_mem hm2)).1
  refine wp_ca_i_chk hI hStep12 (sep_rot_13 hm2) hFail
    fun st3 ar4 cs3 icE m3 hStep13 hStep3 hwfI hscI hDenI hm3 => ?_
  have hm3S := sep_mono_rot12 (fun _ h => CaFullAt.mono hStep3.2.1 h) hm3
  have hwfS3 := caElemWf_mono_ctx hStep3.2.2.2.2.1 hwfS
  have hscS3 : caFieldScale cs3 (caElemFieldIdx sE) = 1 := by
    rw [caFieldScale_elem_mono hcs2Wf hStep3.2.2.2.2.1 hwfS]; exact hscS1
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st3, ar4, cs3, sE, icE, _, hStep13.1, hStep13.2.2.1, hwfS3, hwfI,
    sep_ctx_bin_self hm3S, fun rc4 st4 ar5 cs4 s4 m4 _ hStep4 => ?_⟩
  have hStep14 := CaStep.trans hStep13 hStep4
  refine ⟨fun _ hwf4 hsc4 hDen4 _ _ hm4 => wp_chk_rc1 ?_,
    fun _ hm4 => wp_chk_rc0 (hFail st4 ar5 cs4 _ m4 hStep14 (sep_to_fail2 hm4))⟩
  have hDen4' := hDen4 _ _ (caDen_mono_ctx hcs2Wf hStep3.2.2.2.2.1 hDenS) hDenI
  have hs3Ne : cSqrt (CReal.ofRat 3) ≠ 0 := (cr_sqrt_pos (by decide)).2.symm
  have hNz4 : CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (0, 1) ≠ (0, 0) := fun h0 => by
    have h1 := congrArg Prod.snd h0
    dsimp only [CComplex.cMul] at h1
    rw [CReal.mul_one, CReal.zero_mul, CReal.add_zero] at h1
    exact hs3Ne h1
  refine wp_ca_scalar_self_chk hMulSi hStep14 hwf4 (hsc4 hscS3 hscI) hDen4' hNz4
    (sep_group_mid hm4) hFail fun st5 ar6 cs5 s5 m5 hStep15 _ hwf5 hsc5 hDen5 hm5 => ?_
  have hNz5 : CComplex.cMul (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (0, 1))
      (CReal.ofRat (imS.toInt : Rat), 0) ≠ (0, 0) := fun h0 => by
    have h1 := congrArg Prod.snd h0
    dsimp only [CComplex.cMul] at h1
    simp only [CReal.mul_zero, CReal.mul_one, CReal.add_zero, CReal.zero_add] at h1
    exact (CReal.mul_eq_zero_iff.mp h1).elim hs3Ne (cc_pm1_ne_zero (hIm ▸ cc_ite_pm1 _))
  refine wp_ca_scalar_self_chk hAddSi hStep15 hwf5 hsc5 hDen5 hNz5 hm5 hFail
    fun st6 ar7 cs6 s6 m6 hStep16 _ hwf6 hsc6 hDen6 hm6 => ?_
  refine wp_ca_div_si2_ret hDivSi hStep16 hwf6 hsc6 hDen6 ?_ hm6 hFail hSucc
  rw [hRe, hIm]; exact caRoot_exact_q36 hT hq hp hgcd

theorem caRoot_q8_wp (Γ : Env) (hT : CaTransLaws)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hAddSi : Γ.Has "ca_add_si" caAddSiFullSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic s t : BitVec 64} {st : PoolState} {ar ar1 : ArenaState}
    {cs : CaCtxState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {p : Nat} {reW imW : BitVec 32}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hp : p < 8) (hgcd : Nat.gcd p 8 = 1)
    (hRe : (BitVec.signExtend 64 reW).toInt = if p = 1 ∨ p = 7 then 1 else -1)
    (hIm : (BitVec.signExtend 64 imW).toInt = if p = 1 ∨ p = 3 then 1 else -1)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆
            CaFullSlot s ⋆ CaFullSlot t ⋆ R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (8 : Rat)) * cPi)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    let reS := BitVec.signExtend 64 reW
    let imS := BitVec.signExtend 64 imW
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_i" (Arg.var ctx, Arg.var ic, ()) fun r1 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
       .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
            (Arg.var ctx, Arg.var ic, Arg.var ic, Arg.var imS, ()) fun r2 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
          .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add_si"
               (Arg.var ctx, Arg.var ic, Arg.var ic, Arg.var reS, ()) fun r3 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
             .jnz (Arg.var b3.1) (.ret (Arg.imm 0, ()))
               (.let_ { code := .sext 32 64, args := (Arg.imm (2#32), ()) } fun p2 =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
                  (Arg.var ctx, Arg.var t, Arg.var p2.1, ()) fun r4 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var r4.1, Arg.imm 0, ()) }
                    fun b4 =>
                .jnz (Arg.var b4.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt"
                     (Arg.var ctx, Arg.var s, Arg.var t, ()) fun r5 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var r5.1, Arg.imm 0, ()) }
                       fun b5 =>
                   .jnz (Arg.var b5.1) (.ret (Arg.imm 0, ()))
                     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
                        (Arg.var ctx, Arg.var resPtr, Arg.var ic, Arg.var s, ()) fun r6 =>
                      .ret (Arg.var r6.1, ()))))))) m0 := by
  intro reS imS
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  refine wp_ca_i_chk hI hStep01 (sep_init_ic hm0) hFail
    fun st1 ar2 cs1 ic1 m1 hStep02 _ hwf1 hsc1 hDen1 hm1 => ?_
  have hNz1 : ((0 : CReal), (1 : CReal)) ≠ (0, 0) := fun h =>
    CReal.one_ne_zero (congrArg Prod.snd h)
  refine wp_ca_scalar_self_chk hMulSi hStep02 hwf1 hsc1 hDen1 hNz1 hm1 hFail
    fun st2 ar3 cs2 ic2 m2 hStep03 _ hwf2 hsc2 hDen2 hm2 => ?_
  have hNz2 : CComplex.cMul (0, 1) (CReal.ofRat (imS.toInt : Rat), 0) ≠ (0, 0) := fun h0 => by
    have h1 := congrArg Prod.snd h0
    dsimp only [CComplex.cMul] at h1
    rw [CReal.zero_mul, CReal.one_mul, CReal.zero_add] at h1
    exact cc_pm1_ne_zero (hIm ▸ cc_ite_pm1 _) h1
  refine wp_ca_scalar_self_chk hAddSi hStep03 hwf2 hsc2 hDen2 hNz2 hm2 hFail
    fun st3 ar4 cs3 ic3 m3 hStep04 _ hwf3 hsc3 hDen3 hm3 => ?_
  have hcs3Wf : cs3.Wf L := (caCtxFullAt_unpack (sep_assoc_mem hm3)).1
  have hm3' : (CaCtxFullAt L ctx st3 ar4 cs3 ⋆ CaFullSlot t ⋆
      ((CaFullSlot s ⋆ CaFullAt st3 ic ic3) ⋆ (CaFullSlot resPtr ⋆ R))) m3 := by
    have h := sep_rot_13 hm3; rw [sep_comm (CaFullAt st3 ic ic3)] at h; exact h
  refine wp_ca_set_si_chk hSetSi hStep04
    (by decide : ((BitVec.signExtend 64 (2#32)).toInt : Rat) = 2)
    hm3' hFail fun st4 ar5 m4 hStep05 hExt4 hm4 => ?_
  refine wp_ca_sqrt_rat_chk hSqrt hStep05 (by decide) (sep_rot_12 hm4) hFail
    fun st5 ar6 cs5 sE m5 hStep06 hStep5 hwfS hscS1 hDenS hm5 => ?_
  have hm5Ic := sep_q8_div_pre
    (fun _ h => CaFullAt.mono (PoolState.Extends.trans hExt4 hStep5.2.1) h) hm5
  have hDivPre := caFullSlot_readable_to_binPre_ctx hm5Ic
    (fun _ hR => Or.inl (caFullAt_to_caReads hR))
    (fun _ hR => Or.inl (caFullAt_to_caReads (sep_comm_l_mem hR)))
  have hwfIc5 := caElemWf_mono_ctx hStep5.2.2.2.2.1 hwf3
  have hscIc5 : caFieldScale cs5 (caElemFieldIdx ic3) = 1 := by
    rw [caFieldScale_elem_mono hcs3Wf hStep5.2.2.2.2.1 hwf3]; exact hsc3
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st5, ar6, cs5, ic3, sE, _, hStep06.1, hStep06.2.2.1, hwfIc5, hwfS, hDivPre,
    fun rc6 st6 ar7 cs6 xr m6 _ hStep6 => ?_⟩
  have hStep07 := CaStep.trans hStep06 hStep6
  dsimp only; refine ⟨fun h16 hwfR hscR _ hDenR _ _ hm6 => ?_, fun h06 hm6 => ?_⟩
  · subst h16
    have hs2Ne : (cSqrt (CReal.ofRat 2), (0 : CReal)) ≠ (0, 0) := fun h =>
      (cr_sqrt_pos (by decide)).2.symm (congrArg Prod.fst h)
    have hEq := hDenR _ _ (caDen_mono_ctx hcs3Wf hStep5.2.2.2.2.1 hDen3) hDenS hs2Ne
    rw [hRe, hIm] at hEq
    exact hSucc st6 ar7 cs6 xr (CaFullAt st5 ic ic3 ⋆ CaFullAt st5 s sE ⋆ CaFullAt st4 t (.rat 2))
      m6 hStep07 hwfR (hscR hscIc5 hscS1)
      (hEq.trans (congrArg some (caRoot_exact_q8 hT hp hgcd))) (sep_from_div hm6)
  · subst h06
    exact hFail st6 ar7 cs6 (CaFullAt st5 ic ic3 ⋆ CaFullAt st5 s sE ⋆ CaFullAt st4 t (.rat 2)) m6
      hStep07 (sep_from_div hm6)

theorem caRoot_q12_wp (Γ : Env) (hT : CaTransLaws)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic s t : BitVec 64} {st : PoolState} {ar ar1 : ArenaState}
    {cs : CaCtxState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {p : Nat} {reW imW : BitVec 32}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hp : p < 12) (hgcd : Nat.gcd p 12 = 1)
    (hRe : (BitVec.signExtend 64 reW).toInt = if p = 1 ∨ p = 11 then 1 else -1)
    (hIm : (BitVec.signExtend 64 imW).toInt = if p = 1 ∨ p = 5 then 1 else -1)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆
            CaFullSlot s ⋆ CaFullSlot t ⋆ R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr =
        some (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (12 : Rat)) * cPi)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    let reS := BitVec.signExtend 64 reW
    let imS := BitVec.signExtend 64 imW
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
         (Arg.var ctx, Arg.var t, Arg.var (BitVec.signExtend 64 (3#32)), ()) fun r1 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
       .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt"
            (Arg.var ctx, Arg.var s, Arg.var t, ()) fun r2 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
          .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
               (Arg.var ctx, Arg.var s, Arg.var s, Arg.var reS, ()) fun r3 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
             .jnz (Arg.var b3.1) (.ret (Arg.imm 0, ()))
               (.call (as := [i64, i64]) (bs := [i64]) "ca_i"
                  (Arg.var ctx, Arg.var ic, ()) fun r4 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var r4.1, Arg.imm 0, ()) }
                    fun b4 =>
                .jnz (Arg.var b4.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
                     (Arg.var ctx, Arg.var ic, Arg.var ic, Arg.var imS, ()) fun r5 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var r5.1, Arg.imm 0, ()) }
                       fun b5 =>
                   .jnz (Arg.var b5.1) (.ret (Arg.imm 0, ()))
                     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
                        (Arg.var ctx, Arg.var s, Arg.var s, Arg.var ic, ()) fun r6 =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args := (Arg.var r6.1, Arg.imm 0, ()) }
                          fun b6 =>
                      .jnz (Arg.var b6.1) (.ret (Arg.imm 0, ()))
                        (.let_ { code := .sext 32 64, args := (Arg.imm (2#32), ()) } fun p2 =>
                         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                           (Arg.var ctx, Arg.var resPtr, Arg.var s, Arg.var p2.1, ()) fun r7 =>
                         .ret (Arg.var r7.1, ())))))))) m0 := by
  intro reS imS
  refine wp_ca_sqrt3_init hSetSi hSqrt hst har1 hExt1 hm0 hFail
    fun st1 st2 ar3 cs2 s2 m2 hStep12 hwf2 hsc2 hDen2 hm2 => ?_
  have hNz2 : (cSqrt (CReal.ofRat 3), (0 : CReal)) ≠ (0, 0) := fun h =>
    (cr_sqrt_pos (by decide)).2.symm (congrArg Prod.fst h)
  refine wp_ca_scalar_self_chk hMulSi hStep12 hwf2 hsc2 hDen2 hNz2 hm2 hFail
    fun st3 ar4 cs3 s3 m3 hStep13 _ hwf3 hsc3 hDen3 hm3 => ?_
  have hcs3Wf : cs3.Wf L := (caCtxFullAt_unpack (sep_assoc_mem hm3)).1
  refine wp_ca_i_chk hI hStep13 (sep_rot_13 hm3) hFail
    fun st4 ar5 cs4 ic4 m4 hStep14 hStep4 hwf4 hsc4 hDen4 hm4 => ?_
  have hNz4 : ((0 : CReal), (1 : CReal)) ≠ (0, 0) := fun h =>
    CReal.one_ne_zero (congrArg Prod.snd h)
  refine wp_ca_scalar_self_chk hMulSi hStep14 hwf4 hsc4 hDen4 hNz4 hm4 hFail
    fun st5 ar6 cs5 ic5 m5 hStep15 hStep5 hwf5 hsc5 hDen5 hm5 => ?_
  have hcs35 := CaCtxState.Extends.trans hStep4.2.2.2.2.1 hStep5.2.2.2.2.1
  have hm5S := sep_mono_rot12
    (fun _ h => CaFullAt.mono (PoolState.Extends.trans hStep4.2.1 hStep5.2.1) h) hm5
  have hwfS5 := caElemWf_mono_ctx hcs35 hwf3
  have hscS5 : caFieldScale cs5 (caElemFieldIdx s3) = 1 := by
    rw [caFieldScale_elem_mono hcs3Wf hcs35 hwf3]; exact hsc3
  refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st5, ar6, cs5, s3, ic5, _, hStep15.1, hStep15.2.2.1, hwfS5, hwf5,
    sep_ctx_bin_self hm5S, fun rc6 st6 ar7 cs6 s6 m6 _ hStep6 => ?_⟩
  have hStep16 := CaStep.trans hStep15 hStep6
  refine ⟨fun _ hwf6 hsc6 hDen6 _ hm6 => wp_chk_rc1 ?_,
    fun _ hm6 => wp_chk_rc0 (hFail st6 ar7 cs6 _ m6 hStep16 (sep_to_fail2 hm6))⟩
  have hDen6' := hDen6 _ _ (caDen_mono_ctx hcs3Wf hcs35 hDen3) hDen5 trivial
  refine wp_ca_div_si2_ret hDivSi hStep16 hwf6 (hsc6 hscS5 hsc5) hDen6' ?_
    (sep_group_mid hm6) hFail hSucc
  rw [hRe, hIm]; exact caRoot_exact_q12 hT hp hgcd

end

end LeanQbe.T.Examples.Flint.Proofs
