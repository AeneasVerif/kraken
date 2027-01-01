/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge

/-!
# NIST P-256 Affine Group Operations & Basic Algebraic Laws (`P256.Ecdh1Bio.P256GroupBase`)

Zero-Kraken-TCB foundation for the affine elliptic curve group `(AffPt, affAdd, affNeg, .inf)`
on NIST P-256 (`y² = x³ - 3x + b` mod `p256`):
- Prime-field congruence toolkit (`FpCong`, cancellation, squares, `fpInv_mul_cong`).
- Affine operations `affNeg`, `affAdd`, `affScalarMul`, and `jacToAffPt`.
- Unified secant/tangent slope predicate `SlopeAdd`, closure (`affAdd_onCurve`),
  commutativity (`affAdd_comm`), inverse cancellation (`affAdd_neg_cancel_left`),
  negation homomorphism (`affNeg_affAdd`), and the 5 associativity polynomial identities.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Prime-Field Congruence Toolkit (`FpCong`) -/

abbrev FpCong (a b : Int) : Prop := a % (p256 : Int) = b % (p256 : Int)

theorem fpCong_refl (a : Int) : FpCong a a := rfl
theorem fpCong_symm {a b : Int} (h : FpCong a b) : FpCong b a := h.symm
theorem fpCong_trans {a b c : Int} (h1 : FpCong a b) (h2 : FpCong b c) :
    FpCong a c := h1.trans h2

theorem fpCong_add {a b c d : Int} (h1 : FpCong a c) (h2 : FpCong b d) :
    FpCong (a + b) (c + d) := by
  unfold FpCong at *; rw [Int.add_emod, h1, h2, ← Int.add_emod]

theorem fpCong_sub {a b c d : Int} (h1 : FpCong a c) (h2 : FpCong b d) :
    FpCong (a - b) (c - d) := by
  unfold FpCong at *; rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

theorem fpCong_mul {a b c d : Int} (h1 : FpCong a c) (h2 : FpCong b d) :
    FpCong (a * b) (c * d) := by
  unfold FpCong at *; rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

theorem fpCong_neg {a b : Int} (h : FpCong a b) : FpCong (-a) (-b) := by
  simpa using fpCong_sub (fpCong_refl 0) h

theorem fpCong_zero_iff {a b : Int} : FpCong (a - b) 0 ↔ FpCong a b := by
  constructor
  · intro h
    have hd : (p256 : Int) ∣ a - b := Int.dvd_of_emod_eq_zero h
    rcases hd with ⟨k, hk⟩
    have ha : a = b + (p256 : Int) * k := by omega
    unfold FpCong; rw [ha, Int.add_mul_emod_self_left]
  · intro h
    unfold FpCong at *; rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]

theorem fpCong_nat_eq {a b : Nat} (ha : a < p256) (hb : b < p256)
    (h : FpCong (a : Int) (b : Int)) : a = b := by
  unfold FpCong at h
  have h1 : (a % p256 : Nat) = b % p256 := by
    have : ((a % p256 : Nat) : Int) = ((b % p256 : Nat) : Int) := by
      simpa [Int.natCast_emod] using h
    exact Int.ofNat.inj this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1

private theorem prime_dvd_mul_of_dvd {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

theorem fpCong_mul_zero_iff {a b : Int} (h : FpCong (a * b) 0) :
    FpCong a 0 ∨ FpCong b 0 := by
  have hd : (p256 : Int) ∣ a * b := Int.dvd_of_emod_eq_zero h
  have hdN : p256 ∣ a.natAbs * b.natAbs := by
    rcases hd with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  rcases prime_dvd_mul_of_dvd p256_isPrime hdN with hda | hdb
  · exact Or.inl (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr hda))
  · exact Or.inr (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr hdb))

theorem fpCong_cancel_left {c a b : Int} (hc : ¬ FpCong c 0) (h : FpCong (c * a) (c * b)) :
    FpCong a b := by
  have hz : FpCong (c * (a - b)) 0 := by
    rw [Int.mul_sub]
    exact fpCong_zero_iff.mpr h
  exact fpCong_zero_iff.mp ((fpCong_mul_zero_iff hz).resolve_left hc)

theorem fpCong_sq_eq {a b : Int} (h : FpCong (a * a) (b * b)) :
    FpCong a b ∨ FpCong a (-b) := by
  have hz : FpCong ((a - b) * (a + b)) 0 := by
    have heq : (a - b) * (a + b) = a * a - b * b := by grind
    rw [heq]
    exact fpCong_zero_iff.mpr h
  rcases fpCong_mul_zero_iff hz with h1 | h2
  · exact Or.inl (fpCong_zero_iff.mp h1)
  · exact Or.inr (fpCong_zero_iff.mp (by simpa [show a - -b = a + b by omega] using h2))

theorem fpInv_mul_cong {a : Nat} (ha : a % p256 ≠ 0) :
    FpCong ((a : Int) * (fpInv a : Int)) 1 := by
  have hnd : ¬ p256 ∣ a := fun h => ha (Nat.mod_eq_zero_of_dvd h)
  have hflt := fermat_little p256_isPrime hnd
  have hp2 : (p256 - 2).succ = p256 - 1 := by decide
  have hm : (a * fpInv a) % p256 = 1 := by
    unfold fpInv
    rw [Nat.mul_mod_mod, Nat.mul_comm, ← Nat.pow_succ, hp2]
    exact hflt
  unfold FpCong
  have : ((a * fpInv a % p256 : Nat) : Int) = (1 : Int) % (p256 : Int) := by
    rw [hm]; decide
  simpa [Int.natCast_emod, Int.natCast_mul] using this

theorem fpCong_two_ne_zero : ¬ FpCong 2 0 := by decide

theorem fpSub_ne_zero_of_ne {a b : Nat} (ha : a < p256) (hb : b < p256) (hne : a ≠ b) :
    fpSub a b % p256 ≠ 0 := by
  intro h0
  have hc : FpCong ((a : Int) - b) 0 := by
    have h1 := fpSub_int_cast a b
    unfold FpCong
    rw [← h1, ← Int.natCast_emod, h0]; rfl
  exact hne (fpCong_nat_eq ha hb (fpCong_zero_iff.mp hc))

theorem fpAdd_two_ne_zero {y : Nat} (hy : y < p256) (hy0 : y ≠ 0) :
    fpAdd y y % p256 ≠ 0 := by
  intro h0
  have hc : FpCong (2 * (y : Int)) 0 := by
    have h1 := fpAdd_int_cast y y
    unfold FpCong
    rw [show 2 * (y : Int) = (y : Int) + y by omega, ← h1, ← Int.natCast_emod, h0]; rfl
  have hyc : FpCong (y : Int) 0 := (fpCong_mul_zero_iff hc).resolve_left fpCong_two_ne_zero
  exact hy0 (fpCong_nat_eq hy p256_pos hyc)

theorem fpOpp_lt (a : Nat) : fpOpp a < p256 := Nat.mod_lt _ p256_pos

theorem fpOpp_eq_zero_iff {a : Nat} (ha : a < p256) : fpOpp a = 0 ↔ a = 0 := by
  unfold fpOpp
  rw [Nat.mod_eq_of_lt ha]
  by_cases h0 : a = 0
  · subst h0; simp
  · have hlt : p256 - a < p256 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    constructor <;> intro h <;> omega

theorem fpOpp_fpOpp {a : Nat} (ha : a < p256) : fpOpp (fpOpp a) = a := by
  refine fpCong_nat_eq (fpOpp_lt _) ha ?_
  have h1 := fpOpp_int_cast (fpOpp a)
  have h3 : FpCong (-(fpOpp a : Int)) (-(-(a : Int))) := fpCong_neg (fpOpp_int_cast a)
  rw [Int.neg_neg] at h3
  exact fpCong_trans h1 h3

theorem fpOpp_eq_self_iff {a : Nat} (ha : a < p256) : fpOpp a = a ↔ a = 0 := by
  constructor
  · intro h
    have hc : FpCong (2 * (a : Int)) 0 := by
      have h1 := fpOpp_int_cast a
      rw [h] at h1
      have : FpCong ((a : Int) - -(a : Int)) 0 := fpCong_zero_iff.mpr h1
      simpa [show (a : Int) - -(a : Int) = 2 * (a : Int) by omega] using this
    exact fpCong_nat_eq ha p256_pos ((fpCong_mul_zero_iff hc).resolve_left fpCong_two_ne_zero)
  · intro h; subst h; unfold fpOpp; simp

private theorem curveRhs_aff_cong (x : Nat) :
    FpCong ((fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 : Nat) : Int)
      ((x : Int) * x * x - 3 * x + b256) := by
  have ha : FpCong (a256 : Int) (-3) := by decide
  have hX3 : FpCong ((fpMul (fpSqr x) x : Nat) : Int) ((x : Int) * x * x) := by
    unfold FpCong
    rw [fpMul_int_cast, Int.mul_emod, fpSqr_int_cast, ← Int.mul_emod]
  have haX : FpCong ((fpMul a256 x : Nat) : Int) (-(3 * (x : Int))) := by
    have h := fpCong_mul ha (fpCong_refl (x : Int))
    unfold FpCong at h ⊢
    rw [fpMul_int_cast, h]; congr 1
  have hs1 : FpCong ((fpAdd (fpMul (fpSqr x) x) (fpMul a256 x) : Nat) : Int)
      ((x : Int) * x * x - 3 * x) := by
    have h := fpCong_add hX3 haX
    unfold FpCong at h ⊢
    rw [fpAdd_int_cast, h]; congr 1
  have hs2 := fpCong_add hs1 (fpCong_refl (b256 : Int))
  unfold FpCong at hs2 ⊢
  rw [fpAdd_int_cast, hs2]

theorem affPt_onCurve_cong {x y : Nat} (h : (AffPt.pt x y).onCurve) :
    x < p256 ∧ y < p256 ∧
    FpCong ((y : Int) * y) ((x : Int) * x * x - 3 * x + b256) := by
  rcases h with ⟨hx, hy, heq⟩
  refine ⟨hx, hy, ?_⟩
  have h1 := congrArg (fun n : Nat => (n : Int) % (p256 : Int)) heq
  exact fpCong_trans (fpCong_symm (fpSqr_int_cast y)) (fpCong_trans h1 (curveRhs_aff_cong x))

theorem affPt_onCurve_of_cong {x y : Nat} (hx : x < p256) (hy : y < p256)
    (hc : FpCong ((y : Int) * y) ((x : Int) * x * x - 3 * x + b256)) :
    (AffPt.pt x y).onCurve :=
  ⟨hx, hy, fpCong_nat_eq (fpSqr_lt y) (fpAdd_lt _ _)
    (fpCong_trans (fpSqr_int_cast y) (fpCong_trans hc (fpCong_symm (curveRhs_aff_cong x))))⟩

/-! ## 2. Pure NIST P-256 Affine Group Operations -/

/-- Affine point negation on NIST P-256 (`-O = O`, `-(x, y) = (x, -y mod p256)`). -/
noncomputable def affNeg : AffPt → AffPt
  | .inf => .inf
  | .pt x y => .pt (x % p256) (fpOpp y)

/-- Affine chord-and-tangent point addition on NIST P-256 (`y² = x³ - 3x + b`). -/
noncomputable def affAdd : AffPt → AffPt → AffPt
  | .inf, Q => Q
  | P, .inf => P
  | .pt x1 y1, .pt x2 y2 =>
    if x1 = x2 then
      if y1 = y2 ∧ y1 ≠ 0 then
        let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
        let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
        let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
        .pt x3 y3
      else .inf
    else
      let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
      let x3 := fpSub (fpSub (fpSqr lam) x1) x2
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      .pt x3 y3

/-- Binary affine scalar multiplication `k • P` on NIST P-256. -/
noncomputable def affScalarMul (k : Nat) (P : AffPt) : AffPt :=
  if k = 0 then .inf
  else
    let half := affScalarMul (k / 2) P
    let dbl := affAdd half half
    if k % 2 = 1 then affAdd dbl P else dbl
termination_by k

/-- Canonical map from Jacobian `JacPt` to affine `AffPt`. -/
noncomputable def jacToAffPt (J : JacPt) : AffPt :=
  if J.Z % p256 = 0 then .inf
  else .pt (jacToAffPair J).1 (jacToAffPair J).2

/-! ## 3. Unified Slope Relation, Closure, Commutativity, & Inverse Laws -/

/-- Unified affine slope relation for `P1 + P2 = P3` (covering BOTH secant and tangent!). -/
structure SlopeAdd (x1 y1 x2 y2 x3 y3 lam : Int) : Prop where
  hline : FpCong ((x2 - x1) * lam) (y2 - y1)
  hslope : FpCong ((y2 + y1) * lam) (x2 * x2 + x1 * x2 + x1 * x1 - 3)
  hx3 : FpCong x3 (lam * lam - x1 - x2)
  hy3 : FpCong y3 (lam * (x1 - x3) - y1)

theorem affAdd_pt_eq_pt_iff {x1 y1 x2 y2 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve) :
    (affAdd (.pt x1 y1) (.pt x2 y2) = .inf ↔ x1 = x2 ∧ (y1 ≠ y2 ∨ y1 = 0)) ∧
    (∀ x3 y3, affAdd (.pt x1 y1) (.pt x2 y2) = .pt x3 y3 →
      x3 < p256 ∧ y3 < p256 ∧ ∃ lam : Int, SlopeAdd x1 y1 x2 y2 x3 y3 lam) := by
  obtain ⟨hx1, hy1, hc1⟩ := affPt_onCurve_cong h1
  obtain ⟨hx2, hy2, hc2⟩ := affPt_onCurve_cong h2
  constructor
  · unfold affAdd
    by_cases hx : x1 = x2
    · simp only [hx, ↓reduceIte]
      by_cases hy : y1 = y2 ∧ y1 ≠ 0
      · simp [hy]
      · simp only [hy, ↓reduceIte, true_and, true_iff]
        by_cases hye : y1 = y2
        · right; omega
        · left; exact hye
    · simp [hx]
  · intro x3 y3 heq
    unfold affAdd at heq
    by_cases hx : x1 = x2
    · simp only [hx, ↓reduceIte] at heq
      split at heq
      · rename_i hy
        cases heq
        let lamN := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
        refine ⟨fpSub_lt _ _, fpSub_lt _ _, (lamN : Int), ?_⟩
        have h2y_inv := fpInv_mul_cong (fpAdd_two_ne_zero hy1 hy.2)
        have hlam : FpCong ((2 * (y1 : Int)) * (lamN : Int)) (3 * (x1 : Int) * x1 - 3) := by
          have h2y : FpCong ((fpAdd y1 y1 : Nat) : Int) (2 * (y1 : Int)) := by
            unfold FpCong; rw [fpAdd_int_cast]; congr 1; omega
          have hnum : FpCong ((fpSub (fpMul 3 (fpSqr x1)) 3 : Nat) : Int)
              (3 * (x1 : Int) * x1 - 3) := by
            unfold FpCong
            rw [fpSub_int_cast, Int.sub_emod, fpMul_int_cast, Int.mul_emod, fpSqr_int_cast,
              ← Int.mul_emod, ← Int.sub_emod]
            congr 1; grind
          have hmul : FpCong ((fpAdd y1 y1 : Nat) * (lamN : Int))
              ((fpSub (fpMul 3 (fpSqr x1)) 3 : Nat) : Int) := by
            have hA : FpCong ((lamN : Int))
                (((fpSub (fpMul 3 (fpSqr x1)) 3 : Nat) : Int) * (fpInv (fpAdd y1 y1) : Int)) :=
              fpMul_int_cast _ _
            have hB := fpCong_mul (fpCong_refl ((fpAdd y1 y1 : Nat) : Int)) hA
            have hC : ((fpAdd y1 y1 : Nat) : Int) *
                (((fpSub (fpMul 3 (fpSqr x1)) 3 : Nat) : Int) * (fpInv (fpAdd y1 y1) : Int)) =
                ((fpSub (fpMul 3 (fpSqr x1)) 3 : Nat) : Int) *
                (((fpAdd y1 y1 : Nat) : Int) * (fpInv (fpAdd y1 y1) : Int)) := by grind
            rw [hC] at hB
            exact fpCong_trans hB (by simpa using fpCong_mul (fpCong_refl _) h2y_inv)
          exact fpCong_trans (fpCong_mul (fpCong_symm h2y) (fpCong_refl _))
            (fpCong_trans hmul hnum)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hx, hy.1]; simp [FpCong]
        · rw [← hx, ← hy.1]
          simpa [show (y1 : Int) + y1 = 2 * (y1 : Int) by omega,
            show (x1 : Int) * x1 + x1 * x1 + x1 * x1 - 3 = 3 * (x1 : Int) * x1 - 3 by grind]
            using hlam
        · rw [← hx]
          unfold FpCong
          rw [fpSub_int_cast, Int.sub_emod, fpSqr_int_cast, fpAdd_int_cast, ← Int.sub_emod]
          congr 1; grind
        · subst hx
          unfold FpCong
          rw [fpSub_int_cast, Int.sub_emod, fpMul_int_cast, Int.mul_emod, fpSub_int_cast,
            ← Int.mul_emod, ← Int.sub_emod]
      · cases heq
    · simp only [hx, ↓reduceIte] at heq
      cases heq
      let lamN := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
      refine ⟨fpSub_lt _ _, fpSub_lt _ _, (lamN : Int), ?_⟩
      have hdx_inv := fpInv_mul_cong (fpSub_ne_zero_of_ne hx2 hx1 (Ne.symm hx))
      have hline : FpCong (((x2 : Int) - x1) * (lamN : Int)) ((y2 : Int) - y1) := by
        have hdx : FpCong ((fpSub x2 x1 : Nat) : Int) ((x2 : Int) - x1) := fpSub_int_cast x2 x1
        have hdy : FpCong ((fpSub y2 y1 : Nat) : Int) ((y2 : Int) - y1) := fpSub_int_cast y2 y1
        have hA : FpCong (lamN : Int)
            (((fpSub y2 y1 : Nat) : Int) * (fpInv (fpSub x2 x1) : Int)) := fpMul_int_cast _ _
        have hB := fpCong_mul (fpCong_refl ((fpSub x2 x1 : Nat) : Int)) hA
        have hC : ((fpSub x2 x1 : Nat) : Int) *
            (((fpSub y2 y1 : Nat) : Int) * (fpInv (fpSub x2 x1) : Int)) =
            ((fpSub y2 y1 : Nat) : Int) *
            (((fpSub x2 x1 : Nat) : Int) * (fpInv (fpSub x2 x1) : Int)) := by grind
        rw [hC] at hB
        have hD := fpCong_trans hB (by simpa using fpCong_mul (fpCong_refl _) hdx_inv)
        exact fpCong_trans (fpCong_mul (fpCong_symm hdx) (fpCong_refl _)) (fpCong_trans hD hdy)
      have hdx_c : ¬ FpCong ((x2 : Int) - x1) 0 := fun h0 =>
        hx (fpCong_nat_eq hx2 hx1 (fpCong_zero_iff.mp h0)).symm
      have hslope : FpCong (((y2 : Int) + y1) * (lamN : Int))
          ((x2 : Int) * x2 + x1 * x2 + x1 * x1 - 3) := by
        refine fpCong_cancel_left hdx_c ?_
        have hL : ((x2 : Int) - x1) * (((y2 : Int) + y1) * (lamN : Int)) =
            ((y2 : Int) + y1) * (((x2 : Int) - x1) * (lamN : Int)) := by grind
        rw [hL]
        have h1 := fpCong_mul (fpCong_refl ((y2 : Int) + y1)) hline
        have h2 : ((y2 : Int) + y1) * ((y2 : Int) - y1) = (y2 : Int) * y2 - (y1 : Int) * y1 := by
          grind
        rw [h2] at h1
        have h3 := fpCong_sub hc2 hc1
        have h4 : ((x2 : Int) * x2 * x2 - 3 * x2 + b256) - ((x1 : Int) * x1 * x1 - 3 * x1 + b256) =
            ((x2 : Int) - x1) * ((x2 : Int) * x2 + x1 * x2 + x1 * x1 - 3) := by grind
        rw [h4] at h3
        exact fpCong_trans h1 h3
      refine ⟨hline, hslope, ?_, ?_⟩
      · unfold FpCong
        rw [fpSub_int_cast, Int.sub_emod, fpSub_int_cast, Int.sub_emod (fpSqr lamN : Int),
          fpSqr_int_cast, ← Int.sub_emod _ (x1 : Int), ← Int.sub_emod]
      · unfold FpCong
        rw [fpSub_int_cast, Int.sub_emod, fpMul_int_cast, Int.mul_emod, fpSub_int_cast,
          ← Int.mul_emod, ← Int.sub_emod]

private theorem slopeAdd_onCurve {x1 y1 x2 y2 x3 y3 lam : Int}
    (hc1 : FpCong (y1 * y1) (x1 * x1 * x1 - 3 * x1 + b256))
    (hs : SlopeAdd x1 y1 x2 y2 x3 y3 lam) :
    FpCong (y3 * y3) (x3 * x3 * x3 - 3 * x3 + b256) := by
  have hy2 : FpCong y2 (y1 + lam * (x2 - x1)) := by
    have h := fpCong_add (fpCong_refl y1) (fpCong_symm hs.hline)
    have hL : y1 + (y2 - y1) = y2 := by omega
    have hR : y1 + (x2 - x1) * lam = y1 + lam * (x2 - x1) := by grind
    rw [hL, hR] at h; exact h
  have hE1 : FpCong ((2 * y1 + lam * (x2 - x1)) * lam) (x2 * x2 + x1 * x2 + x1 * x1 - 3) := by
    have h := fpCong_mul (fpCong_add hy2 (fpCong_refl y1)) (fpCong_refl lam)
    have hR : (y1 + lam * (x2 - x1) + y1) * lam = (2 * y1 + lam * (x2 - x1)) * lam := by grind
    rw [hR] at h
    exact fpCong_trans (fpCong_symm h) hs.hslope
  have hpoly : ∀ (X1 Y1 X2 L : Int),
      let X3 := L * L - X1 - X2
      let Y3 := L * (X1 - X3) - Y1
      (Y3 * Y3 - (X3 * X3 * X3 - 3 * X3 + b256)) - (Y1 * Y1 - (X1 * X1 * X1 - 3 * X1 + b256)) =
        (L * L - 2 * X1 - X2) * ((2 * Y1 + L * (X2 - X1)) * L - (X2 * X2 + X1 * X2 +
          X1 * X1 - 3)) := by
    intro X1 Y1 X2 L; dsimp only; grind
  let x3' := lam * lam - x1 - x2
  let y3' := lam * (x1 - x3') - y1
  have hY3 : FpCong y3 y3' :=
    fpCong_trans hs.hy3 (fpCong_sub (fpCong_mul (fpCong_refl lam)
      (fpCong_sub (fpCong_refl x1) hs.hx3)) (fpCong_refl y1))
  have hdiff : FpCong (y3' * y3' - (x3' * x3' * x3' - 3 * x3' + b256)) 0 := by
    have h1 := fpCong_zero_iff.mpr hc1
    have h2 := fpCong_zero_iff.mpr hE1
    have h3 := hpoly x1 y1 x2 lam
    dsimp only at h3
    have hmul := fpCong_mul (fpCong_refl (lam * lam - 2 * x1 - x2)) h2
    simp only [Int.mul_zero] at hmul
    have hsub : FpCong ((y3' * y3' - (x3' * x3' * x3' - 3 * x3' + b256)) -
        (y1 * y1 - (x1 * x1 * x1 - 3 * x1 + b256))) 0 := by
      rw [h3]; exact hmul
    have hadd := fpCong_add hsub h1
    simpa [Int.sub_add_cancel] using hadd
  have hfin := fpCong_zero_iff.mp hdiff
  have hL := fpCong_mul hY3 hY3
  have hR := fpCong_add (fpCong_sub (fpCong_mul (fpCong_mul hs.hx3 hs.hx3) hs.hx3)
    (fpCong_mul (fpCong_refl 3) hs.hx3)) (fpCong_refl (b256 : Int))
  exact fpCong_trans hL (fpCong_trans hfin (fpCong_symm hR))

private theorem slopeAdd_comm {x1 y1 x2 y2 x3 y3 lam : Int}
    (hs : SlopeAdd x1 y1 x2 y2 x3 y3 lam) :
    SlopeAdd x2 y2 x1 y1 x3 y3 lam := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := fpCong_neg hs.hline
    have h1 : -((x2 - x1) * lam) = (x1 - x2) * lam := by grind
    have h2 : -(y2 - y1) = y1 - y2 := by omega
    rwa [h1, h2] at h
  · have h1 : y1 + y2 = y2 + y1 := by omega
    have h2 : x1 * x1 + x2 * x1 + x2 * x2 - 3 = x2 * x2 + x1 * x2 + x1 * x1 - 3 := by grind
    rw [h1, h2]; exact hs.hslope
  · have h1 : lam * lam - x2 - x1 = lam * lam - x1 - x2 := by omega
    rw [h1]; exact hs.hx3
  · have h1 := fpCong_add hs.hy3 hs.hline
    have h2 : lam * (x1 - x3) - y1 + (y2 - y1) = lam * (x1 - x3) - y1 + (y2 - y1) := rfl
    have h3 : FpCong (y3 + (y2 - y1)) (lam * (x2 - x3) - y1) := by
      have hA := fpCong_add hs.hy3 (fpCong_symm hs.hline)
      have hR : lam * (x1 - x3) - y1 + (x2 - x1) * lam = lam * (x2 - x3) - y1 := by grind
      rwa [hR] at hA
    have h4 := fpCong_sub h3 (fpCong_refl (y2 - y1))
    have hL : y3 + (y2 - y1) - (y2 - y1) = y3 := by omega
    have hR : lam * (x2 - x3) - y1 - (y2 - y1) = lam * (x2 - x3) - y2 := by omega
    rwa [hL, hR] at h4

private theorem slopeAdd_neg_left {x1 y1 x2 y2 x3 y3 lam : Int}
    (hs : SlopeAdd x1 y1 x2 y2 x3 y3 lam) :
    SlopeAdd x1 (-y1) x3 y3 x2 y2 (-lam) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := fpCong_sub (fpCong_refl y3) hs.hy3
    have h1 : y3 - (lam * (x1 - x3) - y1) = y3 - (-y1) + (x3 - x1) * lam := by grind
    have h2 : y3 - y3 = 0 := by omega
    rw [h1, h2] at h
    have h3 := fpCong_sub (fpCong_refl (y3 - (-y1))) h
    have hL : y3 - (-y1) - (y3 - (-y1) + (x3 - x1) * lam) = (x3 - x1) * (-lam) := by grind
    have hR : y3 - (-y1) - 0 = y3 - (-y1) := by omega
    rw [hL, hR] at h3
    exact fpCong_symm h3
  · have hy3' := fpCong_sub hs.hy3 (fpCong_refl y1)
    have h1 : FpCong (y3 + (-y1)) (lam * (x1 - x3) - 2 * y1) := by
      simpa [show y3 + -y1 = y3 - y1 by omega,
        show lam * (x1 - x3) - y1 - y1 = lam * (x1 - x3) - 2 * y1 by omega] using hy3'
    have h2 := fpCong_mul h1 (fpCong_refl (-lam))
    have hy2 : FpCong (y2 + y1) (2 * y1 + (x2 - x1) * lam) := by
      have h := fpCong_add hs.hline (fpCong_refl (2 * y1))
      have hL : (x2 - x1) * lam + 2 * y1 = 2 * y1 + (x2 - x1) * lam := by omega
      have hR : y2 - y1 + 2 * y1 = y2 + y1 := by omega
      rw [hL, hR] at h; exact fpCong_symm h
    have hE := fpCong_trans (fpCong_mul (fpCong_symm hy2) (fpCong_refl lam)) hs.hslope
    have hx3m : FpCong (x3 * x3 + x1 * x3 + x1 * x1 - 3)
        ((lam * lam - x1 - x2) * (lam * lam - x1 - x2) + x1 * (lam * lam - x1 - x2) +
          x1 * x1 - 3) :=
      fpCong_sub (fpCong_add (fpCong_add (fpCong_mul hs.hx3 hs.hx3)
        (fpCong_mul (fpCong_refl x1) hs.hx3)) (fpCong_refl (x1 * x1))) (fpCong_refl 3)
    have h3 : FpCong ((lam * (x1 - x3) - 2 * y1) * (-lam))
        ((lam * (x1 - (lam * lam - x1 - x2)) - 2 * y1) * (-lam)) :=
      fpCong_mul (fpCong_sub (fpCong_mul (fpCong_refl lam)
        (fpCong_sub (fpCong_refl x1) hs.hx3)) (fpCong_refl (2 * y1))) (fpCong_refl (-lam))
    have h4 : (lam * (x1 - (lam * lam - x1 - x2)) - 2 * y1) * (-lam) =
        ((lam * lam - x1 - x2) * (lam * lam - x1 - x2) + x1 * (lam * lam - x1 - x2) + x1 * x1 - 3) +
        ((2 * y1 + (x2 - x1) * lam) * lam - (x2 * x2 + x1 * x2 + x1 * x1 - 3)) := by grind
    have h5 : FpCong ((lam * (x1 - (lam * lam - x1 - x2)) - 2 * y1) * (-lam))
        ((lam * lam - x1 - x2) * (lam * lam - x1 - x2) + x1 * (lam * lam - x1 - x2) +
          x1 * x1 - 3) := by
      rw [h4]
      simpa using fpCong_add (fpCong_refl _) (fpCong_zero_iff.mpr hE)
    exact fpCong_trans h2 (fpCong_trans h3 (fpCong_trans h5 (fpCong_symm hx3m)))
  · have h := fpCong_sub (fpCong_refl (lam * lam - x1)) hs.hx3
    have hL : (-lam) * (-lam) - x1 - x3 = lam * lam - x1 - x3 := by grind
    have hR : lam * lam - x1 - (lam * lam - x1 - x2) = x2 := by omega
    rw [hR] at h; rw [hL]; exact fpCong_symm h
  · have h2 : (-lam) * (x1 - x2) - (-y1) = y1 + (x2 - x1) * lam := by grind
    rw [h2]
    have h3 := fpCong_add (fpCong_refl y1) hs.hline
    have hR : y1 + (y2 - y1) = y2 := by omega
    rw [hR] at h3; exact fpCong_symm h3

theorem affNeg_onCurve {P : AffPt} (hP : P.onCurve) : (affNeg P).onCurve := by
  cases P with
  | inf => trivial
  | pt x y =>
    obtain ⟨hx, hy, hc⟩ := affPt_onCurve_cong hP
    refine affPt_onCurve_of_cong (Nat.mod_lt _ p256_pos) (fpOpp_lt y) ?_
    rw [Nat.mod_eq_of_lt hx]
    have ho := fpOpp_int_cast y
    have hsq := fpCong_mul ho ho
    rw [Int.neg_mul_neg] at hsq
    exact fpCong_trans hsq hc

theorem affNeg_affNeg {P : AffPt} (hP : P.onCurve) : affNeg (affNeg P) = P := by
  cases P with
  | inf => rfl
  | pt x y => simp only [affNeg, Nat.mod_eq_of_lt hP.1, fpOpp_fpOpp hP.2.1]

theorem affAdd_inf_left (P : AffPt) : affAdd .inf P = P := rfl

theorem affAdd_inf_right (P : AffPt) : affAdd P .inf = P := by
  cases P <;> rfl

theorem affAdd_onCurve {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    (affAdd P Q).onCurve := by
  cases P with
  | inf => exact hQ
  | pt x1 y1 =>
    cases Q with
    | inf => exact hP
    | pt x2 y2 =>
      cases h : affAdd (.pt x1 y1) (.pt x2 y2) with
      | inf => trivial
      | pt x3 y3 =>
        obtain ⟨hx3, hy3, lam, hs⟩ := (affAdd_pt_eq_pt_iff hP hQ).2 x3 y3 h
        exact affPt_onCurve_of_cong hx3 hy3 (slopeAdd_onCurve (affPt_onCurve_cong hP).2.2 hs)

theorem affAdd_neg_self {P : AffPt} (hP : P.onCurve) : affAdd P (affNeg P) = .inf := by
  cases P with
  | inf => rfl
  | pt x y =>
    simp only [affNeg, Nat.mod_eq_of_lt hP.1, affAdd, ↓reduceIte]
    by_cases h0 : y = 0
    · simp [h0]
    · have hne : y ≠ fpOpp y := fun h => h0 ((fpOpp_eq_self_iff hP.2.1).mp h.symm)
      simp [hne]

theorem affAdd_eq_inf_imp_neg {x1 y1 x2 y2 : Nat}
    (h1 : (AffPt.pt x1 y1).onCurve) (h2 : (AffPt.pt x2 y2).onCurve)
    (hinf : affAdd (.pt x1 y1) (.pt x2 y2) = .inf) :
    .pt x2 y2 = affNeg (.pt x1 y1) := by
  have hi := (affAdd_pt_eq_pt_iff h1 h2).1.mp hinf
  have hy : y2 = fpOpp y1 := by
    obtain ⟨_, hy1, hc1⟩ := affPt_onCurve_cong h1
    obtain ⟨_, hy2, hc2⟩ := affPt_onCurve_cong h2
    have hsq := fpCong_trans hc1 (fpCong_symm (hi.1 ▸ hc2))
    rcases fpCong_sq_eq hsq with heq | hng
    · have hy12 := fpCong_nat_eq hy1 hy2 heq
      rcases hi.2 with hne | h0
      · exact absurd hy12 hne
      · subst h0; subst hy12; unfold fpOpp; simp
    · exact (fpCong_nat_eq (fpOpp_lt y1) hy2 (fpCong_trans (fpOpp_int_cast y1)
        (by simpa using fpCong_neg hng))).symm
  simp only [affNeg, hi.1, Nat.mod_eq_of_lt h2.1, hy]

theorem affAdd_comm {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affAdd P Q = affAdd Q P := by
  cases P with
  | inf => exact (affAdd_inf_right Q).symm
  | pt x1 y1 =>
    cases Q with
    | inf => rfl
    | pt x2 y2 =>
      cases h1 : affAdd (.pt x1 y1) (.pt x2 y2) with
      | inf =>
        have hinf := (affAdd_pt_eq_pt_iff hP hQ).1.mp h1
        exact ((affAdd_pt_eq_pt_iff hQ hP).1.mpr ⟨hinf.1.symm, by
          rcases hinf.2 with hne | h0
          · exact Or.inl (Ne.symm hne)
          · subst h0
            by_cases hy : y2 = 0
            · exact Or.inr hy
            · exact Or.inl hy⟩).symm
      | pt x3 y3 =>
        have hne_inf : affAdd (.pt x2 y2) (.pt x1 y1) ≠ .inf := fun h2 => by
          have hinf := (affAdd_pt_eq_pt_iff hQ hP).1.mp h2
          have h1' : affAdd (.pt x1 y1) (.pt x2 y2) = .inf :=
            (affAdd_pt_eq_pt_iff hP hQ).1.mpr ⟨hinf.1.symm, by
              rcases hinf.2 with hne | h0
              · exact Or.inl (Ne.symm hne)
              · subst h0
                by_cases hy : y1 = 0
                · exact Or.inr hy
                · exact Or.inl hy⟩
          rw [h1] at h1'; cases h1'
        cases h2 : affAdd (.pt x2 y2) (.pt x1 y1) with
        | inf => exact absurd h2 hne_inf
        | pt x3' y3' =>
          obtain ⟨hx3, hy3, lam1, hs1⟩ := (affAdd_pt_eq_pt_iff hP hQ).2 x3 y3 h1
          obtain ⟨hx3', hy3', lam2, hs2⟩ := (affAdd_pt_eq_pt_iff hQ hP).2 x3' y3' h2
          have hs1' := slopeAdd_comm hs1
          have hlam : FpCong lam1 lam2 := by
            by_cases hx : x1 = x2
            · subst hx
              have hy : y1 = y2 ∧ y1 ≠ 0 := by
                have hne : ¬ (x1 = x1 ∧ (y1 ≠ y2 ∨ y1 = 0)) := fun hc => by
                  have h := (affAdd_pt_eq_pt_iff hP hQ).1.mpr hc
                  rw [h1] at h; cases h
                grind
              have h2y : ¬ FpCong ((y1 : Int) + y2) 0 := by
                rw [hy.1]; intro h0
                have hnz := fpAdd_two_ne_zero hQ.2.1 (hy.1 ▸ hy.2)
                have hadd := fpAdd_int_cast y2 y2
                have hz : ((fpAdd y2 y2 % p256 : Nat) : Int) = 0 := by
                  rw [Int.natCast_emod, hadd, h0]; simp
                exact hnz (Int.ofNat.inj hz)
              exact fpCong_cancel_left h2y (fpCong_trans hs1'.hslope (fpCong_symm hs2.hslope))
            · have hdx : ¬ FpCong ((x1 : Int) - x2) 0 := fun h0 =>
                hx (fpCong_nat_eq hP.1 hQ.1 (fpCong_zero_iff.mp h0))
              exact fpCong_cancel_left hdx (fpCong_trans hs1'.hline (fpCong_symm hs2.hline))
          have hxEq : x3 = x3' := fpCong_nat_eq hx3 hx3' (fpCong_trans hs1'.hx3
            (fpCong_trans (fpCong_sub (fpCong_sub (fpCong_mul hlam hlam) (fpCong_refl _))
              (fpCong_refl _)) (fpCong_symm hs2.hx3)))
          have hyEq : y3 = y3' := fpCong_nat_eq hy3 hy3' (fpCong_trans hs1'.hy3
            (fpCong_trans (fpCong_sub (fpCong_mul hlam (fpCong_sub (fpCong_refl _)
              (by rw [hxEq]))) (fpCong_refl _)) (fpCong_symm hs2.hy3)))
          rw [hxEq, hyEq]

theorem affAdd_neg_cancel_left {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affAdd (affNeg P) (affAdd P Q) = Q := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf =>
      rw [affAdd_inf_right, affAdd_comm (affNeg_onCurve hP) hP]
      exact affAdd_neg_self hP
    | pt x2 y2 =>
      cases h1 : affAdd (.pt x1 y1) (.pt x2 y2) with
      | inf =>
        have hneg := affAdd_eq_inf_imp_neg hP hQ h1
        rw [affAdd_inf_right, ← hneg]
      | pt x3 y3 =>
        have hPQ : (AffPt.pt x3 y3).onCurve := h1 ▸ affAdd_onCurve hP hQ
        have hnP := affNeg_onCurve hP
        obtain ⟨hx3, hy3, lam, hs⟩ := (affAdd_pt_eq_pt_iff hP hQ).2 x3 y3 h1
        have hsn := slopeAdd_neg_left hs
        have hnegPt : affNeg (.pt x1 y1) = .pt x1 (fpOpp y1) := by
          simp [affNeg, Nat.mod_eq_of_lt hP.1]
        rw [hnegPt]
        cases h2 : affAdd (.pt x1 (fpOpp y1)) (.pt x3 y3) with
        | inf =>
          exfalso
          have hinf := (affAdd_pt_eq_pt_iff (hnegPt ▸ hnP) hPQ).1.mp h2
          have hx13 : x1 = x3 := hinf.1
          have hline := hsn.hline
          rw [hx13, Int.sub_self, Int.zero_mul] at hline
          have hy31 : FpCong (y3 : Int) (-(y1 : Int)) := fpCong_zero_iff.mp (fpCong_symm hline)
          have hy3o : y3 = fpOpp y1 := fpCong_nat_eq hy3 (fpOpp_lt y1)
            (fpCong_trans hy31 (fpCong_symm (fpOpp_int_cast y1)))
          rcases hinf.2 with hne | h0
          · exact hne hy3o.symm
          · have hy10 : y1 = 0 := (fpOpp_eq_zero_iff hP.2.1).mp h0
            have hy30 : y3 = 0 := hy3o.trans h0
            have h3x : FpCong (3 * (x1 : Int) * x1 - 3) 0 := by
              have hs0 := hsn.hslope
              rw [hx13, hy10, hy30] at hs0
              have hz : (((0 : Nat) : Int) + -((0 : Nat) : Int)) * (-lam) = 0 := by simp
              rw [hz] at hs0
              rw [hx13]
              simpa [show (x3 : Int) * x3 + x3 * x3 + x3 * x3 - 3 = 3 * (x3 : Int) * x3 - 3 by
                grind] using fpCong_symm hs0
            have hxsq : FpCong ((x1 : Int) * x1) (1 * 1) := by
              have h3 : ¬ FpCong 3 0 := by decide
              have hmul : FpCong (3 * ((x1 : Int) * x1 - 1)) 0 := by
                simpa [show 3 * ((x1 : Int) * x1 - 1) = 3 * (x1 : Int) * x1 - 3 by grind] using h3x
              exact fpCong_zero_iff.mp ((fpCong_mul_zero_iff hmul).resolve_left h3)
            have hc1 := (affPt_onCurve_cong hP).2.2
            rw [hy10] at hc1
            rcases fpCong_sq_eq hxsq with hpos | hneg
            · have h1c : FpCong ((0 : Int) * 0) (1 * 1 * 1 - 3 * 1 + b256) :=
                fpCong_trans hc1 (fpCong_add (fpCong_sub (fpCong_mul (fpCong_mul hpos hpos) hpos)
                  (fpCong_mul (fpCong_refl 3) hpos)) (fpCong_refl _))
              exact absurd h1c (by decide)
            · have h1c : FpCong ((0 : Int) * 0) ((-1) * (-1) * (-1) - 3 * (-1) + b256) :=
                fpCong_trans hc1 (fpCong_add (fpCong_sub (fpCong_mul (fpCong_mul hneg hneg) hneg)
                  (fpCong_mul (fpCong_refl 3) hneg)) (fpCong_refl _))
              exact absurd h1c (by decide)
        | pt x2' y2' =>
          obtain ⟨hx2', hy2', lam2, hs2⟩ := (affAdd_pt_eq_pt_iff (hnegPt ▸ hnP) hPQ).2 x2' y2' h2
          have ho1 := fpOpp_int_cast y1
          have hlam : FpCong (-lam) lam2 := by
            by_cases hx : x1 = x3
            · subst hx
              have hy : fpOpp y1 = y3 ∧ fpOpp y1 ≠ 0 := by
                have hne : ¬ (x1 = x1 ∧ (fpOpp y1 ≠ y3 ∨ fpOpp y1 = 0)) := fun hc => by
                  have h := (affAdd_pt_eq_pt_iff (hnegPt ▸ hnP) hPQ).1.mpr hc
                  rw [h2] at h; cases h
                grind
              have h2y : ¬ FpCong ((y3 : Int) + -(y1 : Int)) 0 := by
                intro h0
                have h1 : FpCong (2 * (fpOpp y1 : Int)) 0 := by
                  have ha := fpCong_add (fpCong_refl (y3 : Int)) ho1
                  have hL : (y3 : Int) + (fpOpp y1 : Int) = 2 * (fpOpp y1 : Int) := by
                    rw [hy.1]; omega
                  rw [hL] at ha
                  exact fpCong_trans ha h0
                exact hy.2 (fpCong_nat_eq (fpOpp_lt y1) p256_pos
                  ((fpCong_mul_zero_iff h1).resolve_left fpCong_two_ne_zero))
              refine fpCong_cancel_left h2y ?_
              have hB := fpCong_trans (fpCong_mul (fpCong_add (fpCong_refl (y3 : Int))
                (fpCong_symm ho1)) (fpCong_refl lam2)) hs2.hslope
              exact fpCong_trans hsn.hslope (fpCong_symm hB)
            · have hdx : ¬ FpCong ((x3 : Int) - x1) 0 := fun h0 =>
                hx (fpCong_nat_eq hx3 hP.1 (fpCong_zero_iff.mp h0)).symm
              refine fpCong_cancel_left hdx ?_
              have hB := fpCong_trans hs2.hline (fpCong_sub (fpCong_refl (y3 : Int)) ho1)
              exact fpCong_trans hsn.hline (fpCong_symm hB)
          have hxEq : x2 = x2' := fpCong_nat_eq hQ.1 hx2' (fpCong_trans hsn.hx3
            (fpCong_trans (fpCong_sub (fpCong_sub (fpCong_mul hlam hlam) (fpCong_refl _))
              (fpCong_refl _)) (fpCong_symm hs2.hx3)))
          have hyEq : y2 = y2' := fpCong_nat_eq hQ.2.1 hy2' (fpCong_trans hsn.hy3
            (fpCong_trans (fpCong_sub (fpCong_mul hlam (fpCong_sub (fpCong_refl _)
              (by rw [hxEq]))) (fpCong_symm ho1)) (fpCong_symm hs2.hy3)))
          rw [hxEq, hyEq]

theorem affNeg_affAdd {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    affNeg (affAdd P Q) = affAdd (affNeg P) (affNeg Q) := by
  cases P with
  | inf => rfl
  | pt x1 y1 =>
    cases Q with
    | inf => simp [affAdd_inf_right, affNeg]
    | pt x2 y2 =>
      have hnP := affNeg_onCurve hP; have hnQ := affNeg_onCurve hQ
      have hn1 : affNeg (.pt x1 y1) = .pt x1 (fpOpp y1) := by
        simp [affNeg, Nat.mod_eq_of_lt hP.1]
      have hn2 : affNeg (.pt x2 y2) = .pt x2 (fpOpp y2) := by
        simp [affNeg, Nat.mod_eq_of_lt hQ.1]
      rw [hn1, hn2]
      cases h12 : affAdd (.pt x1 y1) (.pt x2 y2) with
      | inf =>
        have hinf := (affAdd_pt_eq_pt_iff hP hQ).1.mp h12
        exact ((affAdd_pt_eq_pt_iff (hn1 ▸ hnP) (hn2 ▸ hnQ)).1.mpr ⟨hinf.1, by
          rcases hinf.2 with hne | h0
          · exact Or.inl (fun h => hne (by
              have := congrArg fpOpp h
              rwa [fpOpp_fpOpp hP.2.1, fpOpp_fpOpp hQ.2.1] at this))
          · exact Or.inr ((fpOpp_eq_zero_iff hP.2.1).mpr h0)⟩).symm
      | pt x12 y12 =>
        have hP12 : (AffPt.pt x12 y12).onCurve := h12 ▸ affAdd_onCurve hP hQ
        obtain ⟨hx12, hy12, l12, hs12⟩ := (affAdd_pt_eq_pt_iff hP hQ).2 x12 y12 h12
        cases h3 : affAdd (.pt x1 (fpOpp y1)) (.pt x2 (fpOpp y2)) with
        | inf =>
          exfalso
          have hinf := (affAdd_pt_eq_pt_iff (hn1 ▸ hnP) (hn2 ▸ hnQ)).1.mp h3
          have h12i : affAdd (.pt x1 y1) (.pt x2 y2) = .inf :=
            (affAdd_pt_eq_pt_iff hP hQ).1.mpr ⟨hinf.1, by
              rcases hinf.2 with hne | h0
              · exact Or.inl (fun h => hne (by rw [h]))
              · exact Or.inr ((fpOpp_eq_zero_iff hP.2.1).mp h0)⟩
          rw [h12] at h12i; cases h12i
        | pt xn yn =>
          obtain ⟨hxn, hyn, ln, hsn⟩ :=
            (affAdd_pt_eq_pt_iff (hn1 ▸ hnP) (hn2 ▸ hnQ)).2 xn yn h3
          have ho1 := fpOpp_int_cast y1; have ho2 := fpOpp_int_cast y2
          have hlam : FpCong ln (-l12) := by
            by_cases hx : x1 = x2
            · subst hx
              have hy : y1 = y2 ∧ y1 ≠ 0 := by
                have hne : ¬ (x1 = x1 ∧ (y1 ≠ y2 ∨ y1 = 0)) := fun hc => by
                  have h := (affAdd_pt_eq_pt_iff hP hQ).1.mpr hc
                  rw [h12] at h; cases h
                grind
              have h2y : ¬ FpCong ((y2 : Int) + y1) 0 := by
                rw [hy.1]; intro h0
                have hnz := fpAdd_two_ne_zero hQ.2.1 (hy.1 ▸ hy.2)
                have hadd := fpAdd_int_cast y2 y2
                have hz : ((fpAdd y2 y2 % p256 : Nat) : Int) = 0 := by
                  rw [Int.natCast_emod, hadd, h0]; simp
                exact hnz (Int.ofNat.inj hz)
              refine fpCong_cancel_left h2y ?_
              have hA := fpCong_mul (fpCong_add ho2 ho1) (fpCong_refl ln)
              have hB := fpCong_trans (fpCong_symm hA) hsn.hslope
              have hC : (-(y2 : Int) + -(y1 : Int)) * ln = -(((y2 : Int) + y1) * ln) := by grind
              rw [hC] at hB
              have hD := fpCong_neg hB
              rw [Int.neg_neg] at hD
              have hE := fpCong_neg hs12.hslope
              have hF : -(((y2 : Int) + y1) * l12) = ((y2 : Int) + y1) * (-l12) := by grind
              rw [hF] at hE
              exact fpCong_trans hD (fpCong_symm hE)
            · have hdx : ¬ FpCong ((x2 : Int) - x1) 0 := fun h0 =>
                hx (fpCong_nat_eq hQ.1 hP.1 (fpCong_zero_iff.mp h0)).symm
              refine fpCong_cancel_left hdx ?_
              have hA := fpCong_trans hsn.hline (fpCong_sub ho2 ho1)
              have hB := fpCong_neg hs12.hline
              have hC : -((y2 : Int) - y1) = -(y2 : Int) - -(y1 : Int) := by omega
              have hD : -(((x2 : Int) - x1) * l12) = ((x2 : Int) - x1) * (-l12) := by grind
              rw [hC, hD] at hB
              exact fpCong_trans hA (fpCong_symm hB)
          have hxEq : x12 = xn := fpCong_nat_eq hx12 hxn (fpCong_trans hs12.hx3
            (fpCong_trans (by
              have hm := fpCong_mul hlam hlam
              rw [Int.neg_mul_neg] at hm
              exact fpCong_sub (fpCong_sub (fpCong_symm hm) (fpCong_refl _)) (fpCong_refl _))
              (fpCong_symm hsn.hx3)))
          have hyEq : fpOpp y12 = yn := fpCong_nat_eq (fpOpp_lt y12) hyn
            (fpCong_trans (fpOpp_int_cast y12) (fpCong_trans (fpCong_neg hs12.hy3)
              (fpCong_trans (by
                have : -(l12 * ((x1 : Int) - x12) - y1) =
                    (-l12) * ((x1 : Int) - x12) - -(y1 : Int) := by grind
                rw [this]
                exact fpCong_sub (fpCong_mul (fpCong_symm hlam)
                  (fpCong_sub (fpCong_refl _) (by rw [hxEq]))) (fpCong_symm ho1))
                (fpCong_symm hsn.hy3))))
          simp only [affNeg, hxEq, Nat.mod_eq_of_lt hxn, hyEq]

/-! ## 4. Associativity Polynomial Identities -/

theorem poly_assoc_x (x1 x2 x3 y2 l12 l23 : Int) :
    let y1 := y2 - l12 * (x2 - x1)
    let y3 := y2 + l23 * (x3 - x2)
    let x12 := l12 * l12 - x1 - x2
    let y12 := l12 * (x1 - x12) - y1
    let x23 := l23 * l23 - x2 - x3
    let y23 := l23 * (x2 - x23) - y2
    let denA := x3 - x12
    let numA := y3 - y12
    let denB := x23 - x1
    let numB := y23 - y1
    let s := x1 + x2 + x3
    let D := 2 * y2 * (l23 - l12) +
      (-l12 * l12 * x1 + l12 * l12 * x2 - l23 * l23 * x2 + l23 * l23 * x3 +
       x1 * x1 + x1 * x2 - x2 * x3 - x3 * x3)
    let q := l12 ^ 4 * x1 - l12 ^ 4 * x2 + 2 * l12 ^ 3 * l23 ^ 3 +
      2 * l12 ^ 3 * l23 * x1 - 2 * l12 ^ 3 * l23 * x2 - 3 * l12 ^ 2 * l23 ^ 2 * x2 -
      2 * l12 * l23 ^ 3 * x1 - 4 * l12 * l23 ^ 3 * x2 - l23 ^ 4 * x1 - 2 * l23 ^ 4 * x2 +
      2 * s ^ 3 + s ^ 2 * (-3 * l12 ^ 2 - 3 * l23 ^ 2) +
      s * (-2 * l12 ^ 3 * l23 + 3 * l12 ^ 2 * l23 ^ 2 + 3 * l12 ^ 2 * x2 +
           6 * l12 * l23 * x2 + l23 ^ 4 + 3 * l23 ^ 2 * x2) +
      y2 * (2 * l12 ^ 3 + 2 * l12 ^ 2 * l23 + 2 * l12 * l23 ^ 2 - 4 * l12 * s +
            2 * l23 ^ 3 - 4 * l23 * s)
    numA * numA * (denB * denB) - numB * numB * (denA * denA) -
      denA * denA * (denB * denB) * (x12 + x3 - x1 - x23) = q * D := by
  dsimp only; grind

theorem poly_assoc_y (x1 x2 x3 y2 l12 l23 : Int) :
    let y1 := y2 - l12 * (x2 - x1)
    let y3 := y2 + l23 * (x3 - x2)
    let x12 := l12 * l12 - x1 - x2
    let y12 := l12 * (x1 - x12) - y1
    let x23 := l23 * l23 - x2 - x3
    let y23 := l23 * (x2 - x23) - y2
    let denA := x3 - x12
    let numA := y3 - y12
    let denB := x23 - x1
    let numB := y23 - y1
    let D := 2 * y2 * (l23 - l12) +
      (-l12 * l12 * x1 + l12 * l12 * x2 - l23 * l23 * x2 + l23 * l23 * x3 +
       x1 * x1 + x1 * x2 - x2 * x3 - x3 * x3)
    let q0 := l12 ^ 3 * l23 ^ 2 * x1 - l12 ^ 3 * l23 ^ 2 * x2 - 2 * l12 ^ 3 * x1 ^ 2 +
      2 * l12 ^ 3 * x1 * x2 - l12 ^ 3 * x1 * x3 + l12 ^ 3 * x2 * x3 +
      2 * l12 ^ 2 * l23 ^ 5 - 5 * l12 ^ 2 * l23 ^ 3 * x1 - 3 * l12 ^ 2 * l23 ^ 3 * x2 -
      4 * l12 ^ 2 * l23 ^ 3 * x3 + 10 * l12 ^ 2 * l23 * x1 * x2 +
      5 * l12 ^ 2 * l23 * x1 * x3 - 2 * l12 ^ 2 * l23 * x2 ^ 2 +
      3 * l12 ^ 2 * l23 * x2 * x3 + 2 * l12 ^ 2 * l23 * x3 ^ 2 -
      3 * l12 * l23 ^ 4 * x1 + 3 * l12 * l23 ^ 4 * x2 - 2 * l12 * l23 ^ 2 * x1 ^ 2 +
      6 * l12 * l23 ^ 2 * x1 * x2 + l12 * l23 ^ 2 * x1 * x3 -
      4 * l12 * l23 ^ 2 * x2 ^ 2 - l12 * l23 ^ 2 * x2 * x3 + 2 * l12 * x1 ^ 3 +
      2 * l12 * x1 ^ 2 * x2 + 4 * l12 * x1 ^ 2 * x3 - 2 * l12 * x1 * x2 ^ 2 +
      2 * l12 * x1 * x3 ^ 2 - 2 * l12 * x2 ^ 3 - 4 * l12 * x2 ^ 2 * x3 -
      2 * l12 * x2 * x3 ^ 2 - 3 * l23 ^ 5 * x1 - l23 ^ 5 * x2 - 2 * l23 ^ 5 * x3 +
      2 * l23 ^ 3 * x1 ^ 2 + 10 * l23 ^ 3 * x1 * x2 + 7 * l23 ^ 3 * x1 * x3 +
      4 * l23 ^ 3 * x2 ^ 2 + 9 * l23 ^ 3 * x2 * x3 + 4 * l23 ^ 3 * x3 ^ 2 -
      4 * l23 * x1 ^ 2 * x2 - 2 * l23 * x1 ^ 2 * x3 - 8 * l23 * x1 * x2 ^ 2 -
      12 * l23 * x1 * x2 * x3 - 4 * l23 * x1 * x3 ^ 2 - 4 * l23 * x2 ^ 3 -
      10 * l23 * x2 ^ 2 * x3 - 8 * l23 * x2 * x3 ^ 2 - 2 * l23 * x3 ^ 3
    let q1 := 2 * (l12 ^ 2 * l23 ^ 2 - 3 * l12 ^ 2 * x1 + l12 ^ 2 * x2 - l12 ^ 2 * x3 -
      2 * l12 * l23 ^ 3 - 2 * l12 * l23 * x1 + 6 * l12 * l23 * x2 + 2 * l12 * l23 * x3 -
      2 * l23 ^ 4 - l23 ^ 2 * x1 + 3 * l23 ^ 2 * x2 + l23 ^ 2 * x3 + x1 ^ 2 +
      2 * x1 * x2 + 2 * x1 * x3 + x2 ^ 2 + 2 * x2 * x3 + x3 ^ 2)
    let q2 := -4 * (l12 + l23)
    (numA * denB - numB * denA) * (-(numB * numB - denB * denB * (x1 + x23))) +
      denB * denB * (numA * denB * x12 - numB * denA * x1 + (y1 - y12) * denA * denB) =
      (q0 + y2 * q1 + y2 * y2 * q2) * D := by
  dsimp only; grind

theorem poly_case4_x (x1 x2 y2 l12 : Int) :
    let y1 := y2 - l12 * (x2 - x1)
    let x12 := l12 * l12 - x1 - x2
    let y12 := l12 * (x1 - x12) - y1
    let dx := x12 - x2
    let num23 := y12 - y2
    let x23d := num23 * num23 - dx * dx * (x2 + x12)
    let y23d := num23 * (dx * dx * x2 - x23d) - y2 * dx * dx * dx
    let denBd := x23d - x1 * dx * dx
    let numBd := y23d - y1 * dx * dx * dx
    let three := x2 * x2 + x1 * x2 + x1 * x1 + l12 * l12 * (x2 - x1) - 2 * y2 * l12
    let numA := 3 * x12 * x12 - three
    let denA := 2 * y12
    denBd = -4 * y2 * y12 ∧
    (numA * numA - denA * denA * (2 * x12)) * (denBd * denBd * dx * dx) =
      (numBd * numBd - denBd * denBd * (x1 * dx * dx + x23d)) * (denA * denA) := by
  dsimp only
  refine ⟨by grind, by grind⟩

theorem poly_case4_y (x1 x2 y2 l12 : Int) :
    let y1 := y2 - l12 * (x2 - x1)
    let x12 := l12 * l12 - x1 - x2
    let y12 := l12 * (x1 - x12) - y1
    let dx := x12 - x2
    let num23 := y12 - y2
    let x23d := num23 * num23 - dx * dx * (x2 + x12)
    let y23d := num23 * (dx * dx * x2 - x23d) - y2 * dx * dx * dx
    let denBd := x23d - x1 * dx * dx
    let numBd := y23d - y1 * dx * dx * dx
    let three := x2 * x2 + x1 * x2 + x1 * x1 + l12 * l12 * (x2 - x1) - 2 * y2 * l12
    let numA := 3 * x12 * x12 - three
    let denA := 2 * y12
    let xA_n := numA * numA - denA * denA * (2 * x12)
    (numA * (denA * denA * x12 - xA_n) - y12 * denA * denA * denA) * (denBd * dx) =
      numBd * (denA * denA * x1 - xA_n) * denA - y1 * denA * denA * denA * (denBd * dx) := by
  dsimp only; grind

theorem poly_case4_y2zero (x1 x2 l12 : Int) :
    let y1 := l12 * (x1 - x2)
    let x12 := l12 * l12 - x1 - x2
    let y12 := l12 * (x1 - x12) - y1
    let three := x2 * x2 + x1 * x2 + x1 * x1 - l12 * l12 * (x1 - x2)
    let numA := 3 * x12 * x12 - three
    let denA := 2 * y12
    let numP := 3 * x1 * x1 - three
    let denP := 2 * y1
    let xA_n := numA * numA - denA * denA * (2 * x12)
    let xP_n := numP * numP - denP * denP * (2 * x1)
    xA_n * (denP * denP) = xP_n * (denA * denA) ∧
    (numA * (denA * denA * x12 - xA_n) - y12 * denA * denA * denA) * (denP * denP * denP) =
      (numP * (denP * denP * x1 - xP_n) - y1 * denP * denP * denP) * (denA * denA * denA) := by
  dsimp only
  refine ⟨by grind, by grind⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
