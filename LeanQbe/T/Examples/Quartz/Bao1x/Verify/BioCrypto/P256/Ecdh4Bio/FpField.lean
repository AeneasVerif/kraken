/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.MathBridge
public import Init.Grind.Ring.Field

/-!
# Prime Field `Fp` (`ℤ / p256ℤ`) with `Lean.Grind.Field` Instance (`Ecdh4Bio.FpField`)

Internal algebraic helper module (imported only privately by `WeierstrassGroup` and `Math`,
zero Kraken TCB types, `<= std3`) providing the prime field `Fp = ℤ / p256ℤ` together with its
`Lean.Grind.Field` instance and exact `fpAdd`/`fpSub`/`fpMul`/`fpSqr`/`fpOpp`/`fpInv` bridges so
curve-law and 2Y-scaled Jacobian identities close directly via `grobner`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

structure Fp where
  val : Nat
  lt  : val < p256
  deriving DecidableEq

def Fp.ofNat (n : Nat) : Fp := ⟨n % p256, Nat.mod_lt _ p256_pos⟩

def Fp.ofInt (i : Int) : Fp := ⟨(i % (p256 : Int)).toNat, by
  have hp : (0 : Int) < (p256 : Int) := by exact_mod_cast p256_pos
  have h1 := Int.emod_nonneg i (Int.ne_of_gt hp)
  have h2 := Int.emod_lt_of_pos i hp
  omega⟩

theorem Fp.ext {a b : Fp} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem Fp.ofNat_eq_iff {a b : Nat} : Fp.ofNat a = Fp.ofNat b ↔ a % p256 = b % p256 :=
  ⟨congrArg Fp.val, fun h => Fp.ext h⟩

def Fp.add (a b : Fp) : Fp := Fp.ofNat (a.val + b.val)
def Fp.neg (a : Fp) : Fp := Fp.ofNat (p256 - a.val % p256)
def Fp.sub (a b : Fp) : Fp := Fp.add a (Fp.neg b)
def Fp.mul (a b : Fp) : Fp := Fp.ofNat (a.val * b.val)
def Fp.inv (a : Fp) : Fp := Fp.ofNat (fpInv a.val)
def Fp.div (a b : Fp) : Fp := Fp.mul a (Fp.inv b)
def Fp.npow (a : Fp) : Nat → Fp
  | 0 => Fp.ofNat 1
  | n + 1 => Fp.mul (Fp.npow a n) a
def Fp.zpow (a : Fp) : Int → Fp
  | Int.ofNat n => Fp.npow a n
  | Int.negSucc n => Fp.inv (Fp.npow a (n + 1))

instance {n : Nat} : OfNat Fp n := ⟨Fp.ofNat n⟩
instance : NatCast Fp := ⟨Fp.ofNat⟩
instance : IntCast Fp := ⟨Fp.ofInt⟩
instance : Add Fp := ⟨Fp.add⟩
instance : Neg Fp := ⟨Fp.neg⟩
instance : Sub Fp := ⟨Fp.sub⟩
instance : Mul Fp := ⟨Fp.mul⟩
instance : Inv Fp := ⟨Fp.inv⟩
instance : Div Fp := ⟨Fp.div⟩
instance : Pow Fp Nat := ⟨Fp.npow⟩
instance : Pow Fp Int := ⟨Fp.zpow⟩

theorem Fp.val_ofNat (n : Nat) : (Fp.ofNat n).val = n % p256 := rfl
theorem Fp.val_add (a b : Fp) : (a + b).val = (a.val + b.val) % p256 := rfl
theorem Fp.val_neg (a : Fp) : (-a).val = (p256 - a.val % p256) % p256 := rfl
theorem Fp.val_mul (a b : Fp) : (a * b).val = (a.val * b.val) % p256 := rfl
theorem Fp.val_inv (a : Fp) : (a⁻¹).val = fpInv a.val % p256 := rfl
theorem Fp.val_sub (a b : Fp) : (a - b).val = fpSub a.val b.val := by
  change (a.val + (p256 - b.val % p256) % p256) % p256 =
    (a.val % p256 + (p256 - b.val % p256)) % p256
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.lt]

theorem Fp.ofNat_add (a b : Nat) : Fp.ofNat (a + b) = Fp.ofNat a + Fp.ofNat b :=
  Fp.ext (by simp [Fp.val_add, Fp.val_ofNat, Nat.add_mod])
theorem Fp.ofNat_fpAdd (a b : Nat) : Fp.ofNat (fpAdd a b) = Fp.ofNat a + Fp.ofNat b :=
  Fp.ext (by simp [fpAdd, Fp.val_add, Fp.val_ofNat, Nat.add_mod])
theorem Fp.ofNat_fpSub (a b : Nat) : Fp.ofNat (fpSub a b) = Fp.ofNat a - Fp.ofNat b := by
  apply Fp.ext
  rw [Fp.val_sub, Fp.val_ofNat, Fp.val_ofNat, Fp.val_ofNat]
  unfold fpSub; simp
theorem Fp.ofNat_fpMul (a b : Nat) : Fp.ofNat (fpMul a b) = Fp.ofNat a * Fp.ofNat b :=
  Fp.ext (by simp [fpMul, Fp.val_mul, Fp.val_ofNat, Nat.mul_mod])
theorem Fp.ofNat_fpSqr (a : Nat) : Fp.ofNat (fpSqr a) = Fp.ofNat a * Fp.ofNat a :=
  Fp.ofNat_fpMul a a
theorem Fp.ofNat_fpOpp (a : Nat) : Fp.ofNat (fpOpp a) = -Fp.ofNat a :=
  Fp.ext (by simp [fpOpp, Fp.val_neg, Fp.val_ofNat])
theorem Fp.ofNat_fpInv (a : Nat) : Fp.ofNat (fpInv a) = (Fp.ofNat a)⁻¹ := by
  apply Fp.ext
  simp only [Fp.val_inv, Fp.val_ofNat, fpInv, Nat.mod_mod]
  rw [Nat.pow_mod]

private theorem fpSqrN_zero : ∀ k : Nat, fpSqrN 0 k = 0
  | 0 => rfl
  | k + 1 => by simp [fpSqrN, fpSqr, fpSqrN_zero k]

private theorem fpSqrN_one : ∀ k : Nat, fpSqrN 1 k = 1
  | 0 => rfl
  | k + 1 => by
    have h1 : fpSqr 1 = 1 := by unfold fpSqr; decide
    simp [fpSqrN, h1, fpSqrN_one k]

theorem fpInv_zero_eq : fpInv 0 = 0 := by
  rw [← fpInvChain_eq_fpInv]
  unfold fpInvChain
  simp [fpSqr, fpMul, fpSqrN_zero]

theorem fpInv_one_eq : fpInv 1 = 1 := by
  rw [← fpInvChain_eq_fpInv]
  unfold fpInvChain
  have hs1 : fpSqr 1 = 1 := by unfold fpSqr; decide
  have hm1 : fpMul 1 1 = 1 := by unfold fpMul; decide
  simp [hs1, hm1, fpSqrN_one]

theorem Fp.inv_zero_aux : (0 : Fp)⁻¹ = 0 := by
  apply Fp.ext
  rw [Fp.val_inv]
  have h0 : (0 : Fp).val = 0 := by decide
  rw [h0, fpInv_zero_eq, Nat.zero_mod]

theorem Fp.inv_one_aux : (1 : Fp)⁻¹ = 1 := by
  apply Fp.ext
  rw [Fp.val_inv]
  have h1 : (1 : Fp).val = 1 := by decide
  rw [h1, fpInv_one_eq, show 1 % p256 = 1 by decide]

theorem Fp.ofInt_neg (i : Int) : Fp.ofInt (-i) = -Fp.ofInt i := by
  apply Fp.ext
  have hp : (0 : Int) < (p256 : Int) := by exact_mod_cast p256_pos
  have h1 := Int.emod_nonneg i (Int.ne_of_gt hp)
  have h2 := Int.emod_lt_of_pos i hp
  have h3 := Int.emod_nonneg (-i) (Int.ne_of_gt hp)
  have h4 := Int.emod_lt_of_pos (-i) hp
  change ((-i) % (p256 : Int)).toNat = (p256 - (i % (p256 : Int)).toNat % p256) % p256
  have hlt : (i % (p256 : Int)).toNat < p256 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  by_cases hz : i % (p256 : Int) = 0
  · have hnz : (-i) % (p256 : Int) = 0 :=
      Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero hz))
    rw [hz, hnz]; simp
  · have hsum : ((-i) % (p256 : Int)) + (i % (p256 : Int)) = (p256 : Int) := by
      have hd : (p256 : Int) ∣ ((-i) % (p256 : Int)) + (i % (p256 : Int)) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod, Int.add_left_neg,
          Int.zero_emod]
      rcases hd with ⟨k, hk⟩
      have hlt2 : (p256 : Int) * k < (p256 : Int) * 2 := by omega
      have hgt0 : (p256 : Int) * 0 < (p256 : Int) * k := by omega
      have h1' : k < 2 := (Int.mul_lt_mul_left hp).mp hlt2
      have h2' : 0 < k := (Int.mul_lt_mul_left hp).mp hgt0
      have hk1 : k = 1 := by omega
      rw [hk1, Int.mul_one] at hk
      exact hk
    have hlt2 : p256 - (i % (p256 : Int)).toNat < p256 := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega

theorem Fp.mul_inv_cancel_aux {a : Fp} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  have hne : a.val % p256 ≠ 0 := by
    intro h0
    apply ha; apply Fp.ext
    change a.val = 0 % p256
    rw [Nat.mod_eq_of_lt a.lt] at h0; simpa using h0
  have hnd : ¬ p256 ∣ a.val := fun h => hne (Nat.mod_eq_zero_of_dvd h)
  have hflt := LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.fermat_little p256_isPrime hnd
  have hp2 : (p256 - 2).succ = p256 - 1 := by decide
  apply Fp.ext
  change (a.val * (fpInv a.val % p256)) % p256 = 1 % p256
  unfold fpInv
  rw [Nat.mod_mod, Nat.mul_mod_mod, Nat.mul_comm, ← Nat.pow_succ, hp2, hflt]
  decide

theorem Fp.one_mul_aux (a : Fp) : (1 : Fp) * a = a := Fp.ext (by
  change ((1 % p256) * a.val) % p256 = a.val
  rw [show 1 % p256 = 1 by decide, Nat.one_mul, Nat.mod_eq_of_lt a.lt])

theorem Fp.mul_one_aux (a : Fp) : a * (1 : Fp) = a := Fp.ext (by
  change (a.val * (1 % p256)) % p256 = a.val
  rw [show 1 % p256 = 1 by decide, Nat.mul_one, Nat.mod_eq_of_lt a.lt])

theorem Fp.zero_mul_aux (a : Fp) : (0 : Fp) * a = 0 := Fp.ext (by
  change ((0 % p256) * a.val) % p256 = 0 % p256; simp)

theorem Fp.mul_zero_aux (a : Fp) : a * (0 : Fp) = 0 := Fp.ext (by
  change (a.val * (0 % p256)) % p256 = 0 % p256; simp)

theorem Fp.add_zero_aux (a : Fp) : a + (0 : Fp) = a := Fp.ext (by
  change (a.val + 0 % p256) % p256 = a.val
  rw [Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt a.lt])

theorem Fp.zero_add_aux (a : Fp) : (0 : Fp) + a = a := Fp.ext (by
  change (0 % p256 + a.val) % p256 = a.val
  rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt a.lt])

theorem Fp.add_assoc_aux (a b c : Fp) : (a + b) + c = a + (b + c) := Fp.ext (by
  change ((a.val + b.val) % p256 + c.val) % p256 = (a.val + (b.val + c.val) % p256) % p256
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

theorem Fp.neg_add_cancel_aux (a : Fp) : -a + a = 0 := Fp.ext (by
  change ((p256 - a.val % p256) % p256 + a.val) % p256 = 0 % p256
  rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.lt, Nat.sub_add_cancel (Nat.le_of_lt a.lt),
    Nat.mod_self, Nat.zero_mod])

theorem Fp.add_neg_cancel_aux (a : Fp) : a + -a = 0 := Fp.ext (by
  change (a.val + (p256 - a.val % p256) % p256) % p256 = 0 % p256
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.lt, Nat.add_sub_of_le (Nat.le_of_lt a.lt),
    Nat.mod_self, Nat.zero_mod])

theorem Fp.inv_inv_aux (a : Fp) : a⁻¹⁻¹ = a := by
  by_cases ha : a = 0
  · subst ha; rw [Fp.inv_zero_aux, Fp.inv_zero_aux]
  · have h1 := Fp.mul_inv_cancel_aux ha
    have hi_ne : a⁻¹ ≠ 0 := fun h0 => by
      rw [h0, Fp.mul_zero_aux] at h1; exact absurd h1 (by decide)
    have h2 := Fp.mul_inv_cancel_aux hi_ne
    have hc : a⁻¹ * a = a * a⁻¹ := Fp.ext (by simp [Fp.val_mul, Nat.mul_comm])
    have hmul : a⁻¹⁻¹ * (a⁻¹ * a) = a⁻¹⁻¹ := by rw [hc, h1, Fp.mul_one_aux]
    have hass : a⁻¹⁻¹ * (a⁻¹ * a) = (a⁻¹ * a⁻¹⁻¹) * a := Fp.ext (by
      simp only [Fp.val_mul, Nat.mul_mod_mod, Nat.mod_mul_mod]; congr 1; ac_rfl)
    rw [hass, h2, Fp.one_mul_aux] at hmul
    exact hmul.symm

instance : Lean.Grind.Field Fp where
  nsmul := ⟨fun (n : Nat) (a : Fp) => Fp.ofNat n * a⟩
  zsmul := ⟨fun (i : Int) (a : Fp) => Fp.ofInt i * a⟩
  add_assoc := Fp.add_assoc_aux
  add_comm a b := Fp.ext (by simp only [Fp.val_add, Nat.add_comm])
  add_zero := Fp.add_zero_aux
  neg_add_cancel := Fp.neg_add_cancel_aux
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := Fp.ext (by
    simp only [Fp.val_mul, Nat.mul_mod_mod, Nat.mod_mul_mod]; congr 1; exact Nat.mul_assoc ..)
  mul_comm a b := Fp.ext (by simp only [Fp.val_mul, Nat.mul_comm])
  mul_one := Fp.mul_one_aux
  one_mul := Fp.one_mul_aux
  left_distrib a b c := Fp.ext (by
    change (a.val * ((b.val + c.val) % p256)) % p256 =
      ((a.val * b.val) % p256 + (a.val * c.val) % p256) % p256
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
  right_distrib a b c := Fp.ext (by
    change (((a.val + b.val) % p256) * c.val) % p256 =
      ((a.val * c.val) % p256 + (b.val * c.val) % p256) % p256
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])
  zero_mul := Fp.zero_mul_aux
  mul_zero := Fp.mul_zero_aux
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := Fp.ofNat_add n 1
  intCast_neg := Fp.ofInt_neg
  neg_zsmul i a := by
    change Fp.ofInt (-i) * a = -(Fp.ofInt i * a)
    rw [Fp.ofInt_neg]
    have h0 : (-Fp.ofInt i) * a + Fp.ofInt i * a = 0 := by
      have hd : (-Fp.ofInt i) * a + Fp.ofInt i * a = ((-Fp.ofInt i) + Fp.ofInt i) * a :=
        Fp.ext (by
          change (((-Fp.ofInt i).val * a.val) % p256 + ((Fp.ofInt i).val * a.val) % p256) % p256 =
            ((((-Fp.ofInt i).val + (Fp.ofInt i).val) % p256) * a.val) % p256
          rw [Nat.mod_mul_mod, Nat.add_mul, ← Nat.add_mod])
      rw [hd, Fp.neg_add_cancel_aux, Fp.zero_mul_aux]
    have hadd : ((-Fp.ofInt i) * a + Fp.ofInt i * a) + -(Fp.ofInt i * a) = (-Fp.ofInt i) * a := by
      rw [Fp.add_assoc_aux, Fp.add_neg_cancel_aux, Fp.add_zero_aux]
    rw [h0, Fp.zero_add_aux] at hadd
    exact hadd.symm
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := fun h => by
    have hv := congrArg Fp.val h
    exact absurd hv (by decide)
  inv_zero := Fp.inv_zero_aux
  mul_inv_cancel := Fp.mul_inv_cancel_aux
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a n := by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact Fp.inv_one_aux.symm
      | succ j => rfl
    | negSucc j => exact (Fp.inv_inv_aux _).symm

theorem fp_two_ne_zero : (2 : Fp) ≠ 0 := by decide
theorem fp_three_ne_zero : (3 : Fp) ≠ 0 := by decide
theorem fp_a256_eq : Fp.ofNat a256 = -(3 : Fp) := by decide

theorem fp_mul_div_cancel {a b : Fp} (hb : b ≠ 0) : b * (a / b) = a := by
  change b * (a * b⁻¹) = a
  have h1 : b * (a * b⁻¹) = a * (b * b⁻¹) := by grobner
  rw [h1, Fp.mul_inv_cancel_aux hb, Fp.mul_one_aux]

theorem fp_mul_eq_zero_iff {a b : Fp} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : b = a⁻¹ * (a * b) := by
        have : a⁻¹ * (a * b) = (a * a⁻¹) * b := by grobner
        rw [this, Fp.mul_inv_cancel_aux ha, Fp.one_mul_aux]
      rw [h] at h1; grobner
  · rintro (rfl | rfl) <;> grobner

theorem fp_cancel_left {c a b : Fp} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have : c * (a - b) = 0 := by grobner
  rcases fp_mul_eq_zero_iff.mp this with h0 | h0
  · exact absurd h0 hc
  · grobner

theorem fp_two_mul_ne_zero {y : Fp} (hy : y ≠ 0) : 2 * y ≠ 0 := by
  intro h
  rcases fp_mul_eq_zero_iff.mp h with h2 | h0
  · exact fp_two_ne_zero h2
  · exact hy h0

theorem fp_pow_ne_zero {z : Fp} (hz : z ≠ 0) (k : Nat) : z ^ k ≠ 0 := by
  induction k with
  | zero =>
    intro h
    have hv : (1 : Fp).val = (0 : Fp).val := congrArg Fp.val h
    exact absurd hv (by decide)
  | succ m ih =>
    intro h0
    rcases fp_mul_eq_zero_iff.mp h0 with h1 | h2
    · exact ih h1
    · exact hz h2

theorem fp_onCurve_iff {x y : Nat} (hx : x < p256) (hy : y < p256) :
    (AffPt.pt x y).onCurve ↔
      (Fp.ofNat y) ^ 2 = (Fp.ofNat x) ^ 3 - 3 * Fp.ofNat x + Fp.ofNat b256 := by
  constructor
  · rintro ⟨_, _, heq⟩
    have h1 := congrArg Fp.ofNat heq
    simp only [Fp.ofNat_fpSqr, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, fp_a256_eq] at h1
    grobner
  · intro heq
    refine ⟨hx, hy, ?_⟩
    have h1 : Fp.ofNat (fpSqr y) =
        Fp.ofNat (fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256) := by
      simp only [Fp.ofNat_fpSqr, Fp.ofNat_fpAdd, Fp.ofNat_fpMul, fp_a256_eq]
      grobner
    have hv := congrArg Fp.val h1
    simp only [Fp.val_ofNat] at hv
    have hlt1 : fpSqr y < p256 := Nat.mod_lt _ p256_pos
    have hlt2 : fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 < p256 :=
      Nat.mod_lt _ p256_pos
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv

theorem fp_ofNat_eq_fpMul {a b c : Nat} (h : a % p256 = fpMul b c) :
    Fp.ofNat a = Fp.ofNat b * Fp.ofNat c := by
  have hlt : fpMul b c < p256 := Nat.mod_lt _ p256_pos
  have h1 : Fp.ofNat a = Fp.ofNat (fpMul b c) :=
    Fp.ofNat_eq_iff.mpr (by rw [h, Nat.mod_eq_of_lt hlt])
  rwa [Fp.ofNat_fpMul] at h1

theorem mod_eq_fpMul_of_fp {a b c : Nat} (h : Fp.ofNat a = Fp.ofNat b * Fp.ofNat c) :
    a % p256 = fpMul b c := by
  have hlt : fpMul b c < p256 := Nat.mod_lt _ p256_pos
  have h1 : Fp.ofNat a = Fp.ofNat (fpMul b c) := by rwa [Fp.ofNat_fpMul]
  have hm := Fp.ofNat_eq_iff.mp h1
  rwa [Nat.mod_eq_of_lt hlt] at hm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
