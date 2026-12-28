/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.MathBridge

/-!
# Curve-Step Bridges (`xyzzDbl`/`xyzzMadd`/`xyzzMmadd` ↔ `p256AffZMul _ G_aff`)

Connects the XYZZ doubling / mixed-addition / mmadd formulas (`P256CurveMath`) directly to
affine scalar multiples `p256AffZMul _ G_aff` (`MathBridge` / `GroupLaw`) whenever the
exception-freedom guards (`comb1Core_exception_free`) hold.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

private local instance : NeZero p256 := ⟨p256_ne_zero⟩
private abbrev FpC := Fin p256

private noncomputable def toFpC (n : Nat) : FpC := Fin.ofNat p256 n

private theorem toFpC_eq_iff {a b : Nat} : toFpC a = toFpC b ↔ a % p256 = b % p256 :=
  ⟨fun h => by simpa [toFpC] using congrArg Fin.val h,
   fun h => Fin.ext (by simpa [toFpC] using h)⟩

private theorem toFpC_add (a b : Nat) : toFpC (fpAdd a b) = toFpC a + toFpC b :=
  Fin.ext (by simp [toFpC, fpAdd, Fin.val_add])

private theorem toFpC_sub (a b : Nat) : toFpC (fpSub a b) = toFpC a - toFpC b :=
  Fin.ext (by simp only [toFpC, fpSub, Fin.val_ofNat, Fin.val_sub]; rw [Nat.mod_mod, Nat.add_comm])

private theorem toFpC_mul (a b : Nat) : toFpC (fpMul a b) = toFpC a * toFpC b :=
  Fin.ext (by simp [toFpC, fpMul, Fin.val_mul])

private theorem toFpC_sqr (a : Nat) : toFpC (fpSqr a) = toFpC a * toFpC a :=
  toFpC_mul a a

private theorem toFpC_inv_mul {a : Nat} (ha : a % p256 ≠ 0) :
    toFpC a * toFpC (fpInv a) = 1 := by
  have hnd : ¬ p256 ∣ a := fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
  have hflt := Boot0.fermat_little p256_isPrime hnd
  apply Fin.ext
  simp only [toFpC, fpInv, Fin.val_mul, Fin.val_ofNat]
  rw [Nat.mod_mod, Nat.mul_comm (a % p256), ← Nat.mul_mod, ← Nat.pow_succ,
    show (p256 - 2).succ = p256 - 1 by decide, hflt]
  decide

private theorem toFpC_int_dvd {a b : Int} (h : a % (p256 : Int) = b % (p256 : Int)) :
    (p256 : Int) ∣ a - b :=
  Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])

private theorem fpSub_int_emod (u v : Nat) :
    ((fpSub u v : Nat) : Int) % (p256 : Int) = ((u : Int) - (v : Int)) % (p256 : Int) := by
  unfold fpSub
  have hvlt := Nat.mod_lt v p256_pos
  have huDiv : (u : Int) = (u / p256 : Nat) * (p256 : Int) + (u % p256 : Nat) := by
    exact_mod_cast (Nat.div_add_mod u p256).symm.trans (by rw [Nat.mul_comm])
  have hvDiv : (v : Int) = (v / p256 : Nat) * (p256 : Int) + (v % p256 : Nat) := by
    exact_mod_cast (Nat.div_add_mod v p256).symm.trans (by rw [Nat.mul_comm])
  have h1 : (((u % p256 + (p256 - v % p256)) % p256 : Nat) : Int) % (p256 : Int) =
      ((u % p256 + (p256 - v % p256) : Nat) : Int) % (p256 : Int) := by
    exact_mod_cast Nat.mod_mod _ p256
  rw [h1]
  have hcast : ((u % p256 + (p256 - v % p256) : Nat) : Int) =
      ((u : Int) - (v : Int)) + (1 +
        ((v / p256 : Nat) : Int) - ((u / p256 : Nat) : Int)) * (p256 : Int) := by
    rw [Int.natCast_add, Int.ofNat_sub (Nat.le_of_lt hvlt), huDiv, hvDiv]
    grind
  rw [hcast, Int.add_mul_emod_self_right]

private theorem fpMul_int_emod (u v : Nat) :
    ((fpMul u v : Nat) : Int) % (p256 : Int) = ((u : Int) * (v : Int)) % (p256 : Int) := by
  unfold fpMul; exact_mod_cast Nat.mod_mod (u * v) p256

private theorem fpSqr_int_emod (u : Nat) :
    ((fpSqr u : Nat) : Int) % (p256 : Int) = ((u : Int) ^ 2) % (p256 : Int) := by
  unfold fpSqr
  rw [show (u : Int) ^ 2 = (u : Int) * (u : Int) by rw [Int.pow_succ, Int.pow_one]]
  exact_mod_cast Nat.mod_mod (u * u) p256

@[expose] public section

theorem xyzzDbl_aff_step {P : XyzzPt} {a : Int} {x1 y1 : Nat}
    (hrep : P.representsAff x1 y1) (hpt : p256AffZMul a G_aff = .pt x1 y1)
    (h2a : (2 * a) % (n256 : Int) ≠ 0) :
    ∃ x3 y3, x3 < p256 ∧ y3 < p256 ∧
      p256AffZMul (2 * a) G_aff = .pt x3 y3 ∧ (xyzzDbl P).representsAff x3 y3 := by
  have hOn := hpt ▸ p256AffZMul_onCurve G_onCurve a
  have h2Eq : p256AffZMul (2 * a) G_aff = p256AffAdd (.pt x1 y1) (.pt x1 y1) := by
    rw [p256AffZMul_two_mul G_onCurve, hpt]
  have hneInf : p256AffZMul (2 * a) G_aff ≠ .inf := fun h0 =>
    h2a (Int.emod_eq_zero_of_dvd ((p256AffZMul_G_eq_inf_iff _).mp h0))
  have hy1Nz : y1 % p256 ≠ 0 := by
    intro hy0
    apply hneInf
    rw [h2Eq]
    unfold p256AffAdd
    have h2y0 : (y1 + y1) % p256 = 0 := by rw [Nat.add_mod, hy0]; decide
    simp [h2y0]
  have hy2Nz : (y1 + y1) % p256 ≠ 0 := by
    intro h0
    have hmul : ((2 * y1) * ((p256 + 1) / 2)) % p256 = 0 := by
      rw [Nat.mul_mod, Nat.two_mul, h0, Nat.zero_mul, Nat.zero_mod]
    have h2inv : (2 * ((p256 + 1) / 2)) % p256 = 1 := by decide
    have hrew : (2 * y1) * ((p256 + 1) / 2) = y1 * (2 * ((p256 + 1) / 2)) := by
      rw [Nat.mul_comm 2 y1, Nat.mul_assoc]
    rw [hrew, Nat.mul_mod, h2inv, Nat.mul_one, Nat.mod_mod] at hmul
    exact hy1Nz hmul
  have h2Eq' : p256AffZMul (2 * a) G_aff =
      let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
      let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      .pt x3 y3 := by
    rw [h2Eq]
    unfold p256AffAdd
    simp only [↓reduceIte, hy2Nz]
  let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
  let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
  let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
  have hx3Lt : x3 < p256 := Nat.mod_lt _ p256_pos
  have hy3Lt : y3 < p256 := Nat.mod_lt _ p256_pos
  have hlam : (2 * y1 * lam) % p256 = (3 * (x1 * x1) + p256 - 3 % p256) % p256 := by
    rw [← toFpC_eq_iff]
    have h2y : toFpC (fpAdd y1 y1) = toFpC (2 * y1) := by
      rw [toFpC_eq_iff]; unfold fpAdd; rw [Nat.mod_mod, Nat.two_mul]
    have hinv := toFpC_inv_mul (a := fpAdd y1 y1) (by unfold fpAdd; rw [Nat.mod_mod]; exact hy2Nz)
    have hL : toFpC (2 * y1 * lam) = toFpC (2 * y1) * toFpC lam :=
      Fin.ext (by simp [toFpC, Fin.val_mul])
    have hlamFp : toFpC lam = (toFpC 3 * (toFpC x1 * toFpC x1) - toFpC 3) *
        toFpC (fpInv (fpAdd y1 y1)) := by
      dsimp only [lam]
      rw [toFpC_mul, toFpC_sub, toFpC_mul, toFpC_sqr]
    have hR : toFpC (3 * (x1 * x1) + p256 - 3 % p256) =
        toFpC 3 * (toFpC x1 * toFpC x1) - toFpC 3 := by
      have h3m : 3 % p256 = 3 := by decide
      have h3le : 3 ≤ p256 := by decide
      rw [h3m, show 3 * (x1 * x1) + p256 - 3 = 3 * (x1 * x1) + (p256 - 3) by omega]
      have h1 : toFpC (3 * (x1 * x1) + (p256 - 3)) = toFpC (3 * (x1 * x1)) + toFpC (p256 - 3) :=
        Fin.ext (by simp [toFpC, Fin.val_add])
      have h2 : toFpC (3 * (x1 * x1)) = toFpC 3 * (toFpC x1 * toFpC x1) :=
        Fin.ext (by simp [toFpC, Fin.val_mul])
      have h3 : toFpC (p256 - 3) = -toFpC 3 := by decide
      rw [h1, h2, h3]
      grobner
    rw [hL, hlamFp, hR, ← h2y]
    grobner
  exact ⟨x3, y3, hx3Lt, hy3Lt, h2Eq', xyzzDbl_representsAff hrep hy1Nz hlam
    (Nat.mod_eq_of_lt hx3Lt) (Nat.mod_eq_of_lt hy3Lt)⟩

private theorem affAdd_distinct_params {a b : Int} {x1 y1 x2 y2 : Nat}
    (h1 : p256AffZMul a G_aff = .pt x1 y1) (h2 : p256AffZMul b G_aff = .pt x2 y2)
    (hadd : (a + b) % (n256 : Int) ≠ 0) (hsub : (a - b) % (n256 : Int) ≠ 0) :
    x1 % p256 ≠ x2 % p256 ∧
    let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
    let x3 := fpSub (fpSub (fpSqr lam) x1) x2
    let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
    x3 < p256 ∧ y3 < p256 ∧
    p256AffZMul (a + b) G_aff = .pt x3 y3 ∧
    (p256 : Int) ∣ ((x2 : Int) - (x1 : Int)) * (lam : Int) - ((y2 : Int) - (y1 : Int)) ∧
    (p256 : Int) ∣ (x3 : Int) - ((lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)) ∧
    (p256 : Int) ∣ (y3 : Int) - ((lam : Int) * ((x1 : Int) - (x3 : Int)) - (y1 : Int)) := by
  have hxModNe : x1 % p256 ≠ x2 % p256 := p256AffZMul_G_x_ne h1 h2 hadd hsub
  have hEq : p256AffZMul (a + b) G_aff =
      let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
      let x3 := fpSub (fpSub (fpSqr lam) x1) x2
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      .pt x3 y3 := by
    rw [p256AffZMul_add G_onCurve, h1, h2]
    unfold p256AffAdd
    simp only [hxModNe, ↓reduceIte]
  let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
  let x3 := fpSub (fpSub (fpSqr lam) x1) x2
  let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
  have hdxNz : fpSub x2 x1 % p256 ≠ 0 := by
    intro h0
    have hEqF : toFpC (fpSub x2 x1) = (0 : FpC) := toFpC_eq_iff.mpr (by simpa using h0)
    rw [toFpC_sub] at hEqF
    have hEqX : toFpC x2 = toFpC x1 := by grobner
    exact hxModNe (toFpC_eq_iff.mp hEqX).symm
  have hinv := toFpC_inv_mul hdxNz
  have hlamFp : toFpC (fpSub x2 x1) * toFpC lam = toFpC (fpSub y2 y1) := by
    dsimp only [lam]
    rw [toFpC_mul]
    grobner
  have hlamDvd : (p256 : Int) ∣ ((x2 : Int) - (x1 : Int)) * (lam : Int) - ((y2 : Int) -
    (y1 : Int)) := by
    apply toFpC_int_dvd
    have hmulEq : (fpSub x2 x1 * lam) % p256 = fpSub y2 y1 % p256 := by
      rw [← toFpC_eq_iff]
      have h1' : toFpC (fpSub x2 x1 * lam) = toFpC (fpSub x2 x1) * toFpC lam :=
        Fin.ext (by simp [toFpC, Fin.val_mul])
      rw [h1', hlamFp]
    have hI : (((fpSub x2 x1 : Nat) : Int) * (lam : Int)) % (p256 : Int) =
        ((fpSub y2 y1 : Nat) : Int) % (p256 : Int) := by exact_mod_cast hmulEq
    rw [Int.mul_emod, ← fpSub_int_emod x2 x1, ← Int.mul_emod, hI, fpSub_int_emod y2 y1]
  have hx3Dvd : (p256 : Int) ∣ (x3 : Int) - ((lam : Int) ^ 2 - (x1 : Int) - (x2 : Int)) := by
    apply toFpC_int_dvd
    dsimp only [x3]
    rw [fpSub_int_emod, Int.sub_emod, fpSub_int_emod, Int.sub_emod ((fpSqr lam : Nat) : Int),
      fpSqr_int_emod, ← Int.sub_emod ((lam : Int) ^ 2), ← Int.sub_emod]
  have hy3Dvd : (p256 : Int) ∣ (y3 : Int) - ((lam : Int) * ((x1 : Int) - (x3 : Int)) -
    (y1 : Int)) := by
    apply toFpC_int_dvd
    dsimp only [y3]
    rw [fpSub_int_emod, Int.sub_emod, fpMul_int_emod, Int.mul_emod, fpSub_int_emod,
      ← Int.mul_emod, ← Int.sub_emod]
  exact ⟨hxModNe, Nat.mod_lt _ p256_pos, Nat.mod_lt _ p256_pos, hEq, hlamDvd, hx3Dvd, hy3Dvd⟩

theorem xyzzMadd_aff_step {P : XyzzPt} {a b : Int} {x1 y1 x2 y2 : Nat}
    (hrep : P.representsAff x1 y1)
    (h1 : p256AffZMul a G_aff = .pt x1 y1) (h2 : p256AffZMul b G_aff = .pt x2 y2)
    (hadd : (a + b) % (n256 : Int) ≠ 0) (hsub : (a - b) % (n256 : Int) ≠ 0) :
    ∃ x3 y3, x3 < p256 ∧ y3 < p256 ∧
      p256AffZMul (a + b) G_aff = .pt x3 y3 ∧ (xyzzMadd P x2 y2).representsAff x3 y3 := by
  have h := affAdd_distinct_params h1 h2 hadd hsub
  exact ⟨_, _, h.2.1, h.2.2.1, h.2.2.2.1,
    xyzzMadd_representsAff hrep h.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩

theorem xyzzMmadd_aff_step {a b : Int} {x1 y1 x2 y2 : Nat}
    (h1 : p256AffZMul a G_aff = .pt x1 y1) (h2 : p256AffZMul b G_aff = .pt x2 y2)
    (hadd : (a + b) % (n256 : Int) ≠ 0) (hsub : (a - b) % (n256 : Int) ≠ 0) :
    ∃ x3 y3, x3 < p256 ∧ y3 < p256 ∧
      p256AffZMul (a + b) G_aff = .pt x3 y3 ∧ (xyzzMmadd x1 y1 x2 y2).representsAff x3 y3 := by
  have h := affAdd_distinct_params h1 h2 hadd hsub
  exact ⟨_, _, h.2.1, h.2.2.1, h.2.2.2.1,
    xyzzMmadd_representsAff h.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
