/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath

/-!
# Complete Abelian Group Law on NIST P-256 `AffPt` (`P256.XyzzKg1Bio.GroupLaw`)

Zero-Kraken-TCB, zero-hypothesis (`<= std3`) proof of the complete Abelian group law
(`p256AffAdd`, `p256AffNeg`, `p256AffNMul`, `p256AffZMul`, `p256AffAdd_assoc`) on
`FiatCrypto.P256Ecc.AffPt` via native `Fin p256` `grobner`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

/-! ## 1. Native `Fin p256` Prime-Field Bridge (`grobner`-Ready) -/

private local instance : NeZero p256 := ⟨p256_ne_zero⟩
private abbrev Fp := Fin p256

private noncomputable def toFp (n : Nat) : Fp := Fin.ofNat p256 n

private theorem toFp_val (n : Nat) : (toFp n).val = n % p256 := by
  simp [toFp]

private theorem toFp_eq_iff {a b : Nat} : toFp a = toFp b ↔ a % p256 = b % p256 :=
  ⟨fun h => by simpa [toFp] using congrArg Fin.val h,
   fun h => Fin.ext (by simpa [toFp] using h)⟩

private theorem toFp_add (a b : Nat) : toFp (fpAdd a b) = toFp a + toFp b :=
  Fin.ext (by simp [toFp, fpAdd, Fin.val_add])

private theorem toFp_sub (a b : Nat) : toFp (fpSub a b) = toFp a - toFp b :=
  Fin.ext (by
    simp only [toFp, fpSub, Fin.val_ofNat, Fin.val_sub]
    rw [Nat.mod_mod, Nat.add_comm])

private theorem toFp_opp (a : Nat) : toFp (fpOpp a) = -toFp a :=
  Fin.ext (by
    simp only [toFp, fpOpp, Fin.val_ofNat, Fin.val_neg]
    rw [Nat.mod_mod]
    by_cases h : a % p256 = 0
    · simp [h, Fin.ext_iff]
    · have hne : Fin.ofNat p256 a ≠ 0 := fun h0 => h (by simpa using congrArg Fin.val h0)
      have hlt : p256 - a % p256 < p256 := by omega
      simp [hne, Nat.mod_eq_of_lt hlt])

private theorem toFp_mul (a b : Nat) : toFp (fpMul a b) = toFp a * toFp b :=
  Fin.ext (by simp [toFp, fpMul, Fin.val_mul])

private theorem toFp_sqr (a : Nat) : toFp (fpSqr a) = toFp a * toFp a :=
  toFp_mul a a

private theorem toFp_a256 : toFp a256 = (-3 : Fp) := by decide
private theorem toFp_3 : toFp 3 = (3 : Fp) := by decide
private theorem fp_two_ne_zero : (2 : Fp) ≠ 0 := by decide

private theorem isPrime_dvd_mul' {p a b : Nat} (hp : Boot0.IsPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left hd)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

private theorem fp_mul_eq_zero {a b : Fp} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have h0 : (a.val * b.val) % p256 = 0 := congrArg Fin.val h
  rcases isPrime_dvd_mul' p256_isPrime (Nat.dvd_of_mod_eq_zero h0) with ha | hb
  · exact Or.inl (Fin.ext (by rw [← Nat.mod_eq_of_lt a.isLt]; exact Nat.mod_eq_zero_of_dvd ha))
  · exact Or.inr (Fin.ext (by rw [← Nat.mod_eq_of_lt b.isLt]; exact Nat.mod_eq_zero_of_dvd hb))

private theorem fp_cancel_left {c a b : Fp} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have hz : c * (a - b) = 0 := by grobner
  rcases fp_mul_eq_zero hz with hc0 | hab
  · exact absurd hc0 hc
  · grobner

private theorem fp_cancel_right {c a b : Fp} (hc : c ≠ 0) (h : a * c = b * c) : a = b :=
  fp_cancel_left hc (by grobner)

private theorem toFp_fpInv_mul {a : Nat} (ha : toFp a ≠ 0) : toFp (fpInv a) * toFp a = 1 := by
  have hnd : ¬ p256 ∣ a := fun hd => ha (Fin.ext (by simp [toFp, Nat.mod_eq_zero_of_dvd hd]))
  have hflt := Boot0.fermat_little p256_isPrime hnd
  apply Fin.ext
  simp only [toFp, fpInv, Fin.val_mul, Fin.val_ofNat]
  rw [Nat.mod_mod]
  calc (a ^ (p256 - 2) % p256 * (a % p256)) % p256
      = (a ^ (p256 - 2) * a) % p256 := (Nat.mul_mod ..).symm
    _ = a ^ (p256 - 1) % p256 := by rw [← Nat.pow_succ, show (p256 - 2).succ = p256 - 1 by decide]
    _ = 1 := hflt
    _ = (1 : Fp).val := by decide

private theorem onCurve_iff_fp {x y : Nat} (hx : x < p256) (hy : y < p256) :
    AffPt.onCurve (.pt x y) ↔
      toFp y * toFp y = toFp x * toFp x * toFp x - 3 * toFp x + toFp b256 := by
  have hR : toFp (fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256) =
      toFp x * toFp x * toFp x - 3 * toFp x + toFp b256 := by
    rw [toFp_add, toFp_add, toFp_mul, toFp_sqr, toFp_mul, toFp_a256]
    grobner
  constructor
  · intro h
    rw [← hR, ← toFp_sqr, h.2.2]
  · intro h
    refine ⟨hx, hy, ?_⟩
    have hEq : fpSqr y % p256 = fpAdd (fpAdd (fpMul (fpSqr x) x) (fpMul a256 x)) b256 % p256 :=
      toFp_eq_iff.mp (by rw [toFp_sqr, hR]; exact h)
    rwa [Nat.mod_eq_of_lt (fpSqr_lt _), Nat.mod_eq_of_lt (fpAdd_lt _ _)] at hEq

@[expose] public section

/-! ## 2. Affine NIST P-256 Group Operations (`p256AffNeg`, `p256AffAdd`, `p256AffZMul`) -/

/-- Affine negation on NIST P-256 (`O ↦ O`, `(x, y) ↦ (x, -y mod p256)`). -/
noncomputable def p256AffNeg : AffPt → AffPt
  | .inf => .inf
  | .pt x y => .pt (x % p256) (fpOpp y)

/-- Affine chord-and-tangent addition on NIST P-256 (`E(𝔽_{p256})`). -/
noncomputable def p256AffAdd : AffPt → AffPt → AffPt
  | .inf, Q => Q
  | P, .inf => P
  | .pt x1 y1, .pt x2 y2 =>
    if x1 % p256 = x2 % p256 then
      if (y1 + y2) % p256 = 0 then .inf
      else
        let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
        let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
        let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
        .pt x3 y3
    else
      let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
      let x3 := fpSub (fpSub (fpSqr lam) x1) x2
      let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
      .pt x3 y3

/-- Natural-number scalar multiplication `[n]P` on `AffPt`. -/
noncomputable def p256AffNMul : Nat → AffPt → AffPt
  | 0, _ => .inf
  | n + 1, P => p256AffAdd (p256AffNMul n P) P

/-- Integer scalar multiplication `[z]P` on `AffPt`. -/
noncomputable def p256AffZMul (z : Int) (P : AffPt) : AffPt :=
  if 0 ≤ z then p256AffNMul z.toNat P else p256AffNeg (p256AffNMul (-z).toNat P)

/-- Project a Jacobian point to its canonical `AffPt` (`Z % p256 = 0 ↦ .inf`). -/
noncomputable def jacToAff (P : JacPt) : AffPt :=
  if P.Z % p256 = 0 then .inf else .pt (jacToAffPair P).1 (jacToAffPair P).2

end

/-! ## 3. Abelian Group Law on `E(𝔽_{p256})` (`p256AffAdd_assoc` via `Fin p256` `grobner`) -/

private theorem fp_step_alg {X1 Y1 X2 Y2 B L X3 Y3 : Fp}
    (hc1 : Y1 * Y1 = X1 * X1 * X1 - 3 * X1 + B)
    (h1a : (X2 - X1) * L = Y2 - Y1)
    (h1b : (Y1 + Y2) * L = X1 * X1 + X1 * X2 + X2 * X2 - 3)
    (hxM : X3 = L * L - X1 - X2)
    (hyM : Y3 = L * (X1 - X3) - Y1) :
    2 * Y2 * L = L * L * (X2 - X1) + (X1 * X1 + X1 * X2 + X2 * X2 - 3) ∧
    Y3 = L * (X2 - X3) - Y2 ∧
    Y3 * Y3 = X3 * X3 * X3 - 3 * X3 + B := by
  refine ⟨?_, ?_, ?_⟩
  · clear hc1 hxM hyM
    grobner
  · clear hc1 h1b hxM
    grobner
  · subst hxM hyM
    grobner

private theorem p256AffAdd_step {x1 y1 x2 y2 : Nat}
    (h1 : AffPt.onCurve (.pt x1 y1)) (h2 : AffPt.onCurve (.pt x2 y2))
    (hni : ¬ (toFp x1 = toFp x2 ∧ toFp y1 + toFp y2 = 0)) :
    ∃ x3 y3 : Nat, ∃ l : Fp,
      p256AffAdd (.pt x1 y1) (.pt x2 y2) = .pt x3 y3 ∧ x3 < p256 ∧ y3 < p256 ∧
      (toFp x2 - toFp x1) * l = toFp y2 - toFp y1 ∧
      (toFp y1 + toFp y2) * l = toFp x1 * toFp x1 + toFp x1 * toFp x2 + toFp x2 * toFp x2 - 3 ∧
      2 * toFp y2 * l = l * l * (toFp x2 - toFp x1) +
        (toFp x1 * toFp x1 + toFp x1 * toFp x2 + toFp x2 * toFp x2 - 3) ∧
      toFp x3 = l * l - toFp x1 - toFp x2 ∧
      toFp y3 = l * (toFp x1 - toFp x3) - toFp y1 ∧
      toFp y3 = l * (toFp x2 - toFp x3) - toFp y2 ∧
      AffPt.onCurve (.pt x3 y3) := by
  have hc1 := (onCurve_iff_fp h1.1 h1.2.1).mp h1
  have hc2 := (onCurve_iff_fp h2.1 h2.2.1).mp h2
  by_cases hx : x1 % p256 = x2 % p256
  · have hxe : toFp x1 = toFp x2 := toFp_eq_iff.mpr hx
    have hyne : (y1 + y2) % p256 ≠ 0 := fun h0 =>
      hni ⟨hxe, by rw [← toFp_add]; exact toFp_eq_iff.mpr (by simpa [fpAdd] using h0)⟩
    have hye : toFp y1 = toFp y2 := by
      rcases fp_mul_eq_zero (show (toFp y1 - toFp y2) * (toFp y1 + toFp y2) = 0 by grobner) with
        h | h
      · grobner
      · exact absurd ⟨hxe, h⟩ hni
    let lam := fpMul (fpSub (fpMul 3 (fpSqr x1)) 3) (fpInv (fpAdd y1 y1))
    let x3 := fpSub (fpSqr lam) (fpAdd x1 x1)
    let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
    have h2y_ne : toFp (fpAdd y1 y1) ≠ 0 := by
      rw [toFp_add]
      intro h
      exact hni ⟨hxe, by grobner⟩
    have hinv := toFp_fpInv_mul h2y_ne
    have hl : toFp lam = (3 * toFp x1 * toFp x1 - 3) * toFp (fpInv (fpAdd y1 y1)) := by
      rw [toFp_mul, toFp_sub, toFp_mul, toFp_sqr, toFp_3]
      grobner
    have h1a : (toFp x2 - toFp x1) * toFp lam = toFp y2 - toFp y1 := by grobner
    have h1b : (toFp y1 + toFp y2) * toFp lam =
        toFp x1 * toFp x1 + toFp x1 * toFp x2 + toFp x2 * toFp x2 - 3 := by
      have h2y : toFp (fpAdd y1 y1) = toFp y1 + toFp y2 := by
        rw [toFp_add]
        grobner
      rw [h2y] at hinv
      grobner
    have hxM : toFp x3 = toFp lam * toFp lam - toFp x1 - toFp x2 := by
      rw [toFp_sub, toFp_sqr, toFp_add]
      grobner
    have hyM : toFp y3 = toFp lam * (toFp x1 - toFp x3) - toFp y1 := by
      rw [toFp_sub, toFp_mul, toFp_sub]
    have ⟨h2y, hy2, hon⟩ := fp_step_alg hc1 h1a h1b hxM hyM
    exact ⟨x3, y3, toFp lam, by simp [p256AffAdd, hx, hyne, lam, x3, y3], fpSub_lt _ _,
      fpSub_lt _ _, h1a, h1b, h2y, hxM, hyM, hy2,
        (onCurve_iff_fp (fpSub_lt _ _) (fpSub_lt _ _)).mpr hon⟩
  · have hdx_ne : toFp (fpSub x2 x1) ≠ 0 := by
      rw [toFp_sub]
      intro h
      exact hx (toFp_eq_iff.mp (by grobner))
    have hinv := toFp_fpInv_mul hdx_ne
    let lam := fpMul (fpSub y2 y1) (fpInv (fpSub x2 x1))
    let x3 := fpSub (fpSub (fpSqr lam) x1) x2
    let y3 := fpSub (fpMul lam (fpSub x1 x3)) y1
    have hl : toFp lam = (toFp y2 - toFp y1) * toFp (fpInv (fpSub x2 x1)) := by
      rw [toFp_mul, toFp_sub]
    have h1a : (toFp x2 - toFp x1) * toFp lam = toFp y2 - toFp y1 := by
      rw [toFp_sub] at hinv
      grobner
    have h1b : (toFp y1 + toFp y2) * toFp lam =
        toFp x1 * toFp x1 + toFp x1 * toFp x2 + toFp x2 * toFp x2 - 3 :=
      fp_cancel_left (c :=
        toFp x2 - toFp x1) (by rw [toFp_sub] at hdx_ne; exact hdx_ne) (by grobner)
    have hxM : toFp x3 = toFp lam * toFp lam - toFp x1 - toFp x2 := by
      rw [toFp_sub, toFp_sub, toFp_sqr]
    have hyM : toFp y3 = toFp lam * (toFp x1 - toFp x3) - toFp y1 := by
      rw [toFp_sub, toFp_mul, toFp_sub]
    have ⟨h2y, hy2, hon⟩ := fp_step_alg hc1 h1a h1b hxM hyM
    exact ⟨x3, y3, toFp lam, by simp [p256AffAdd, hx, lam, x3, y3], fpSub_lt _ _, fpSub_lt _ _,
      h1a, h1b, h2y, hxM, hyM, hy2, (onCurve_iff_fp (fpSub_lt _ _) (fpSub_lt _ _)).mpr hon⟩

private theorem fp_assoc_generic (x1 x2 x3 y2 u v : Fp)
    (hu : 2 * y2 * u = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3))
    (hv : 2 * y2 * v = v * v * (x2 - x3) + (x2 * x2 + x2 * x3 + x3 * x3 - 3)) :
    let y1 := y2 - u * (x2 - x1)
    let y3 := y2 - v * (x2 - x3)
    let xS := u * u - x1 - x2
    let yS := -y2 + u * (x2 - xS)
    let xT := v * v - x2 - x3
    let yT := -y2 + v * (x2 - xT)
    let n3 := y3 - yS
    let d3 := x3 - xS
    let n4 := yT - y1
    let d4 := xT - x1
    let xL := n3 * n3 - (xS + x3) * d3 * d3
    let xM := n4 * n4 - (x1 + xT) * d4 * d4
    xL * d4 * d4 = xM * d3 * d3 ∧
    d3 * d3 * d4 * (n3 * xS - yS * d3) - d3 * d3 * d3 * (n4 * x1 - y1 * d4) -
      (n3 * d4 - n4 * d3) * xL = 0 := by
  dsimp only
  constructor <;> grobner

private theorem fp_assoc_neg_sameQ (x1 x2 y2 u v : Fp)
    (hu : 2 * y2 * u = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3))
    (hv : 2 * y2 * v = 3 * x2 * x2 - 3) (hxS : u * u - x1 - x2 = x2) :
    let y1 := y2 - u * (x2 - x1)
    let xT := v * v - x2 - x2
    let yT := -y2 + v * (x2 - xT)
    (2 * y2) * (2 * y2) * (xT - x1) = 0 ∧
    (2 * y2) * (2 * y2) * (2 * y2) * (yT + y1) = 0 := by
  dsimp only
  constructor <;> grobner

private theorem fp_assoc_S_eq_R (x1 x2 y2 u v : Fp)
    (hu : 2 * y2 * u = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3))
    (hv1 : (u * u - x1 - x2 - x2) * v = (-y2 + u * (x2 - (u * u - x1 - x2))) - y2) :
    let y1 := y2 - u * (x2 - x1)
    let x3 := u * u - x1 - x2
    let y3 := -y2 + u * (x2 - x3)
    let xT := v * v - x2 - x3
    let yT := -y2 + v * (x2 - xT)
    let n3 := 3 * x3 * x3 - 3
    let d3 := 2 * y3
    let n4 := yT - y1
    let d4 := xT - x1
    let xL := n3 * n3 - (x3 + x3) * d3 * d3
    let xM := n4 * n4 - (x1 + xT) * d4 * d4
    xL * d4 * d4 = xM * d3 * d3 ∧
    d3 * d3 * d4 * (n3 * x3 - y3 * d3) - d3 * d3 * d3 * (n4 * x1 - y1 * d4) -
      (n3 * d4 - n4 * d3) * xL = 0 := by
  dsimp only
  let w : Fp := 2 * y2
  have hw_eq : w = -(u * u - x1 - 2 * x2) * (v + u) := by
    dsimp only [w]
    clear hu
    grobner
  have huw : w * u = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3) := by
    dsimp only [w]
    exact hu
  have h1 : (let x3 := u * u - x1 - x2; let d3 := -w + 2 * u * (x2 - x3)
    let xT := v * v - x2 - x3; let n3 := 3 * x3 * x3 - 3
    let n4 := -w + v * (x2 - xT) + u * (x2 - x1); let d4 := xT - x1
    let xL := n3 * n3 - (x3 + x3) * d3 * d3; let xM := n4 * n4 - (x1 + xT) * d4 * d4
    xL * d4 * d4 = xM * d3 * d3 ∧
    d3 * d3 * d4 * (2 * n3 * x3 - d3 * d3) -
      d3 * d3 * d3 * (2 * n4 * x1 - (w - 2 * u * (x2 - x1)) * d4) -
      2 * (n3 * d4 - n4 * d3) * xL = 0) := by
    dsimp only
    rw [hw_eq] at huw ⊢
    clear hu hv1 hw_eq w y2
    constructor <;> grobner
  refine ⟨?_, ?_⟩
  · have h1a := h1.1
    clear h1 hu hv1 hw_eq huw
    dsimp only [w] at h1a
    grobner
  · have h2e : 2 * (let y1 := y2 - u * (x2 - x1)
      let x3 := u * u - x1 - x2; let y3 := -y2 + u * (x2 - x3)
      let xT := v * v - x2 - x3; let yT := -y2 + v * (x2 - xT)
      let n3 := 3 * x3 * x3 - 3; let d3 := 2 * y3
      let n4 := yT - y1; let d4 := xT - x1
      let xL := n3 * n3 - (x3 + x3) * d3 * d3
      d3 * d3 * d4 * (n3 * x3 - y3 * d3) - d3 * d3 * d3 * (n4 * x1 - y1 * d4) -
        (n3 * d4 - n4 * d3) * xL) = 0 := by
      have h1b := h1.2
      clear h1 hu hv1 hw_eq huw
      dsimp only [w] at h1b
      grobner
    exact fp_cancel_left fp_two_ne_zero (h2e.trans (by grobner))

private theorem fp_assoc_2torsion (x1 x2 u : Fp)
    (hu : 0 = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3)) :
    let y1 := -u * (x2 - x1)
    let x3 := u * u - x1 - x2
    let y3 := u * (x2 - x3)
    let n3 := 3 * x3 * x3 - 3
    let d3 := 2 * y3
    let n4 := 3 * x1 * x1 - 3
    let d4 := 2 * y1
    let xL := n3 * n3 - (x3 + x3) * d3 * d3
    let xM := n4 * n4 - (x1 + x1) * d4 * d4
    xL * d4 * d4 = xM * d3 * d3 ∧
    d3 * d3 * d4 * (n3 * x3 - y3 * d3) - d3 * d3 * d3 * (n4 * x1 - y1 * d4) -
      (n3 * d4 - n4 * d3) * xL = 0 := by
  dsimp only
  constructor <;> grobner

private theorem fp_pt_eq_of_nd {xS yS x3 x1 y1 xT n3 d3 n4 d4 l3 l4 xL yL xM yM : Fp}
    (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0)
    (hl3 : d3 * l3 = n3) (hl4 : d4 * l4 = n4)
    (hxL : xL = l3 * l3 - xS - x3) (hyL : yL = l3 * (xS - xL) - yS)
    (hxM : xM = l4 * l4 - x1 - xT) (hyM : yM = l4 * (x1 - xM) - y1)
    (hX : (n3 * n3 - (xS + x3) * d3 * d3) * d4 * d4 =
      (n4 * n4 - (x1 + xT) * d4 * d4) * d3 * d3)
    (hY : d3 * d3 * d4 * (n3 * xS - yS * d3) - d3 * d3 * d3 * (n4 * x1 - y1 * d4) -
      (n3 * d4 - n4 * d3) * (n3 * n3 - (xS + x3) * d3 * d3) = 0) :
    xL = xM ∧ yL = yM := by
  have hxEq : xL = xM := by
    have h1 : xL * (d3 * d3 * (d4 * d4)) = xM * (d3 * d3 * (d4 * d4)) := by
      have hL1 : d3 * d3 * xL = n3 * n3 - (xS + x3) * d3 * d3 := by
        clear hX hY hl4 hxM hyM hyL
        grobner
      have hM1 : d4 * d4 * xM = n4 * n4 - (x1 + xT) * d4 * d4 := by
        clear hX hY hl3 hxL hyL hyM hL1
        grobner
      clear hl3 hl4 hxL hxM hyL hyM hY
      grobner
    have hne : d3 * d3 * (d4 * d4) ≠ 0 := fun h => by
      rcases fp_mul_eq_zero h with h1 | h2
      · rcases fp_mul_eq_zero h1 with h | h <;> exact hd3 h
      · rcases fp_mul_eq_zero h2 with h | h <;> exact hd4 h
    exact fp_cancel_right hne h1
  refine ⟨hxEq, ?_⟩
  subst hxEq
  have h1 : (yL - yM) * (d3 * d3 * d3 * d4) = 0 := by
    have hL1 : d3 * d3 * xL = n3 * n3 - (xS + x3) * d3 * d3 := by
      clear hX hY hl4 hxM hyM hyL
      grobner
    have hL2 : d3 * yL = n3 * (xS - xL) - yS * d3 := by
      clear hX hY hl4 hxL hxM hyM hL1
      grobner
    have hM2 : d4 * yM = n4 * (x1 - xL) - y1 * d4 := by
      clear hX hY hl3 hxL hxM hyL hL1 hL2
      grobner
    clear hX hl3 hl4 hxL hxM hyL hyM
    grobner
  have hne : d3 * d3 * d3 * d4 ≠ 0 := fun h => by
    rcases fp_mul_eq_zero h with h1 | h2
    · rcases fp_mul_eq_zero h1 with h1 | h2
      · rcases fp_mul_eq_zero h1 with h | h <;> exact hd3 h
      · exact hd3 h2
    · exact hd4 h2
  have hz : yL - yM = 0 := fp_cancel_right hne (h1.trans (by grobner))
  grobner

public section

theorem p256AffNeg_onCurve {P : AffPt} (hP : P.onCurve) : (p256AffNeg P).onCurve := by
  cases P with
  | inf => trivial
  | pt x y =>
    have hc := (onCurve_iff_fp hP.1 hP.2.1).mp hP
    refine (onCurve_iff_fp (Nat.mod_lt _ p256_pos) (fpOpp_lt _)).mpr ?_
    rw [Nat.mod_eq_of_lt hP.1, toFp_opp]
    grobner

theorem p256AffAdd_onCurve {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    (p256AffAdd P Q).onCurve := by
  cases P with
  | inf => exact hQ
  | pt x1 y1 =>
    cases Q with
    | inf => exact hP
    | pt x2 y2 =>
      by_cases hni : toFp x1 = toFp x2 ∧ toFp y1 + toFp y2 = 0
      · have hx : x1 % p256 = x2 % p256 := toFp_eq_iff.mp hni.1
        have hy : (y1 + y2) % p256 = 0 := by
          have := toFp_eq_iff.mp (by rw [toFp_add]; exact hni.2 : toFp (fpAdd y1 y2) = toFp 0)
          simpa [fpAdd] using this
        simp [p256AffAdd, hx, hy, AffPt.onCurve]
      · obtain ⟨_, _, _, hR, _, _, _, _, _, _, _, _, hon⟩ := p256AffAdd_step hP hQ hni
        rwa [hR]

theorem p256AffNeg_neg {P : AffPt} (hP : P.onCurve) : p256AffNeg (p256AffNeg P) = P := by
  cases P with
  | inf => rfl
  | pt x y =>
    simp only [p256AffNeg, Nat.mod_eq_of_lt hP.1, AffPt.pt.injEq, true_and]
    have h := toFp_eq_iff.mp (by rw [toFp_opp, toFp_opp]; grobner : toFp (fpOpp (fpOpp y)) = toFp y)
    rwa [Nat.mod_eq_of_lt (fpOpp_lt _), Nat.mod_eq_of_lt hP.2.1] at h

theorem p256AffAdd_inf_left (P : AffPt) : p256AffAdd .inf P = P := rfl
theorem p256AffAdd_inf_right (P : AffPt) : p256AffAdd P .inf = P := by cases P <;> rfl

theorem p256AffAdd_neg_right {P : AffPt} (hP : P.onCurve) :
    p256AffAdd P (p256AffNeg P) = .inf := by
  cases P with
  | inf => rfl
  | pt x y =>
    simp only [p256AffNeg, p256AffAdd, Nat.mod_mod, ↓reduceIte]
    have h0 : (y + fpOpp y) % p256 = 0 := by
      have hfp : toFp (fpAdd y (fpOpp y)) = toFp 0 := by
        rw [toFp_add, toFp_opp]
        change toFp y + -toFp y = 0
        grobner
      simpa [fpAdd] using toFp_eq_iff.mp hfp
    simp [h0]

theorem p256AffAdd_comm {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    p256AffAdd P Q = p256AffAdd Q P := by
  cases P with
  | inf => simp [p256AffAdd_inf_left, p256AffAdd_inf_right]
  | pt x1 y1 =>
    cases Q with
    | inf => simp [p256AffAdd_inf_left, p256AffAdd_inf_right]
    | pt x2 y2 =>
      by_cases hni : toFp x1 = toFp x2 ∧ toFp y1 + toFp y2 = 0
      · have hx : x1 % p256 = x2 % p256 := toFp_eq_iff.mp hni.1
        have hy : (y1 + y2) % p256 = 0 := by
          have := toFp_eq_iff.mp (by rw [toFp_add]; exact hni.2 : toFp (fpAdd y1 y2) = toFp 0)
          simpa [fpAdd] using this
        simp [p256AffAdd, hx, Nat.add_comm y2 y1, hy]
      · have hni' : ¬ (toFp x2 = toFp x1 ∧ toFp y2 + toFp y1 = 0) := fun h =>
          hni ⟨h.1.symm, by grobner⟩
        obtain ⟨x3, y3, l1, hR1, hx3, hy3, h1a, h1b, _, hx1, _, hy1', _⟩ :=
          p256AffAdd_step hP hQ hni
        obtain ⟨x3', y3', l2, hR2, hx3', hy3', h2a, h2b, _, hx2, hy2, _, _⟩ :=
          p256AffAdd_step hQ hP hni'
        have hl : l1 = l2 := by
          by_cases hdx : toFp x2 - toFp x1 = 0
          · have hyn : toFp y1 + toFp y2 ≠ 0 := fun h => hni ⟨by grobner, h⟩
            exact fp_cancel_left hyn (by grobner)
          · exact fp_cancel_left hdx (by grobner)
        have hxeq : x3 = x3' := by
          have := toFp_eq_iff.mp (show toFp x3 = toFp x3' by grobner)
          rwa [Nat.mod_eq_of_lt hx3, Nat.mod_eq_of_lt hx3'] at this
        have hyeq : y3 = y3' := by
          have hxf : toFp x3 = toFp x3' := congrArg toFp hxeq
          have := toFp_eq_iff.mp (show toFp y3 = toFp y3' by grobner)
          rwa [Nat.mod_eq_of_lt hy3, Nat.mod_eq_of_lt hy3'] at this
        rw [hR1, hR2, hxeq, hyeq]

private theorem fp_eq_zero_of_mul_two {a : Fp} (h : 2 * a = 0) : a = 0 :=
  fp_cancel_left fp_two_ne_zero (h.trans (by grobner))

private theorem fp_mul_zero_cancel_l {c a : Fp} (hc : c ≠ 0) (h : c * a = 0) : a = 0 :=
  fp_cancel_left hc (h.trans (by grobner))

private theorem fp_add_neg_zero {y1 y2 : Nat} (h : toFp y1 + toFp y2 = 0) :
    (y1 + y2) % p256 = 0 := by
  have h1 : toFp (fpAdd y1 y2) = toFp 0 := by
    rw [toFp_add]
    exact h.trans (by decide)
  simpa [fpAdd] using toFp_eq_iff.mp h1

private theorem fp_pt_eq_neg {x1 y1 x2 y2 : Nat}
    (h1 : AffPt.onCurve (.pt x1 y1)) (h2 : AffPt.onCurve (.pt x2 y2))
    (hx : toFp x1 = toFp x2) (hy : toFp y1 + toFp y2 = 0) :
    AffPt.pt x2 y2 = p256AffNeg (.pt x1 y1) := by
  have hxe := toFp_eq_iff.mp hx
  have hye := toFp_eq_iff.mp (by rw [toFp_opp]; grobner : toFp y2 = toFp (fpOpp y1))
  rw [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hxe
  rw [Nat.mod_eq_of_lt h2.2.1, Nat.mod_eq_of_lt (fpOpp_lt _)] at hye
  simp [p256AffNeg, ← hxe, hye, Nat.mod_eq_of_lt h1.1]

private theorem fp_b256_sq_ne4 : toFp b256 * toFp b256 ≠ 4 := by decide

private theorem fp_nonsing_contra {X B : Fp}
    (h1 : 0 = X * X * X - 3 * X + B) (h2 : 3 * X * X - 3 = 0) : B * B = 4 := by
  have hx2 : X * X = 1 := by
    have h3 : (3 : Fp) ≠ 0 := by decide
    have h3m : 3 * (X * X - 1) = 0 := by
      clear h1
      grobner
    have := fp_mul_zero_cancel_l h3 h3m
    grobner
  clear h2
  grobner

private theorem fp_neg_cancel_alg {x1 y1 x2 y2 xS yS u : Fp}
    (_hc1 : y1 * y1 = x1 * x1 * x1 - 3 * x1 + toFp b256)
    (hc2 : y2 * y2 = x2 * x2 * x2 - 3 * x2 + toFp b256)
    (hua : (x2 - x1) * u = y2 - y1)
    (hub : (y1 + y2) * u = x1 * x1 + x1 * x2 + x2 * x2 - 3)
    (hxS : xS = u * u - x1 - x2) (hyS2 : yS = u * (x2 - xS) - y2)
    (_hni : ¬ (x1 = x2 ∧ y1 + y2 = 0)) :
    ¬ (xS = x2 ∧ yS + (-y2) = 0) := by
  rintro ⟨hxE, hyE⟩
  have hy20 : y2 = 0 := fp_eq_zero_of_mul_two (by clear _hc1 hc2 hua hub hxS _hni; grobner)
  have h2 : 2 * y2 * u = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3) := by
    clear _hc1 hc2 hxS hyS2 hxE hyE hy20 _hni
    grobner
  have h3x : 3 * x2 * x2 - 3 = 0 := by
    clear _hc1 hc2 hua hub hyS2 hyE _hni
    grobner
  rw [hy20, show (0 : Fp) * 0 = 0 by grobner] at hc2
  exact fp_b256_sq_ne4 (fp_nonsing_contra hc2 h3x)

theorem p256AffAdd_neg_cancel {P Q : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) :
    p256AffAdd (p256AffAdd P Q) (p256AffNeg Q) = P := by
  cases P with
  | inf => exact p256AffAdd_neg_right hQ
  | pt x1 y1 =>
    cases Q with
    | inf => simp [p256AffNeg, p256AffAdd_inf_right]
    | pt x2 y2 =>
      by_cases hni : toFp x1 = toFp x2 ∧ toFp y1 + toFp y2 = 0
      · have hQneg := fp_pt_eq_neg hP hQ hni.1 hni.2
        rw [hQneg, p256AffAdd_neg_right hP, p256AffAdd_inf_left, p256AffNeg_neg hP]
      · obtain ⟨xS, yS, u, hS, hxS, hyS, hua, hub, hu2, hxSe, hySe, hySe2, hSon⟩ :=
          p256AffAdd_step hP hQ hni
        rw [hS]
        have hQn : (p256AffNeg (.pt x2 y2)).onCurve := p256AffNeg_onCurve hQ
        simp only [p256AffNeg, Nat.mod_eq_of_lt hQ.1] at hQn ⊢
        have hni2_fp : ¬ (toFp xS = toFp x2 ∧ toFp yS + -toFp y2 = 0) :=
          fp_neg_cancel_alg ((onCurve_iff_fp hP.1 hP.2.1).mp hP)
            ((onCurve_iff_fp hQ.1 hQ.2.1).mp hQ) hua hub hxSe hySe2 hni
        have hni2 : ¬ (toFp xS = toFp x2 ∧ toFp yS + toFp (fpOpp y2) = 0) := by
          rw [toFp_opp]
          exact hni2_fp
        obtain ⟨xR, yR, w, hR, hxR, hyR, hwa, hwb, _, hxRe, hyRe, _, _⟩ :=
          p256AffAdd_step hSon hQn hni2
        rw [hR]
        rw [toFp_opp] at hwa hwb
        have hw : w = -u := by
          by_cases hdx : toFp x2 - toFp xS = 0
          · have hyn : toFp yS + -toFp y2 ≠ 0 := fun h => hni2_fp ⟨by grobner, h⟩
            have h2 : (toFp yS + -toFp y2) * (-u) =
                toFp xS * toFp xS + toFp xS * toFp x2 + toFp x2 * toFp x2 - 3 := by
              clear hP hQ hS hSon hQn hR hwa hwb hxRe hyRe hua hub hySe
              grobner
            exact fp_cancel_left hyn (hwb.trans h2.symm)
          · exact fp_cancel_left hdx (by
              clear hP hQ hS hSon hQn hR hwb hxRe hyRe hua hub hu2 hxSe hySe; grobner)
        have hxeq : xR = x1 := by
          have := toFp_eq_iff.mp (show toFp xR = toFp x1 by
            clear hP hQ hS hSon hQn hR hwa hwb hyRe hua hub hu2 hySe hySe2; grobner)
          rwa [Nat.mod_eq_of_lt hxR, Nat.mod_eq_of_lt hP.1] at this
        have hyeq : yR = y1 := by
          have hxf : toFp xR = toFp x1 := congrArg toFp hxeq
          have := toFp_eq_iff.mp (show toFp yR = toFp y1 by
            clear hP hQ hS hSon hQn hR hwa hwb hxRe hua hub hu2 hxSe hySe2; grobner)
          rwa [Nat.mod_eq_of_lt hyR, Nat.mod_eq_of_lt hP.2.1] at this
        rw [hxeq, hyeq]

private theorem fp_assoc_S_negR_dir {a1 b1 a2 b2 a3 b3 aS bS aT bT uu vv : Fp}
    (eua : (a2 - a1) * uu = b2 - b1)
    (eu2 : 2 * b2 * uu = uu * uu * (a2 - a1) + (a1 * a1 + a1 * a2 + a2 * a2 - 3))
    (exS : aS = uu * uu - a1 - a2) (eyS : bS = uu * (a2 - aS) - b2)
    (eva : (a3 - a2) * vv = b3 - b2)
    (evb : (b2 + b3) * vv = a2 * a2 + a2 * a3 + a3 * a3 - 3)
    (exT : aT = vv * vv - a2 - a3) (eyT : bT = vv * (a2 - aT) - b2)
    (hnqr : ¬ (a2 = a3 ∧ b2 + b3 = 0))
    (h : aS = a3 ∧ bS + b3 = 0) : a1 = aT ∧ b1 + bT = 0 := by
  rcases h with ⟨hxa, hya⟩
  by_cases h23 : a3 - a2 = 0
  · have h2b2 : 2 * b2 ≠ 0 := by
      intro h0
      have hb20 : b2 = 0 := fp_eq_zero_of_mul_two h0
      have hb30 : b3 = 0 := by
        clear eua eu2 exS eyS evb exT eyT hnqr hxa hya
        grobner
      exact hnqr ⟨by grobner, by grobner⟩
    have hvv : 2 * b2 * vv = 3 * a2 * a2 - 3 := by
      clear eua eu2 exS eyS exT eyT hnqr hxa hya
      grobner
    have ⟨hx0, hy0⟩ := fp_assoc_neg_sameQ a1 a2 b2 uu vv eu2 hvv (by
      clear eua eu2 eyS eva evb exT eyT hnqr hya h2b2 hvv; grobner)
    have h2sq : (2 * b2) * (2 * b2) ≠ 0 := fun hz => by
      rcases fp_mul_eq_zero hz with h | h <;> exact h2b2 h
    have h2cu : (2 * b2) * (2 * b2) * (2 * b2) ≠ 0 := fun hz => by
      rcases fp_mul_eq_zero hz with h | h
      · exact h2sq h
      · exact h2b2 h
    have hxt : vv * vv - a2 - a2 - a1 = 0 := fp_mul_zero_cancel_l h2sq hx0
    have hyt : (-b2 + vv * (a2 - (vv * vv - a2 - a2))) + (b2 - uu * (a2 - a1)) = 0 :=
      fp_mul_zero_cancel_l h2cu hy0
    exact ⟨by
             clear eua eu2 exS eyS eva evb eyT hnqr hxa hya h2b2 hvv hx0 hy0 h2sq h2cu hyt
             grobner,
           by clear eu2 exS eyS eva evb hnqr hxa hya h2b2 hvv hx0 hy0 h2sq h2cu hxt; grobner⟩
  · have huv : vv = uu := fp_cancel_left h23 (by
      clear eua eu2 exS evb exT eyT hnqr; grobner)
    exact ⟨by clear eua eu2 eyS eva evb eyT hnqr hya; grobner,
           by clear eu2 eva evb hnqr hya; grobner⟩

private theorem fp_eq_of_sub0 {a b : Fp} (h : a - b = 0) : a = b := by grobner

private theorem fp_assoc_case_2tor {x1 y1 x2 y2 x3 y3 xS yS xT yT u v l3 l4 xL yL xM yM : Fp}
    (hua : (x2 - x1) * u = y2 - y1)
    (hu2 : 2 * y2 * u = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3))
    (hxS : xS = u * u - x1 - x2) (hyS2 : yS = u * (x2 - xS) - y2)
    (hva : (x3 - x2) * v = y3 - y2) (hxT : xT = v * v - x2 - x3) (hyT2 : yT = v * (x2 - xT) - y2)
    (hl3b : (yS + y3) * l3 = xS * xS + xS * x3 + x3 * x3 - 3)
    (hxL : xL = l3 * l3 - xS - x3) (hyL : yL = l3 * (xS - xL) - yS)
    (hl4b : (y1 + yT) * l4 = x1 * x1 + x1 * xT + xT * xT - 3)
    (hxM : xM = l4 * l4 - x1 - xT) (hyM : yM = l4 * (x1 - xM) - y1)
    (hxS3 : x3 - xS = 0) (hyS3 : y3 = yS) (hxT1 : xT - x1 = 0) (hyT1 : yT = y1)
    (hd3 : 2 * yS ≠ 0) (hd4 : 2 * y1 ≠ 0) (hPR : ¬ (x1 = x3 ∧ y1 = y3)) :
    xL = xM ∧ yL = yM := by
  have hy20 : y2 = 0 := by
    have h1 : (u + v) * (x2 - x1) = 2 * y2 := by
      clear hu2 hxS hyS2 hva hxT hl3b hxL hyL hl4b hxM hyM hxS3 hyS3 hd3 hd4 hPR
      grobner
    have h3 : (u + v) * (x2 - x3) = 2 * y2 := by
      clear hua hu2 hxS hxT hyT2 hl3b hxL hyL hl4b hxM hyM hxT1 hyT1 hd3 hd4 hPR h1
      grobner
    rcases fp_mul_eq_zero (show (u + v) * (x3 - x1) = 0 by clear hu2 hl3b hl4b; grobner) with
      huv0 | hx13
    · exact fp_eq_zero_of_mul_two (by clear hu2 hl3b hl4b h3; grobner)
    · rcases fp_mul_eq_zero (show (u - v) * (u + v) = 0 by
        clear hua hu2 hyS2 hva hyT2 hl3b hxL hyL hl4b hxM hyM hyS3 hyT1 hd3 hd4 hPR h1 h3
        grobner) with
        hdv | huv0
      · exact absurd ⟨by grobner, by
          clear hu2 hxS hyS2 hxT hyT2 hl3b hxL hyL hl4b hxM hyM hxS3 hyS3 hxT1 hyT1 hd3 hd4 hPR h1
            h3
          grobner⟩ hPR
      · exact fp_eq_zero_of_mul_two (by clear hu2 hl3b hl4b h3; grobner)
  have ⟨hX, hY⟩ := fp_assoc_2torsion x1 x2 u (by
    clear hua hxS hyS2 hva hxT hyT2 hl3b hxL hyL hl4b hxM hyM hxS3 hyS3 hxT1 hyT1 hd3 hd4 hPR
    rw [hy20] at hu2; grobner)
  have hxy1 : y1 = -u * (x2 - x1) := by
    clear hu2 hxS hyS2 hva hxT hyT2 hl3b hl4b hX hY
    grobner
  have hys : yS = u * (x2 - xS) := by
    clear hua hu2 hxS hva hxT hyT2 hl3b hl4b hX hY
    grobner
  have h3d : 2 * yS * l3 = 3 * xS * xS - 3 := by
    clear hua hu2 hxS hyS2 hva hxT hyT2 hxL hyL hl4b hxM hyM hxT1 hyT1 hd3 hd4 hPR hy20 hX hY hxy1
      hys
    grobner
  have h4d : 2 * y1 * l4 = 3 * x1 * x1 - 3 := by
    clear hua hu2 hxS hyS2 hva hxT hyT2 hl3b hxL hyL hxM hyM hxS3 hyS3 hd3 hd4 hPR hy20 hX hY hxy1
      hys h3d
    grobner
  have hX' : ((3 * xS * xS - 3) * (3 * xS * xS - 3) - (xS + x3) * (2 * yS) * (2 * yS)) *
      (2 * y1) * (2 * y1) =
      ((3 * x1 * x1 - 3) * (3 * x1 * x1 - 3) - (x1 + xT) * (2 * y1) * (2 * y1)) *
      (2 * yS) * (2 * yS) := by
    rw [← hxS, ← hys, ← hxy1] at hX
    rw [fp_eq_of_sub0 hxS3, fp_eq_of_sub0 hxT1]
    exact hX
  have hY' : (2 * yS) * (2 * yS) * (2 * y1) * ((3 * xS * xS - 3) * xS - yS * (2 * yS)) -
      (2 * yS) * (2 * yS) * (2 * yS) * ((3 * x1 * x1 - 3) * x1 - y1 * (2 * y1)) -
      ((3 * xS * xS - 3) * (2 * y1) - (3 * x1 * x1 - 3) * (2 * yS)) *
      ((3 * xS * xS - 3) * (3 * xS * xS - 3) - (xS + x3) * (2 * yS) * (2 * yS)) = 0 := by
    rw [← hxS, ← hys, ← hxy1] at hY
    rw [fp_eq_of_sub0 hxS3]
    exact hY
  exact fp_pt_eq_of_nd hd3 hd4 h3d h4d hxL hyL hxM hyM hX' hY'

private theorem fp_y1_of_slope {x1 y1 x2 y2 u : Fp} (h : (x2 - x1) * u = y2 - y1) :
    y1 = y2 - u * (x2 - x1) := by grobner
private theorem fp_y3_of_slope {x2 y2 x3 y3 v : Fp} (h : (x3 - x2) * v = y3 - y2) :
    y3 = y2 - v * (x2 - x3) := by grobner
private theorem fp_yS_comm {x2 xS y2 yS u : Fp} (h : yS = u * (x2 - xS) - y2) :
    yS = -y2 + u * (x2 - xS) := by grobner
private theorem fp_neg_slope {a b c d u : Fp} (h : (b - a) * u = d - c) :
    (a - b) * u = c - d := by grobner
private theorem fp_quad_comm {a b c d : Fp} (h : a = b * b - c - d) : a = b * b - d - c := by
  grobner
private theorem fp_hv2_comm {x2 x3 y2 v : Fp}
    (h : 2 * y2 * v = v * v * (x2 - x3) + (x2 * x2 + x2 * x3 + x3 * x3 - 3)) :
    2 * y2 * v = v * v * (x2 - x3) + (x3 * x3 + x3 * x2 + x2 * x2 - 3) := by grobner

private theorem fp_assoc_case_SR {x1 y1 x2 y2 x3 y3 xS yS xT yT u v l3 l4 xL yL xM yM : Fp}
    (hua : (x2 - x1) * u = y2 - y1)
    (hu2 : 2 * y2 * u = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3))
    (hxS : xS = u * u - x1 - x2) (hyS2 : yS = u * (x2 - xS) - y2)
    (hva : (x3 - x2) * v = y3 - y2) (hxT : xT = v * v - x2 - x3) (hyT2 : yT = v * (x2 - xT) - y2)
    (hl3b : (yS + y3) * l3 = xS * xS + xS * x3 + x3 * x3 - 3)
    (hxL : xL = l3 * l3 - xS - x3) (hyL : yL = l3 * (xS - xL) - yS)
    (hl4a : (xT - x1) * l4 = yT - y1)
    (hxM : xM = l4 * l4 - x1 - xT) (hyM : yM = l4 * (x1 - xM) - y1)
    (hxS3 : x3 - xS = 0) (hyS3 : y3 = yS) (hd3 : 2 * yS ≠ 0) (hd4 : xT - x1 ≠ 0) :
    xL = xM ∧ yL = yM := by
  have hx3e : x3 = xS := fp_eq_of_sub0 hxS3
  have hv1 : (u * u - x1 - x2 - x2) * v = (-y2 + u * (x2 - (u * u - x1 - x2))) - y2 := by
    rw [← hxS, ← fp_yS_comm hyS2, ← hx3e, ← hyS3]
    exact hva
  have ⟨hX, hY⟩ := fp_assoc_S_eq_R x1 x2 y2 u v hu2 hv1
  have hxy1 := fp_y1_of_slope hua
  have hys := fp_yS_comm hyS2
  have hxt : xT = v * v - x2 - xS := hx3e ▸ hxT
  have hyt := fp_yS_comm hyT2
  have h3d : 2 * yS * l3 = 3 * xS * xS - 3 := by
    rw [hx3e, hyS3] at hl3b
    clear hua hu2 hxS hyS2 hva hxT hyT2 hxL hyL hl4a hxM hyM hX hY
    grobner
  rw [← hxS, ← hys, ← hxt, ← hyt, ← hxy1] at hX hY
  exact fp_pt_eq_of_nd hd3 hd4 h3d hl4a hxL hyL hxM hyM (by rw [hx3e]; exact hX)
    (by rw [hx3e]; exact hY)

private theorem fp_assoc_case_gen {x1 y1 x2 y2 x3 y3 xS yS xT yT u v l3 l4 xL yL xM yM : Fp}
    (hua : (x2 - x1) * u = y2 - y1)
    (hu2 : 2 * y2 * u = u * u * (x2 - x1) + (x1 * x1 + x1 * x2 + x2 * x2 - 3))
    (hxS : xS = u * u - x1 - x2) (hyS2 : yS = u * (x2 - xS) - y2)
    (hva : (x3 - x2) * v = y3 - y2)
    (hv2' : 2 * y2 * v = v * v * (x2 - x3) + (x2 * x2 + x2 * x3 + x3 * x3 - 3))
    (hxT : xT = v * v - x2 - x3) (hyT2 : yT = v * (x2 - xT) - y2)
    (hl3a : (x3 - xS) * l3 = y3 - yS) (hxL : xL = l3 * l3 - xS - x3) (hyL : yL =
      l3 * (xS - xL) - yS)
    (hl4a : (xT - x1) * l4 = yT - y1) (hxM : xM = l4 * l4 - x1 - xT) (hyM : yM =
      l4 * (x1 - xM) - y1)
    (hd3 : x3 - xS ≠ 0) (hd4 : xT - x1 ≠ 0) :
    xL = xM ∧ yL = yM := by
  have ⟨hX, hY⟩ := fp_assoc_generic x1 x2 x3 y2 u v hu2 hv2'
  have hxy1 := fp_y1_of_slope hua
  have hxy3 := fp_y3_of_slope hva
  have hys := fp_yS_comm hyS2
  have hyt := fp_yS_comm hyT2
  rw [← hxS, ← hys, ← hxT, ← hyt, ← hxy1, ← hxy3] at hX hY
  exact fp_pt_eq_of_nd hd3 hd4 hl3a hl4a hxL hyL hxM hyM hX hY

private theorem fp_y_eq_of_x_eq_ne_neg {x1 y1 x2 y2 : Nat}
    (h1 : AffPt.onCurve (.pt x1 y1)) (h2 : AffPt.onCurve (.pt x2 y2))
    (hx : toFp x2 - toFp x1 = 0) (hni : ¬ (toFp x1 = toFp x2 ∧ toFp y1 + toFp y2 = 0)) :
    toFp y2 = toFp y1 ∧ 2 * toFp y1 ≠ 0 := by
  have hc1 := (onCurve_iff_fp h1.1 h1.2.1).mp h1
  have hc2 := (onCurve_iff_fp h2.1 h2.2.1).mp h2
  have hye : toFp y2 = toFp y1 := by
    rcases fp_mul_eq_zero (show (toFp y2 - toFp y1) * (toFp y1 + toFp y2) = 0 by grobner) with
      h | h
    · grobner
    · exact absurd ⟨(fp_eq_of_sub0 hx).symm, h⟩ hni
  exact ⟨hye, fun h0 => hni ⟨(fp_eq_of_sub0 hx).symm, by grobner⟩⟩

theorem p256AffAdd_assoc {P Q R : AffPt} (hP : P.onCurve) (hQ : Q.onCurve) (hR : R.onCurve) :
    p256AffAdd (p256AffAdd P Q) R = p256AffAdd P (p256AffAdd Q R) := by
  cases P with
  | inf => simp [p256AffAdd_inf_left]
  | pt x1 y1 =>
    cases Q with
    | inf => simp [p256AffAdd_inf_left, p256AffAdd_inf_right]
    | pt x2 y2 =>
      cases R with
      | inf => simp [p256AffAdd_inf_right]
      | pt x3 y3 =>
        by_cases hPR : toFp x1 = toFp x3 ∧ toFp y1 = toFp y3
        · have hEq : AffPt.pt x1 y1 = .pt x3 y3 := by
            have hx := toFp_eq_iff.mp hPR.1
            have hy := toFp_eq_iff.mp hPR.2
            rw [Nat.mod_eq_of_lt hP.1, Nat.mod_eq_of_lt hR.1] at hx
            rw [Nat.mod_eq_of_lt hP.2.1, Nat.mod_eq_of_lt hR.2.1] at hy
            rw [hx, hy]
          rw [hEq, p256AffAdd_comm (p256AffAdd_onCurve hR hQ) hR, p256AffAdd_comm hR hQ]
        · by_cases hPQ : toFp x1 = toFp x2 ∧ toFp y1 + toFp y2 = 0
          · rw [fp_pt_eq_neg hP hQ hPQ.1 hPQ.2, p256AffAdd_neg_right hP, p256AffAdd_inf_left,
              p256AffAdd_comm (p256AffNeg_onCurve hP) hR,
              p256AffAdd_comm hP (p256AffAdd_onCurve hR (p256AffNeg_onCurve hP))]
            have h := p256AffAdd_neg_cancel hR (p256AffNeg_onCurve hP)
            rw [p256AffNeg_neg hP] at h
            exact h.symm
          · by_cases hQR : toFp x2 = toFp x3 ∧ toFp y2 + toFp y3 = 0
            · rw [fp_pt_eq_neg hQ hR hQR.1 hQR.2, p256AffAdd_neg_right hQ, p256AffAdd_inf_right,
                p256AffAdd_neg_cancel hP hQ]
            · obtain ⟨xS, yS, u, hS, hxS, hyS, hua, hub, hu2, hxSe, hySe, hySe2, hSon⟩ :=
                p256AffAdd_step hP hQ hPQ
              obtain ⟨xT, yT, v, hT, hxT, hyT, hva, hvb, _, hxTe, hyTe, hyTe2, hTon⟩ :=
                p256AffAdd_step hQ hR hQR
              rw [hS, hT]
              have hv2' : 2 * toFp y2 * v = v * v * (toFp x2 - toFp x3) +
                  (toFp x2 * toFp x2 + toFp x2 * toFp x3 + toFp x3 * toFp x3 - 3) := by
                clear hua hub hu2 hxSe hySe hySe2 hxTe hyTe hyTe2
                grobner
              have hS_negR_iff : (toFp xS = toFp x3 ∧ toFp yS + toFp y3 = 0) ↔
                  (toFp x1 = toFp xT ∧ toFp y1 + toFp yT = 0) :=
                ⟨fp_assoc_S_negR_dir hua hu2 hxSe hySe2 hva hvb hxTe hyTe hQR, fun h => by
                  have h' := fp_assoc_S_negR_dir
                    (fp_neg_slope hva) (fp_hv2_comm hv2') (fp_quad_comm hxTe) hyTe
                    (fp_neg_slope hua)
                      (by clear hua hu2 hxSe hySe hySe2 hva hvb hxTe hyTe hyTe2 hv2'; grobner)
                    (fp_quad_comm hxSe) hySe2
                    (fun hc => hPQ ⟨hc.1.symm, by clear hua hub hu2 hva hvb hv2'; grobner⟩)
                    ⟨h.1.symm, by clear hua hub hu2 hva hvb hv2'; grobner⟩
                  exact ⟨h'.1.symm, by clear hua hub hu2 hva hvb hv2'; grobner⟩⟩
              by_cases hSR0 : toFp xS = toFp x3 ∧ toFp yS + toFp y3 = 0
              · have hPT0 := hS_negR_iff.mp hSR0
                have hL0 : p256AffAdd (.pt xS yS) (.pt x3 y3) = .inf := by
                  simp [p256AffAdd, toFp_eq_iff.mp hSR0.1, fp_add_neg_zero hSR0.2]
                have hR0 : p256AffAdd (.pt x1 y1) (.pt xT yT) = .inf := by
                  simp [p256AffAdd, toFp_eq_iff.mp hPT0.1, fp_add_neg_zero hPT0.2]
                rw [hL0, hR0]
              · have hPT0 : ¬ (toFp x1 = toFp xT ∧ toFp y1 + toFp yT = 0) := fun h =>
                  hSR0 (hS_negR_iff.mpr h)
                obtain ⟨xL, yL, l3, hL, hxL, hyL, hl3a, hl3b, _, hxLe, hyLe, hyLe2, _⟩ :=
                  p256AffAdd_step hSon hR hSR0
                obtain ⟨xM, yM, l4, hM, hxM, hyM, hl4a, hl4b, _, hxMe, hyMe, hyMe2, _⟩ :=
                  p256AffAdd_step hP hTon hPT0
                rw [hL, hM]
                have finish (hXY : toFp xL = toFp xM ∧ toFp yL = toFp yM) :
                    AffPt.pt xL yL = .pt xM yM := by
                  have hx := toFp_eq_iff.mp hXY.1
                  have hy := toFp_eq_iff.mp hXY.2
                  rw [Nat.mod_eq_of_lt hxL, Nat.mod_eq_of_lt hxM] at hx
                  rw [Nat.mod_eq_of_lt hyL, Nat.mod_eq_of_lt hyM] at hy
                  rw [hx, hy]
                by_cases hd3 : toFp x3 - toFp xS = 0
                · obtain ⟨hy3e, hd3_dbl⟩ := fp_y_eq_of_x_eq_ne_neg hSon hR hd3 hSR0
                  by_cases hd4 : toFp xT - toFp x1 = 0
                  · obtain ⟨hy1e, hd4_dbl⟩ := fp_y_eq_of_x_eq_ne_neg hP hTon hd4 hPT0
                    exact finish (fp_assoc_case_2tor hua hu2 hxSe hySe2 hva hxTe hyTe
                      hl3b hxLe hyLe hl4b hxMe hyMe hd3 hy3e hd4 hy1e hd3_dbl hd4_dbl hPR)
                  · exact finish (fp_assoc_case_SR hua hu2 hxSe hySe2 hva hxTe hyTe
                      hl3b hxLe hyLe hl4a hxMe hyMe hd3 hy3e hd3_dbl hd4)
                · by_cases hd4 : toFp xT - toFp x1 = 0
                  · obtain ⟨hy1e, hd4_dbl⟩ := fp_y_eq_of_x_eq_ne_neg hP hTon hd4 hPT0
                    have hl4b' : (toFp yT + toFp y1) * l4 =
                        toFp xT * toFp xT + toFp xT * toFp x1 + toFp x1 * toFp x1 - 3 := by
                      clear hua hub hu2 hxSe hySe hySe2 hva hvb hxTe hyTe hyTe2 hv2' hl3a hl3b hxLe
                        hyLe hyLe2 hl4a hxMe hyMe hyMe2
                      grobner
                    have hd4' : toFp x1 - toFp xT = 0 := by
                      clear hua hub hu2 hxSe hySe hySe2 hva hvb hxTe hyTe hyTe2 hv2' hl3a hl3b hxLe
                        hyLe hyLe2 hl4a hl4b hxMe hyMe hyMe2 hl4b'
                      grobner
                    have hSw := fp_assoc_case_SR
                      (fp_neg_slope hva) (fp_hv2_comm hv2') (fp_quad_comm hxTe) hyTe
                      (fp_neg_slope hua) (fp_quad_comm hxSe) hySe2
                      hl4b' (fp_quad_comm hxMe) hyMe2
                      (fp_neg_slope hl3a) (fp_quad_comm hxLe) hyLe2
                      hd4' hy1e.symm (by rw [hy1e]; exact hd4_dbl)
                      (fun h => hd3 (by rw [fp_eq_of_sub0 h]; grobner))
                    exact finish ⟨hSw.1.symm, hSw.2.symm⟩
                  · exact finish (fp_assoc_case_gen hua hu2 hxSe hySe2 hva hv2' hxTe hyTe
                      hl3a hxLe hyLe hl4a hxMe hyMe hd3 hd4)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
