/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.RodataCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyMath

/-!
# Twisted-Edwards Comb & Extended-Coordinate Algebra (`Ed25519_1Bio.Core1EdwardsMath`)

Pure mathematical bridges connecting `ed25519_1core.S`'s exact field formulas (`comb_init`,
`4S+4M` `DBL`, signed Niels `ext_madd`, and affine point packing) to RFC 8032
`Ed25519.edScalarmultBase` / `Ed25519.edPointEncode` via `Boot0Ed25519VerifyMath` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (aff affAdd edPointAdd_valid edPointDouble_valid edPointNeg_valid
   extPointEquiv_refl extPointEquiv_symm extPointEquiv_trans extPointEquiv_iff_aff
   edPointAdd_congr edPointNeg_congr aff_edPointAdd aff_edPointDouble
   edNMul edZMul edNMul_valid edZMul_valid aff_edNMul_add aff_edNMul_two
   edScalarmult_equiv_edNMul edZMul_straus_step edPointEncode_congr p25519_prime)

@[expose] public section

/-! ## 1. Modular Congruence Toolkit Over `p25519` -/

theorem p25519_pos : 0 < p25519 := by decide +kernel

private theorem p25519_gt4 : 4 < p25519 := by decide +kernel

private abbrev ModP (x y : Int) : Prop := x % (p25519 : Int) = y % (p25519 : Int)

private theorem modP_refl (x : Int) : ModP x x := rfl
private theorem modP_symm {x y : Int} (h : ModP x y) : ModP y x := h.symm
private theorem modP_trans {x y z : Int} (h1 : ModP x y) (h2 : ModP y z) : ModP x z := h1.trans h2

private theorem modP_add {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) : ModP (a + c) (b + d) :=
    by
  dsimp only [ModP] at *
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem modP_sub {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) : ModP (a - c) (b - d) :=
    by
  dsimp only [ModP] at *
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem modP_neg {a b : Int} (h : ModP a b) : ModP (-a) (-b) := by
  simpa using modP_sub (a := 0) (b := 0) rfl h

private theorem modP_mul {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) : ModP (a * c) (b * d) :=
    by
  dsimp only [ModP] at *
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem modP_of_natMod {a b : Nat} (h : a % p25519 =
    b % p25519) : ModP (a : Int) (b : Int) := by
  dsimp only [ModP]
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

private theorem natMod_of_modP {a b : Nat} (h : ModP (a : Int) (b : Int)) : a % p25519 =
    b % p25519 := by
  dsimp only [ModP] at h
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

private theorem modP_natMod_left (a : Nat) : ModP ((a % p25519 : Nat) : Int) (a : Int) := by
  dsimp only [ModP]
  rw [Int.natCast_emod, Int.emod_emod]

private theorem feAdd_lt (a b : Nat) : feAdd a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feSub_lt (a b : Nat) : feSub a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feNeg_lt (a : Nat) : feNeg a < p25519 := Nat.mod_lt _ p25519_pos
private theorem feMul_lt (a b : Nat) : feMul a b < p25519 := Nat.mod_lt _ p25519_pos

private theorem modP_of_eq {a b : Nat} (h : a % p25519 = b) : ModP (a : Int) (b : Int) := by
  dsimp only [ModP]
  rw [← Int.natCast_emod, h]
  by_cases hlt : b < p25519
  · rw [← Int.natCast_emod, Nat.mod_eq_of_lt hlt]
  · exact absurd (h ▸ Nat.mod_lt a p25519_pos) hlt

private theorem modP_feAdd (a b : Nat) : ModP ((feAdd a b : Nat) : Int) ((a : Int) + (b : Int)) :=
    by
  dsimp only [ModP, feAdd]
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add]

private theorem modP_feSub (a b : Nat) : ModP ((feSub a b : Nat) : Int) ((a : Int) - (b : Int)) :=
    by
  dsimp only [ModP, feSub]
  rw [Int.natCast_emod, Int.emod_emod]
  have hle : b % p25519 ≤ a + p25519 :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt b p25519_pos)) (Nat.le_add_left _ _)
  rw [Int.natCast_sub hle, Int.natCast_add, Int.natCast_emod]
  have hbm : (b : Int) % (p25519 : Int) = (b : Int) - (p25519 : Int) * ((b / p25519 : Nat) : Int) :=
    by
    have := congrArg Int.ofNat (Nat.div_add_mod b p25519)
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_emod] at this
    omega
  have hdiff : ((a : Int) + (p25519 : Int) - (b : Int) % (p25519 : Int)) =
      ((a : Int) - (b : Int)) + (p25519 : Int) * (1 + ((b / p25519 : Nat) : Int)) := by
    rw [hbm, Int.mul_add, Int.mul_one]
    omega
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem modP_feNeg (a : Nat) : ModP ((feNeg a : Nat) : Int) (-(a : Int)) := by
  simpa [feNeg] using modP_feSub 0 a

private theorem modP_feMul (a b : Nat) : ModP ((feMul a b : Nat) : Int) ((a : Int) * (b : Int)) :=
    by
  dsimp only [ModP, feMul]
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]

private theorem modP_feSqr (a : Nat) : ModP ((feSqr a : Nat) : Int) ((a : Int) * (a : Int)) := by
  dsimp only [ModP, feSqr]
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]

private theorem modP_cancel {k : Nat} {x y : Int} (hk : k % p25519 ≠ 0)
    (h : ModP ((k : Int) * x) ((k : Int) * y)) : ModP x y := by
  have hdvd : (p25519 : Int) ∣ (k : Int) * (x - y) := by
    rw [Int.mul_sub, Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  have hcop : Nat.Coprime p25519 k := by
    rcases p25519_prime.2 _ (Nat.gcd_dvd_left p25519 k) with h1 | hp
    · exact h1
    · exfalso
      exact hk (Nat.mod_eq_zero_of_dvd (hp ▸ Nat.gcd_dvd_right p25519 k))
  have hnat : p25519 ∣ k * (x - y).natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h1
  have hnat' : p25519 ∣ (x - y).natAbs := hcop.dvd_of_dvd_mul_left hnat
  have hdvd' : (p25519 : Int) ∣ x - y := by
    have h2 : (p25519 : Int) ∣ ((x - y).natAbs : Int) := Int.ofNat_dvd.mpr hnat'
    exact Int.dvd_natAbs.mp h2
  rcases hdvd' with ⟨q, hq⟩
  dsimp only [ModP]
  have hx : x = y + (p25519 : Int) * q := by omega
  rw [hx, Int.add_mul_emod_self_left]

private theorem mod_p_mul_ne_zero {a b : Nat} (ha : a % p25519 ≠ 0) (hb : b % p25519 ≠ 0) :
    (a * b) % p25519 ≠ 0 := by
  intro h0
  have hd : p25519 ∣ a * b := Nat.dvd_of_mod_eq_zero h0
  have hcop : Nat.Coprime p25519 a := by
    rcases p25519_prime.2 _ (Nat.gcd_dvd_left p25519 a) with h1 | hp
    · exact h1
    · exfalso
      exact ha (Nat.mod_eq_zero_of_dvd (hp ▸ Nat.gcd_dvd_right p25519 a))
  exact hb (Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hd))

private theorem extPoint_scale2_valid_equiv {P Q : ExtPoint} {s t : Nat}
    (hQ : Q.Valid) (hs : s % p25519 ≠ 0) (ht : t % p25519 ≠ 0)
    (hXlt : P.X < p25519) (hYlt : P.Y < p25519) (hZlt : P.Z < p25519) (hTlt : P.T < p25519)
    (hX : ModP ((P.X : Int) * (s : Int)) ((Q.X : Int) * (t : Int)))
    (hY : ModP ((P.Y : Int) * (s : Int)) ((Q.Y : Int) * (t : Int)))
    (hZ : ModP ((P.Z : Int) * (s : Int)) ((Q.Z : Int) * (t : Int)))
    (hT : ModP ((P.T : Int) * (s : Int)) ((Q.T : Int) * (t : Int))) :
    P.Valid ∧ P.Equiv Q := by
  have hs2 : (s * s) % p25519 ≠ 0 := mod_p_mul_ne_zero hs hs
  have hst : (s * t) % p25519 ≠ 0 := mod_p_mul_ne_zero hs ht
  have hPZne : P.Z ≠ 0 := fun h0 =>
    mod_p_mul_ne_zero ((Nat.mod_eq_of_lt hQ.1.2.2.1).symm ▸ hQ.2) ht
      (natMod_of_modP (a := 0) (b := Q.Z * t)
        (by simpa only [h0, Int.natCast_zero, Int.zero_mul, Int.natCast_mul] using hZ)).symm
  have hRat (a b : Nat) (hA : ModP ((a : Int) * (s : Int)) ((b : Int) * (t : Int))) :
      (a * Q.Z) % p25519 = (b * P.Z) % p25519 := by
    apply natMod_of_modP
    apply modP_cancel hst
    rw [show ((s * t : Nat) : Int) * ((a * Q.Z : Nat) : Int) =
      ((a : Int) * s) * ((Q.Z : Int) * t) by
        simp only [Int.natCast_mul]
        grind,
      show ((s * t : Nat) : Int) * ((b * P.Z : Nat) : Int) = ((b : Int) * t) * ((P.Z : Int) * s) by
        simp only [Int.natCast_mul]
        grind]
    exact modP_trans (modP_mul hA rfl) (modP_symm (modP_mul rfl hZ))
  have hXY : (P.X * P.Y) % p25519 = (P.Z * P.T) % p25519 := by
    apply natMod_of_modP
    apply modP_cancel hs2
    have h0 : ModP ((Q.X : Int) * Q.Y) ((Q.Z : Int) * Q.T) := by
      simpa only [Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.2
    have hQxy := modP_mul h0 (modP_refl ((t : Int) * t))
    rw [show ((Q.X : Int) * Q.Y) * ((t : Int) * t) = ((Q.X : Int) * t) * ((Q.Y : Int) * t) by grind,
      show ((Q.Z : Int) * Q.T) * ((t : Int) * t) = ((Q.Z : Int) * t) * ((Q.T : Int) * t) by
        grind] at hQxy
    rw [show ((s * s : Nat) : Int) * ((P.X * P.Y : Nat) : Int) =
      ((P.X : Int) * s) * ((P.Y : Int) * s) by
        simp only [Int.natCast_mul]
        grind,
      show ((s * s : Nat) : Int) * ((P.Z * P.T : Nat) : Int) =
        ((P.Z : Int) * s) * ((P.T : Int) * s) by
        simp only [Int.natCast_mul]
        grind]
    exact modP_trans (modP_mul hX hY) (modP_trans hQxy (modP_symm (modP_mul hZ hT)))
  have hCurve : (P.Y * P.Y) % p25519 = (P.X * P.X + P.Z * P.Z + edD * (P.T * P.T)) % p25519 := by
    apply natMod_of_modP
    apply modP_cancel hs2
    have h0 : ModP ((Q.Y : Int) * Q.Y)
      ((Q.X : Int) * Q.X + (Q.Z : Int) * Q.Z + (edD : Int) * ((Q.T : Int) * Q.T)) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.1
    have hQc := modP_mul h0 (modP_refl ((t : Int) * t))
    rw [show ((Q.Y : Int) * Q.Y) * ((t : Int) * t) = ((Q.Y : Int) * t) * ((Q.Y : Int) * t) by grind,
      show ((Q.X : Int) * Q.X + (Q.Z : Int) * Q.Z + (edD : Int) * ((Q.T : Int) * Q.T)) *
        ((t : Int) * t) =
        ((Q.X : Int) * t) * ((Q.X : Int) * t) + ((Q.Z : Int) * t) * ((Q.Z : Int) * t) +
        (edD : Int) * (((Q.T : Int) * t) * ((Q.T : Int) * t)) by grind] at hQc
    rw [show ((s * s : Nat) : Int) * ((P.Y * P.Y : Nat) : Int) =
      ((P.Y : Int) * s) * ((P.Y : Int) * s) by
        simp only [Int.natCast_mul]
        grind,
      show ((s * s : Nat) : Int) * ((P.X * P.X + P.Z * P.Z + edD * (P.T * P.T) : Nat) : Int) =
        ((P.X : Int) * s) * ((P.X : Int) * s) + ((P.Z : Int) * s) * ((P.Z : Int) * s) +
        (edD : Int) * (((P.T : Int) * s) * ((P.T : Int) * s)) by
          simp only [Int.natCast_add, Int.natCast_mul]
          grind]
    exact modP_trans (modP_mul hY hY) (modP_trans hQc (modP_symm
      (modP_add (modP_add (modP_mul hX hX) (modP_mul hZ hZ)) (modP_mul rfl (modP_mul hT hT)))))
  exact ⟨⟨⟨hXlt, hYlt, hZlt, hTlt, hCurve, hXY⟩, hPZne⟩, ⟨hRat P.X Q.X hX, hRat P.Y Q.Y hY⟩⟩

private theorem extPoint_scale_valid_equiv {P Q : ExtPoint} {s : Nat}
    (hQ : Q.Valid) (hs : s % p25519 ≠ 0)
    (hXlt : P.X < p25519) (hYlt : P.Y < p25519) (hZlt : P.Z < p25519) (hTlt : P.T < p25519)
    (hX : ModP ((P.X : Int) * (s : Int)) (Q.X : Int))
    (hY : ModP ((P.Y : Int) * (s : Int)) (Q.Y : Int))
    (hZ : ModP ((P.Z : Int) * (s : Int)) (Q.Z : Int))
    (hT : ModP ((P.T : Int) * (s : Int)) (Q.T : Int)) :
    P.Valid ∧ P.Equiv Q :=
  extPoint_scale2_valid_equiv (t := 1) hQ hs (by decide +kernel) hXlt hYlt hZlt hTlt
    (by simpa using hX) (by simpa using hY) (by simpa using hZ) (by simpa using hT)

/-! ## 2. `ed25519_1core` `comb_init`, `DBL (4S+4M)`, and Signed Niels `ext_madd` -/

/-- `j = 31` direct 1-mul init in `ed25519_1core` (`0x554..0x58a`):
`X = 2*(ypx - ymx), Y = 2*(ypx + ymx), Z = 4, T = (ypx - ymx)*(ypx + ymx)` represents `Q`. -/
theorem edCombInit_valid_equiv {ymx ypx X Y Z T : Nat} {Q : ExtPoint}
    (hQ : Q.Valid)
    (hYmx : (ymx * Q.Z) % p25519 = feSub Q.Y Q.X)
    (hYpx : (ypx * Q.Z) % p25519 = feAdd Q.Y Q.X)
    (hX : X % p25519 = feAdd (feSub ypx ymx) (feSub ypx ymx))
    (hY : Y % p25519 = feAdd (feAdd ypx ymx) (feAdd ypx ymx))
    (hZ : Z % p25519 = 4)
    (hT : T % p25519 = feMul (feSub ypx ymx) (feAdd ypx ymx)) :
    let P : ExtPoint := ⟨X % p25519, Y % p25519, Z % p25519, T % p25519⟩
    P.Valid ∧ P.Equiv Q := by
  have hQne : Q.Z % p25519 ≠ 0 := by
    rw [Nat.mod_eq_of_lt hQ.1.2.2.1]
    exact hQ.2
  have hmYmx : ModP ((ymx : Int) * Q.Z) ((Q.Y : Int) - Q.X) :=
    modP_trans (by simpa only [Int.natCast_mul] using modP_of_eq hYmx) (modP_feSub Q.Y Q.X)
  have hmYpx : ModP ((ypx : Int) * Q.Z) ((Q.Y : Int) + Q.X) :=
    modP_trans (by simpa only [Int.natCast_mul] using modP_of_eq hYpx) (modP_feAdd Q.Y Q.X)
  refine extPoint_scale2_valid_equiv (P := ⟨X % p25519, Y % p25519, Z % p25519, T % p25519⟩)
    (s := Q.Z) (t := 4) hQ hQne (by
        rw [Nat.mod_eq_of_lt p25519_gt4]
        decide)
    (Nat.mod_lt _ p25519_pos) (Nat.mod_lt _ p25519_pos) (Nat.mod_lt _ p25519_pos)
      (Nat.mod_lt _ p25519_pos) ?_ ?_ ?_ ?_
  · dsimp only
    rw [hX]
    have h1 :=
      modP_mul (modP_trans (modP_feAdd _ _) (modP_add (modP_feSub ypx ymx) (modP_feSub ypx ymx)))
        (modP_refl (Q.Z : Int))
    have h2 := modP_mul (modP_refl (2 : Int)) (modP_sub hmYpx hmYmx)
    rw [show ((ypx : Int) - ymx + ((ypx : Int) - ymx)) * Q.Z =
      2 * ((ypx : Int) * Q.Z - (ymx : Int) * Q.Z) by grind] at h1
    rw [show (2 : Int) * ((Q.Y : Int) + Q.X - ((Q.Y : Int) - Q.X)) =
      (Q.X : Int) * ((4 : Nat) : Int) by grind] at h2
    exact modP_trans h1 h2
  · dsimp only
    rw [hY]
    have h1 :=
      modP_mul (modP_trans (modP_feAdd _ _) (modP_add (modP_feAdd ypx ymx) (modP_feAdd ypx ymx)))
        (modP_refl (Q.Z : Int))
    have h2 := modP_mul (modP_refl (2 : Int)) (modP_add hmYpx hmYmx)
    rw [show ((ypx : Int) + ymx + ((ypx : Int) + ymx)) * Q.Z =
      2 * ((ypx : Int) * Q.Z + (ymx : Int) * Q.Z) by grind] at h1
    rw [show (2 : Int) * ((Q.Y : Int) + Q.X + ((Q.Y : Int) - Q.X)) =
      (Q.Y : Int) * ((4 : Nat) : Int) by grind] at h2
    exact modP_trans h1 h2
  · dsimp only
    rw [hZ, Int.mul_comm]
  · dsimp only
    rw [hT]
    apply modP_cancel hQne
    have h1 :=
      modP_mul (modP_trans (modP_feMul _ _) (modP_mul (modP_feSub ypx ymx) (modP_feAdd ypx ymx)))
        (modP_refl ((Q.Z : Int) * Q.Z))
    have h2 := modP_mul (modP_sub hmYpx hmYmx) (modP_add hmYpx hmYmx)
    have h3 :=
      modP_mul (modP_refl (4 : Int))
        (by simpa only [Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.2 : ModP ((Q.X : Int) *
          Q.Y) ((Q.Z : Int) * Q.T))
    rw [show (Q.Z : Int) * (((feMul (feSub ypx ymx) (feAdd ypx ymx) : Nat) : Int) * Q.Z) =
      ((feMul (feSub ypx ymx) (feAdd ypx ymx) : Nat) : Int) * ((Q.Z : Int) * Q.Z) by grind]
    rw [show ((ypx : Int) - ymx) * ((ypx : Int) + ymx) * ((Q.Z : Int) * Q.Z) =
      ((ypx : Int) * Q.Z - (ymx : Int) * Q.Z) * ((ypx : Int) * Q.Z + (ymx : Int) * Q.Z) by
        grind] at h1
    rw [show ((Q.Y : Int) + Q.X - ((Q.Y : Int) - Q.X)) * ((Q.Y : Int) + Q.X + ((Q.Y : Int) - Q.X)) =
      (4 : Int) * ((Q.X : Int) * Q.Y) by grind] at h2
    rw [show (4 : Int) * ((Q.Z : Int) * Q.T) = (Q.Z : Int) * ((Q.T : Int) * ((4 : Nat) : Int)) by
      grind] at h3
    exact modP_trans h1 (modP_trans h2 h3)

/-- `ed25519_1core`'s `4S + 4M` `DBL` (`0x592..0x5e0`) computes the EXACT same coordinates as
`edPointDouble P` (using only `P.X, P.Y, P.Z` — independent of `P.T`!). -/
theorem edDbl4S4M_eq_edPointDouble (P : ExtPoint)
    {S A B C H' G' E' F' X3 Y3 Z3 T3 : Nat}
    (hS : S % p25519 = feSqr (feAdd P.X P.Y)) (hA : A % p25519 = feSqr P.X)
    (hB : B % p25519 = feSqr P.Y) (hC : C % p25519 = feAdd (feSqr P.Z) (feSqr P.Z))
    (hH' : H' % p25519 = feAdd A B) (hG' : G' % p25519 = feSub A B)
    (hE' : E' % p25519 = feSub H' S) (hF' : F' % p25519 = feAdd G' C)
    (hX3 : X3 % p25519 = feMul E' F') (hY3 : Y3 % p25519 = feMul G' H')
    (hZ3 : Z3 % p25519 = feMul F' G') (hT3 : T3 % p25519 = feMul E' H') :
    ExtPoint.mk (X3 % p25519) (Y3 % p25519) (Z3 % p25519) (T3 % p25519) = edPointDouble P := by
  have hmS := modP_of_eq hS
  have hmA := modP_of_eq hA
  have hmB := modP_of_eq hB
  have hmC := modP_of_eq hC
  have hH0 : ModP (H' : Int) ((feAdd (feSqr P.X) (feSqr P.Y) : Nat) : Int) :=
    modP_trans (modP_trans (modP_of_eq hH') (modP_feAdd A B))
      (modP_trans (modP_add hmA hmB) (modP_symm (modP_feAdd _ _)))
  have hmH' : ModP (H' : Int) (-((feNeg (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int)) := by
    have h3 := modP_neg (modP_feNeg (feAdd (feSqr P.X) (feSqr P.Y)))
    rw [Int.neg_neg] at h3
    exact modP_trans hH0 (modP_symm h3)
  have hmG' : ModP (G' : Int) (-((feSub (feSqr P.Y) (feSqr P.X) : Nat) : Int)) := by
    have h3 := modP_neg (modP_feSub (feSqr P.Y) (feSqr P.X))
    rw [show -((feSqr P.Y : Int) - feSqr P.X) = (feSqr P.X : Int) - feSqr P.Y by omega] at h3
    exact modP_trans (modP_trans (modP_of_eq hG') (modP_feSub A B))
      (modP_trans (modP_sub hmA hmB) (modP_symm h3))
  have hmE' : ModP (E' : Int)
    (-((feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int)) := by
    have h3 := modP_neg (modP_feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)))
    rw [show -((feSqr (feAdd P.X P.Y) : Int) - feAdd (feSqr P.X) (feSqr P.Y)) =
      (feAdd (feSqr P.X) (feSqr P.Y) : Int) - feSqr (feAdd P.X P.Y) by omega] at h3
    exact modP_trans (modP_trans (modP_of_eq hE') (modP_feSub H' S))
      (modP_trans (modP_sub hH0 hmS) (modP_symm h3))
  have hmF' : ModP (F' : Int)
    (-((feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)) : Nat) : Int)) := by
    have h3 := modP_neg (modP_feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)))
    rw [show -((feSub (feSqr P.Y) (feSqr P.X) : Int) - feAdd (feSqr P.Z) (feSqr P.Z)) =
      -(feSub (feSqr P.Y) (feSqr P.X) : Int) + feAdd (feSqr P.Z) (feSqr P.Z) by omega] at h3
    exact modP_trans (modP_trans (modP_of_eq hF') (modP_feAdd G' C))
      (modP_trans (modP_add hmG' hmC) (modP_symm h3))
  have hmul (u v a b : Nat) (hu : ModP (u : Int) (-(a : Int))) (hv : ModP (v : Int) (-(b : Int))) :
      feMul u v = feMul a b := by
    have h1 := modP_trans (modP_feMul u v) (modP_mul hu hv)
    rw [Int.neg_mul_neg] at h1
    have h2 := natMod_of_modP (modP_trans h1 (modP_symm (modP_feMul a b)))
    rwa [Nat.mod_eq_of_lt (feMul_lt u v), Nat.mod_eq_of_lt (feMul_lt a b)] at h2
  dsimp only [edPointDouble]
  rw [hX3, hY3, hZ3, hT3, hmul E' F' _ _ hmE' hmF', hmul G' H' _ _ hmG' hmH',
    hmul F' G' _ _ hmF' hmG', hmul E' H' _ _ hmE' hmH']

/-- `ed25519_1core`'s signed Niels `ext_madd` (`0x43a..0x4e6`) computes a valid extended point
projectively equivalent to `edPointAdd P (if neg then edPointNeg Q else Q)`.
When `wantT = false`, `T3` is not stored in memory
`ExtPoint` with reconstructed `T3 = E*H mod p`
has the exact same `(X, Y, Z)` and is valid & equivalent. -/
theorem edExtMadd_valid_equiv {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    {ymx ypx dxy : Nat}
    (hYmx : (ymx * Q.Z) % p25519 = feSub Q.Y Q.X)
    (hYpx : (ypx * Q.Z) % p25519 = feAdd Q.Y Q.X)
    (hDxy : (dxy * (Q.Z * Q.Z)) % p25519 = (ed2D * Q.X * Q.Y) % p25519)
    (neg : Bool) {A B C D H E F0 G0 X3 Y3 Z3 T3 : Nat}
    (hA : A % p25519 = feMul (feSub P.Y P.X) (if neg then ypx else ymx))
    (hB : B % p25519 = feMul (feAdd P.Y P.X) (if neg then ymx else ypx))
    (hC : C % p25519 = feMul P.T dxy) (hD : D % p25519 = feAdd P.Z P.Z)
    (hH : H % p25519 = feAdd B A) (hE : E % p25519 = feSub B A)
    (hF0 : F0 % p25519 = feSub D C) (hG0 : G0 % p25519 = feAdd D C)
    (hX3 : X3 % p25519 = feMul E (if neg then G0 else F0))
    (hY3 : Y3 % p25519 = feMul H (if neg then F0 else G0))
    (hZ3 : Z3 % p25519 = feMul F0 G0) (hT3 : T3 % p25519 = feMul E H) :
    let Q' := if neg then Boot0.edPointNeg Q else Q
    let R : ExtPoint := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩
    R.Valid ∧ R.Equiv (edPointAdd P Q') := by
  have hQne : Q.Z % p25519 ≠ 0 := by
    rw [Nat.mod_eq_of_lt hQ.1.2.2.1]
    exact hQ.2
  have hmYmx : ModP ((ymx : Int) * Q.Z) ((Q.Y : Int) - Q.X) :=
    modP_trans (by simpa only [Int.natCast_mul] using modP_of_eq hYmx) (modP_feSub Q.Y Q.X)
  have hmYpx : ModP ((ypx : Int) * Q.Z) ((Q.Y : Int) + Q.X) :=
    modP_trans (by simpa only [Int.natCast_mul] using modP_of_eq hYpx) (modP_feAdd Q.Y Q.X)
  have hmDxy : ModP ((dxy : Int) * Q.Z) ((ed2D : Int) * Q.T) := by
    apply modP_cancel hQne
    rw [show (Q.Z : Int) * ((dxy : Int) * Q.Z) = ((dxy * (Q.Z * Q.Z) : Nat) : Int) by
      simp only [Int.natCast_mul]
      ac_rfl]
    refine modP_trans (by simpa only [Int.natCast_mul, Int.mul_assoc] using modP_of_natMod hDxy) ?_
    rw [show (Q.Z : Int) * ((ed2D : Int) * Q.T) = (ed2D : Int) * ((Q.Z : Int) * Q.T) by ac_rfl]
    exact modP_mul rfl (by simpa only [Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.2)
  let Q' := if neg then Boot0.edPointNeg Q else Q
  have hQ'V : Q'.Valid := by
    cases neg <;> simp only [Q', ↓reduceIte, Bool.false_eq_true]
    exact hQ
    exact edPointNeg_valid hQ
  have hQZ' : Q'.Z = Q.Z := by
    cases neg
    rfl
    simp only [Q', ↓reduceIte, Boot0.edPointNeg, Nat.mod_eq_of_lt hQ.1.2.2.1]
  have hQY' : Q'.Y = Q.Y := by
    cases neg
    rfl
    simp only [Q', ↓reduceIte, Boot0.edPointNeg, Nat.mod_eq_of_lt hQ.1.2.1]
  have hmA : ModP ((A : Int) * Q.Z) ((feMul (feSub P.Y P.X) (feSub Q'.Y Q'.X) : Nat) : Int) := by
    have h2 := modP_mul (modP_trans (modP_of_eq hA) (modP_feMul _ _)) (modP_refl (Q.Z : Int))
    rw [Int.mul_assoc] at h2
    refine modP_trans h2 (modP_trans (modP_mul rfl ?_) (modP_symm (modP_feMul _ _)))
    cases neg
    · exact modP_trans hmYmx (modP_symm (modP_feSub Q.Y Q.X))
    · rw [hQY']
      simp only [↓reduceIte, Q', Boot0.edPointNeg]
      have hsub := modP_trans (modP_feSub Q.Y (feNeg Q.X)) (modP_sub rfl (modP_feNeg Q.X))
      rw [Int.sub_neg] at hsub
      exact modP_trans hmYpx (modP_symm hsub)
  have hmB : ModP ((B : Int) * Q.Z) ((feMul (feAdd P.Y P.X) (feAdd Q'.Y Q'.X) : Nat) : Int) := by
    have h2 := modP_mul (modP_trans (modP_of_eq hB) (modP_feMul _ _)) (modP_refl (Q.Z : Int))
    rw [Int.mul_assoc] at h2
    refine modP_trans h2 (modP_trans (modP_mul rfl ?_) (modP_symm (modP_feMul _ _)))
    cases neg
    · exact modP_trans hmYpx (modP_symm (modP_feAdd Q.Y Q.X))
    · rw [hQY']
      simp only [↓reduceIte, Q', Boot0.edPointNeg]
      have hadd := modP_trans (modP_feAdd Q.Y (feNeg Q.X)) (modP_add rfl (modP_feNeg Q.X))
      rw [← Int.sub_eq_add_neg] at hadd
      exact modP_trans hmYmx (modP_symm hadd)
  have hmD : ModP ((D : Int) * Q.Z) ((feAdd (feMul P.Z Q'.Z) (feMul P.Z Q'.Z) : Nat) : Int) := by
    rw [hQZ']
    have h2 := modP_mul (modP_trans (modP_of_eq hD) (modP_feAdd P.Z P.Z)) (modP_refl (Q.Z : Int))
    rw [Int.add_mul] at h2
    exact modP_trans h2
      (modP_symm (modP_trans (modP_feAdd _ _) (modP_add (modP_feMul P.Z Q.Z) (modP_feMul P.Z Q.Z))))
  have hmC : ModP ((C : Int) * Q.Z)
      (if neg then -((feMul (feMul ed2D P.T) Q'.T : Nat) : Int)
        else ((feMul (feMul ed2D P.T) Q'.T : Nat) : Int)) := by
    have h2 := modP_mul (modP_trans (modP_of_eq hC) (modP_feMul P.T dxy)) (modP_refl (Q.Z : Int))
    rw [Int.mul_assoc] at h2
    have h3 := modP_trans h2 (modP_mul rfl hmDxy)
    rw [show (P.T : Int) * ((ed2D : Int) * Q.T) = ((ed2D : Int) * P.T) * Q.T by ac_rfl] at h3
    cases neg
    · exact modP_trans h3
        (modP_symm (modP_trans (modP_feMul _ _) (modP_mul (modP_feMul ed2D P.T) rfl)))
    · have h5 :=
        modP_neg
          (modP_trans (modP_feMul (feMul ed2D P.T) (feNeg Q.T))
            (modP_mul (modP_feMul ed2D P.T) (modP_feNeg Q.T)))
      rw [Int.mul_neg, Int.neg_neg] at h5
      exact modP_trans h3 (modP_symm h5)
  let a := feMul (feSub P.Y P.X) (feSub Q'.Y Q'.X)
  let b := feMul (feAdd P.Y P.X) (feAdd Q'.Y Q'.X)
  let c := feMul (feMul ed2D P.T) Q'.T
  let d := feAdd (feMul P.Z Q'.Z) (feMul P.Z Q'.Z)
  let e := feSub b a
  let f := feSub d c
  let g := feAdd d c
  let h := feAdd b a
  have hmE : ModP ((E : Int) * Q.Z) e := by
    have h1 := modP_mul (modP_trans (modP_of_eq hE) (modP_feSub B A)) (modP_refl (Q.Z : Int))
    rw [Int.sub_mul] at h1
    exact modP_trans h1 (modP_trans (modP_sub hmB hmA) (modP_symm (modP_feSub b a)))
  have hmH : ModP ((H : Int) * Q.Z) h := by
    have h1 := modP_mul (modP_trans (modP_of_eq hH) (modP_feAdd B A)) (modP_refl (Q.Z : Int))
    rw [Int.add_mul] at h1
    exact modP_trans h1 (modP_trans (modP_add hmB hmA) (modP_symm (modP_feAdd b a)))
  have hmPF : ModP (((if neg then G0 else F0 : Nat) : Int) * Q.Z) f := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmC ⊢
      have h1 := modP_mul (modP_trans (modP_of_eq hF0) (modP_feSub D C)) (modP_refl (Q.Z : Int))
      rw [Int.sub_mul] at h1
      exact modP_trans h1 (modP_trans (modP_sub hmD hmC) (modP_symm (modP_feSub d c)))
    · simp only [↓reduceIte] at hmC ⊢
      have h1 := modP_mul (modP_trans (modP_of_eq hG0) (modP_feAdd D C)) (modP_refl (Q.Z : Int))
      rw [Int.add_mul] at h1
      have h2 := modP_trans h1 (modP_add hmD hmC)
      rw [← Int.sub_eq_add_neg] at h2
      exact modP_trans h2 (modP_symm (modP_feSub d c))
  have hmPG : ModP (((if neg then F0 else G0 : Nat) : Int) * Q.Z) g := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmC ⊢
      have h1 := modP_mul (modP_trans (modP_of_eq hG0) (modP_feAdd D C)) (modP_refl (Q.Z : Int))
      rw [Int.add_mul] at h1
      exact modP_trans h1 (modP_trans (modP_add hmD hmC) (modP_symm (modP_feAdd d c)))
    · simp only [↓reduceIte] at hmC ⊢
      have h1 := modP_mul (modP_trans (modP_of_eq hF0) (modP_feSub D C)) (modP_refl (Q.Z : Int))
      rw [Int.sub_mul] at h1
      have h2 := modP_trans h1 (modP_sub hmD hmC)
      rw [Int.sub_neg] at h2
      exact modP_trans h2 (modP_symm (modP_feAdd d c))
  have hprod (u v x y : Nat) (hu : ModP ((u : Int) * Q.Z) x) (hv : ModP ((v : Int) * Q.Z) y) :
      ModP (((feMul u v : Nat) : Int) * ((Q.Z * Q.Z : Nat) : Int)) ((feMul x y : Nat) : Int) := by
    have h1 := modP_mul (modP_feMul u v) (modP_refl ((Q.Z * Q.Z : Nat) : Int))
    rw [show (u : Int) * v * ((Q.Z * Q.Z : Nat) : Int) = ((u : Int) * Q.Z) * ((v : Int) * Q.Z) by
      rw [Int.natCast_mul]
      ac_rfl] at h1
    exact modP_trans h1 (modP_trans (modP_mul hu hv) (modP_symm (modP_feMul x y)))
  refine extPoint_scale_valid_equiv (P := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩)
    (Q := edPointAdd P Q') (s := Q.Z * Q.Z) (edPointAdd_valid hP hQ'V) (mod_p_mul_ne_zero hQne hQne)
    (Nat.mod_lt _ p25519_pos) (Nat.mod_lt _ p25519_pos) (Nat.mod_lt _ p25519_pos)
      (Nat.mod_lt _ p25519_pos)
    (by
      dsimp only [edPointAdd]
      rw [hX3]
      exact hprod E _ e f hmE hmPF)
    (by
      dsimp only [edPointAdd]
      rw [hY3,
        show feMul H (if neg then F0 else G0) = feMul (if neg then F0 else G0) H by
          simp only [feMul, Nat.mul_comm]]
      exact hprod _ H g h hmPG hmH)
    (by
      dsimp only [edPointAdd]
      rw [hZ3,
        show feMul F0 G0 = feMul (if neg then G0 else F0) (if neg then F0 else G0) by
          cases neg <;> simp [feMul, Nat.mul_comm]]
      exact hprod _ _ f g hmPF hmPG)
    (by
      dsimp only [edPointAdd]
      rw [hT3]
      exact hprod E H e h hmE hmH)

/-! ## 3. Comb Group-Law Chain & `[edOddAdjust r] B ≡ edScalarmultBase r` -/

theorem edPointNeg_eq_boot0 {P : ExtPoint} (hP : P.Valid) :
    Ed25519_1Bio.edPointNeg P = Boot0.edPointNeg P := by
  dsimp only [Ed25519_1Bio.edPointNeg, Boot0.edPointNeg]
  rw [Nat.mod_eq_of_lt hP.1.2.1, Nat.mod_eq_of_lt hP.1.2.2.1]

theorem edBasePow2_valid_equiv : ∀ e : Nat,
    (edBasePow2 e).Valid ∧ (edBasePow2 e).Equiv (edNMul (2 ^ e) edPointBase)
  | 0 => by
    refine ⟨edPointBase_valid, ?_⟩
    show edPointBase.Equiv (edPointAdd edPointNeutral edPointBase)
    have hNE : (edPointAdd edPointNeutral edPointBase).Equiv edPointBase := by
      constructor <;> dsimp only [edPointAdd, edPointNeutral, edPointBase] <;> decide +kernel
    exact extPointEquiv_symm hNE
  | e + 1 => by
    have ⟨hv, heq⟩ := edBasePow2_valid_equiv e
    refine ⟨edPointDouble_valid hv, ?_⟩
    dsimp only [edBasePow2]
    rw [extPointEquiv_iff_aff (edPointDouble_valid hv) (edNMul_valid edPointBase_valid (2 ^ (e +
      1))),
      aff_edPointDouble hv,
        (extPointEquiv_iff_aff hv (edNMul_valid edPointBase_valid (2 ^ e))).mp heq,
      Nat.pow_succ, Nat.mul_two, aff_edNMul_add edPointBase_valid (2 ^ e) (2 ^ e)]

private theorem edPointAdd_neutral_right (P : ExtPoint) :
    (edPointAdd P edPointNeutral).Equiv P := by
  have ha : ModP ((feMul (feSub P.Y P.X) (feSub 1 0) : Nat) : Int) ((P.Y : Int) - P.X) := by
    have := modP_trans (modP_feMul _ _)
      (modP_mul (modP_feSub P.Y P.X) (by simpa using modP_feSub 1 0))
    rwa [Int.mul_one] at this
  have hb : ModP ((feMul (feAdd P.Y P.X) (feAdd 1 0) : Nat) : Int) ((P.Y : Int) + P.X) := by
    have := modP_trans (modP_feMul _ _)
      (modP_mul (modP_feAdd P.Y P.X) (by simpa using modP_feAdd 1 0))
    rwa [Int.mul_one] at this
  have hc : ModP ((feMul (feMul ed2D P.T) 0 : Nat) : Int) 0 := by simp [feMul]
  have hd : ModP ((feAdd (feMul P.Z 1) (feMul P.Z 1) : Nat) : Int) (2 * (P.Z : Int)) := by
    have hz : ModP ((feMul P.Z 1 : Nat) : Int) P.Z := by simpa using modP_feMul P.Z 1
    have := modP_trans (modP_feAdd _ _) (modP_add hz hz)
    rwa [show (P.Z : Int) + P.Z = 2 * P.Z by omega] at this
  have he : ModP
    ((feSub (feMul (feAdd P.Y P.X) (feAdd 1 0)) (feMul (feSub P.Y P.X) (feSub 1 0)) : Nat) : Int)
      (2 * (P.X : Int)) := by
    have := modP_trans (modP_feSub _ _) (modP_sub hb ha)
    rwa [show (P.Y : Int) + P.X - ((P.Y : Int) - P.X) = 2 * P.X by omega] at this
  have hh : ModP
    ((feAdd (feMul (feAdd P.Y P.X) (feAdd 1 0)) (feMul (feSub P.Y P.X) (feSub 1 0)) : Nat) : Int)
      (2 * (P.Y : Int)) := by
    have := modP_trans (modP_feAdd _ _) (modP_add hb ha)
    rwa [show (P.Y : Int) + P.X + ((P.Y : Int) - P.X) = 2 * P.Y by omega] at this
  have hf : ModP
    ((feSub (feAdd (feMul P.Z 1) (feMul P.Z 1)) (feMul (feMul ed2D P.T) 0) : Nat) : Int)
      (2 * (P.Z : Int)) := by
    simpa only [Int.sub_zero] using modP_trans (modP_feSub _ _) (modP_sub hd hc)
  have hg : ModP
    ((feAdd (feAdd (feMul P.Z 1) (feMul P.Z 1)) (feMul (feMul ed2D P.T) 0) : Nat) : Int)
      (2 * (P.Z : Int)) := by
    simpa only [Int.add_zero] using modP_trans (modP_feAdd _ _) (modP_add hd hc)
  constructor <;> dsimp only [edPointAdd, edPointNeutral] <;> apply natMod_of_modP <;>
    simp only [Int.natCast_mul]
  · refine modP_trans
      (modP_mul (modP_trans (modP_feMul _ _) (modP_mul he hf)) (modP_refl (P.Z : Int))) ?_
    rw [show 2 * (P.X : Int) * (2 * P.Z) * P.Z = (P.X : Int) * (2 * P.Z * (2 * P.Z)) by grind]
    exact modP_symm
      (modP_mul (modP_refl (P.X : Int)) (modP_trans (modP_feMul _ _) (modP_mul hf hg)))
  · refine modP_trans
      (modP_mul (modP_trans (modP_feMul _ _) (modP_mul hg hh)) (modP_refl (P.Z : Int))) ?_
    rw [show 2 * (P.Z : Int) * (2 * P.Y) * P.Z = (P.Y : Int) * (2 * P.Z * (2 * P.Z)) by grind]
    exact modP_symm
      (modP_mul (modP_refl (P.Y : Int)) (modP_trans (modP_feMul _ _) (modP_mul hf hg)))

private theorem edPointAdd_comm_pub (P Q : ExtPoint) :
    (edPointAdd P Q).Equiv (edPointAdd Q P) := by
  have hmul (x y : Nat) : feMul x y = feMul y x := by simp only [feMul, Nat.mul_comm]
  have h3 : feMul (feMul ed2D P.T) Q.T = feMul (feMul ed2D Q.T) P.T := by
    simp only [feMul, Nat.mod_mul_mod]
    congr 1
    ac_rfl
  rw [show edPointAdd P Q = edPointAdd Q P by
    dsimp only [edPointAdd]
    rw [hmul (feSub P.Y P.X), hmul (feAdd P.Y P.X), h3, hmul P.Z]]
  exact extPointEquiv_refl _

private theorem edPointAdd_neg_right_pub {P : ExtPoint} (hP : P.Valid) :
    (edPointAdd P (Boot0.edPointNeg P)).Equiv edPointNeutral := by
  have ha : ModP ((feMul (feSub P.Y P.X) (feSub P.Y (feNeg P.X)) : Nat) : Int)
    (((P.Y : Int) - P.X) * ((P.Y : Int) + P.X)) := by
    have hs := modP_trans (modP_feSub P.Y (feNeg P.X)) (modP_sub rfl (modP_feNeg P.X))
    rw [Int.sub_neg] at hs
    exact modP_trans (modP_feMul _ _) (modP_mul (modP_feSub P.Y P.X) hs)
  have hb : ModP ((feMul (feAdd P.Y P.X) (feAdd P.Y (feNeg P.X)) : Nat) : Int)
    (((P.Y : Int) + P.X) * ((P.Y : Int) - P.X)) := by
    have hs := modP_trans (modP_feAdd P.Y (feNeg P.X)) (modP_add rfl (modP_feNeg P.X))
    rw [← Int.sub_eq_add_neg] at hs
    exact modP_trans (modP_feMul _ _) (modP_mul (modP_feAdd P.Y P.X) hs)
  have he : ModP
    ((feSub (feMul (feAdd P.Y P.X) (feAdd P.Y (feNeg P.X)))
      (feMul (feSub P.Y P.X) (feSub P.Y (feNeg P.X))) : Nat) : Int) 0 := by
    have := modP_trans (modP_feSub _ _) (modP_sub hb ha)
    rwa [show ((P.Y : Int) + P.X) * ((P.Y : Int) - P.X) - ((P.Y : Int) - P.X) *
      ((P.Y : Int) + P.X) = 0 by grind] at this
  have hh : ModP
    ((feAdd (feMul (feAdd P.Y P.X) (feAdd P.Y (feNeg P.X)))
      (feMul (feSub P.Y P.X) (feSub P.Y (feNeg P.X))) : Nat) : Int)
      (2 * ((P.Y : Int) * P.Y - (P.X : Int) * P.X)) := by
    have := modP_trans (modP_feAdd _ _) (modP_add hb ha)
    rwa [show ((P.Y : Int) + P.X) * ((P.Y : Int) - P.X) + ((P.Y : Int) - P.X) *
      ((P.Y : Int) + P.X) = 2 * ((P.Y : Int) * P.Y - (P.X : Int) * P.X) by grind] at this
  have hc : ModP ((feMul (feMul ed2D P.T) (feNeg P.T) : Nat) : Int)
    (-(2 * (edD : Int) * ((P.T : Int) * P.T))) := by
    have h2d : ModP (ed2D : Int) (2 * (edD : Int)) := by
      dsimp only [ModP, ed2D]
      rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]
      rfl
    have h1 :=
      modP_trans (modP_feMul _ _)
        (modP_mul (modP_trans (modP_feMul ed2D P.T) (modP_mul h2d rfl)) (modP_feNeg P.T))
    rwa [show 2 * (edD : Int) * P.T * -(P.T : Int) = -(2 * (edD : Int) * ((P.T : Int) * P.T)) by
      grind] at h1
  have hd : ModP ((feAdd (feMul P.Z P.Z) (feMul P.Z P.Z) : Nat) : Int)
    (2 * ((P.Z : Int) * P.Z)) := by
    have := modP_trans (modP_feAdd _ _) (modP_add (modP_feMul P.Z P.Z) (modP_feMul P.Z P.Z))
    rwa [show (P.Z : Int) * P.Z + (P.Z : Int) * P.Z = 2 * ((P.Z : Int) * P.Z) by grind] at this
  have hf : ModP
    ((feSub (feAdd (feMul P.Z P.Z) (feMul P.Z P.Z)) (feMul (feMul ed2D P.T) (feNeg P.T)) : Nat) :
      Int)
      (2 * ((P.Y : Int) * P.Y - (P.X : Int) * P.X)) := by
    have h1 := modP_trans (modP_feSub _ _) (modP_sub hd hc)
    have hQc : ModP ((P.Y : Int) * P.Y)
      ((P.X : Int) * P.X + (P.Z : Int) * P.Z + (edD : Int) * ((P.T : Int) * P.T)) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using modP_of_natMod hP.1.2.2.2.2.1
    rw [show 2 * ((P.Z : Int) * P.Z) - -(2 * (edD : Int) * ((P.T : Int) * P.T)) =
      2 * ((P.X : Int) * P.X + (P.Z : Int) * P.Z + (edD : Int) * ((P.T : Int) * P.T) -
        (P.X : Int) * P.X) by grind] at h1
    exact modP_trans h1
      (modP_symm (modP_mul (modP_refl (2 : Int)) (modP_sub hQc (modP_refl ((P.X : Int) * P.X)))))
  constructor <;>
  · dsimp only [edPointAdd, Boot0.edPointNeg, edPointNeutral]
    rw [Nat.mod_eq_of_lt hP.1.2.1, Nat.mod_eq_of_lt hP.1.2.2.1]
    apply natMod_of_modP
    simp only [Int.natCast_mul]
    first
    | simpa using modP_mul (modP_trans (modP_feMul _ (feSub (feAdd (feMul P.Z P.Z) (feMul P.Z P.Z))
        (feMul (feMul ed2D P.T) (feNeg P.T)))) (modP_mul he (modP_refl _))) (modP_refl (1 : Int))
    | (have hL := modP_trans (modP_feMul (feAdd (feAdd (feMul P.Z P.Z) (feMul P.Z P.Z))
        (feMul (feMul ed2D P.T) (feNeg P.T))) _) (modP_mul (modP_refl _) hh)
       have hR := modP_trans (modP_feMul _ (feAdd (feAdd (feMul P.Z P.Z) (feMul P.Z P.Z))
        (feMul (feMul ed2D P.T) (feNeg P.T)))) (modP_mul hf (modP_refl _))
       simpa only [Int.natCast_one, Int.mul_one, Int.one_mul] using modP_trans hL (by
           rw [Int.mul_comm]
           exact modP_symm hR))

theorem edZMul_add_pub {P : ExtPoint} (hP : P.Valid) (a b : Int) :
    (edZMul (a + b) P).Equiv (edPointAdd (edZMul a P) (edZMul b P)) := by
  have hAffNeut (Q : ExtPoint) (hQ : Q.Valid) : affAdd (aff Q) (aff edPointNeutral) = aff Q := by
    rw [← aff_edPointAdd hQ edPointNeutral_valid]
    exact (extPointEquiv_iff_aff (edPointAdd_valid hQ edPointNeutral_valid) hQ).mp
      (edPointAdd_neutral_right Q)
  have hAffComm (Q R : ExtPoint) (hQ : Q.Valid) (hR : R.Valid) : affAdd (aff Q) (aff R) =
    affAdd (aff R) (aff Q) := by
    rw [← aff_edPointAdd hQ hR, ← aff_edPointAdd hR hQ]
    exact (extPointEquiv_iff_aff (edPointAdd_valid hQ hR) (edPointAdd_valid hR hQ)).mp
      (edPointAdd_comm_pub Q R)
  have hAffAssoc (Q R S : ExtPoint) (hQ : Q.Valid) (hR : R.Valid) (hS : S.Valid) :
      affAdd (affAdd (aff Q) (aff R)) (aff S) = affAdd (aff Q) (affAdd (aff R) (aff S)) := by
    rw [← aff_edPointAdd hQ hR, ← aff_edPointAdd (edPointAdd_valid hQ hR) hS,
      ← aff_edPointAdd hR hS, ← aff_edPointAdd hQ (edPointAdd_valid hR hS)]
    exact (extPointEquiv_iff_aff (edPointAdd_valid (edPointAdd_valid hQ hR) hS)
      (edPointAdd_valid hQ (edPointAdd_valid hR hS))).mp (Boot0.edPointAdd_assoc hQ hR hS)
  have hAffNeg (Q : ExtPoint) (hQ : Q.Valid) : affAdd (aff Q) (aff (Boot0.edPointNeg Q)) =
    aff edPointNeutral := by
    rw [← aff_edPointAdd hQ (edPointNeg_valid hQ)]
    exact (extPointEquiv_iff_aff (edPointAdd_valid hQ (edPointNeg_valid hQ))
      edPointNeutral_valid).mp (edPointAdd_neg_right_pub hQ)
  have hNegAdd (Q R : ExtPoint) (hQ : Q.Valid) (hR : R.Valid) :
      aff (Boot0.edPointNeg (edPointAdd Q R)) =
        affAdd (aff (Boot0.edPointNeg Q)) (aff (Boot0.edPointNeg R)) := by
    have hQR := edPointAdd_valid hQ hR
    have hNQ := edPointNeg_valid hQ
    have hNR := edPointNeg_valid hR
    have hsum : affAdd (aff (edPointAdd Q R))
      (affAdd (aff (Boot0.edPointNeg Q)) (aff (Boot0.edPointNeg R))) = aff edPointNeutral := by
      rw [aff_edPointAdd hQ hR, hAffComm _ _ hNQ hNR, ← aff_edPointAdd hNR hNQ,
        hAffAssoc Q R _ hQ hR (edPointAdd_valid hNR hNQ), aff_edPointAdd hNR hNQ,
        ← hAffAssoc R _ _ hR hNR hNQ, hAffNeg R hR, hAffComm _ _ edPointNeutral_valid hNQ,
          hAffNeut _ hNQ, hAffNeg Q hQ]
    have huniq := congrArg (affAdd (aff (Boot0.edPointNeg (edPointAdd Q R)))) hsum
    rw [← aff_edPointAdd hNQ hNR] at huniq
    rw [← hAffAssoc _ _ _ (edPointNeg_valid hQR) hQR (edPointAdd_valid hNQ hNR),
      hAffComm _ _ (edPointNeg_valid hQR) hQR, hAffNeg _ hQR,
      hAffComm _ _ edPointNeutral_valid (edPointAdd_valid hNQ hNR),
        hAffNeut _ (edPointAdd_valid hNQ hNR),
      hAffNeut _ (edPointNeg_valid hQR), aff_edPointAdd hNQ hNR] at huniq
    exact huniq.symm
  have hNegNMulAdd (x y : Nat) :
      aff (Boot0.edPointNeg (edNMul (x + y) P)) =
        affAdd (aff (Boot0.edPointNeg (edNMul x P))) (aff (Boot0.edPointNeg (edNMul y P))) := by
    have hEq : (edNMul (x + y) P).Equiv (edPointAdd (edNMul x P) (edNMul y P)) := by
      rw [extPointEquiv_iff_aff (edNMul_valid hP _)
        (edPointAdd_valid (edNMul_valid hP _) (edNMul_valid hP _)),
        aff_edPointAdd (edNMul_valid hP _) (edNMul_valid hP _)]
      exact aff_edNMul_add hP x y
    rw [(extPointEquiv_iff_aff (edPointNeg_valid (edNMul_valid hP _))
      (edPointNeg_valid (edPointAdd_valid (edNMul_valid hP _) (edNMul_valid hP _)))).mp
      (edPointNeg_congr (edNMul_valid hP _)
        (edPointAdd_valid (edNMul_valid hP _) (edNMul_valid hP _)) hEq)]
    exact hNegAdd _ _ (edNMul_valid hP _) (edNMul_valid hP _)
  have hSubNat (m n : Nat) :
      aff (edZMul ((m : Int) - n) P) =
        affAdd (aff (edNMul m P)) (aff (Boot0.edPointNeg (edNMul n P))) := by
    by_cases hle : n ≤ m
    · rw [← Int.ofNat_sub hle]
      change aff (edNMul (m - n) P) = _
      have hm := aff_edNMul_add hP (m - n) n
      rw [Nat.sub_add_cancel hle] at hm
      rw [hm, hAffAssoc _ _ _ (edNMul_valid hP _) (edNMul_valid hP _)
        (edPointNeg_valid (edNMul_valid hP _)),
        hAffNeg _ (edNMul_valid hP _), hAffNeut _ (edNMul_valid hP _)]
    · have hlt : m < n := Nat.lt_of_not_ge hle
      rw [show (m : Int) - n = Int.negSucc (n - m - 1) by omega]
      change aff (Boot0.edPointNeg (edNMul (n - m - 1 + 1) P)) = _
      rw [show n - m - 1 + 1 = n - m by omega]
      have hn := hNegNMulAdd (n - m) m
      rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)] at hn
      rw [hn, hAffComm _ _ (edPointNeg_valid (edNMul_valid hP _))
        (edPointNeg_valid (edNMul_valid hP _)),
        ← hAffAssoc _ _ _ (edNMul_valid hP _) (edPointNeg_valid (edNMul_valid hP _))
          (edPointNeg_valid (edNMul_valid hP _)),
        hAffNeg _ (edNMul_valid hP _),
          hAffComm _ _ edPointNeutral_valid (edPointNeg_valid (edNMul_valid hP _)),
        hAffNeut _ (edPointNeg_valid (edNMul_valid hP _))]
  rw [extPointEquiv_iff_aff (edZMul_valid hP (a +
    b)) (edPointAdd_valid (edZMul_valid hP a) (edZMul_valid hP b)),
    aff_edPointAdd (edZMul_valid hP a) (edZMul_valid hP b)]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact aff_edNMul_add hP m n
    | negSucc n =>
      rw [show Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]
        omega]
      exact hSubNat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [show Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]
        omega,
        hSubNat n (m + 1),
          hAffComm _ _ (edNMul_valid hP n) (edPointNeg_valid (edNMul_valid hP (m + 1)))]
      rfl
    | negSucc n =>
      rw [show Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) from rfl]
      dsimp only [edZMul]
      rw [show m + n + 1 + 1 = (m + 1) + (n + 1) by omega]
      exact hNegNMulAdd (m + 1) (n + 1)

theorem edZMul_neg_pub {P : ExtPoint} (hP : P.Valid) (a : Int) :
    (edZMul (-a) P).Equiv (Boot0.edPointNeg (edZMul a P)) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change edPointNeutral.Equiv (Boot0.edPointNeg edPointNeutral)
      constructor <;> decide +kernel
    | succ n => exact extPointEquiv_refl _
  | negSucc n =>
    have hV := edNMul_valid hP (n + 1)
    have hX : feNeg (feNeg (edNMul (n + 1) P).X) = (edNMul (n + 1) P).X := by
      have h1 := modP_trans (modP_feNeg _) (modP_neg (modP_feNeg (edNMul (n + 1) P).X))
      rw [Int.neg_neg] at h1
      have h2 := natMod_of_modP h1
      rwa [Nat.mod_eq_of_lt (feNeg_lt _), Nat.mod_eq_of_lt hV.1.1] at h2
    exact extPointEquiv_symm (by
      show (Boot0.edPointNeg (Boot0.edPointNeg (edNMul (n + 1) P))).Equiv (edNMul (n + 1) P)
      dsimp only [Boot0.edPointNeg]
      rw [hX, Nat.mod_eq_of_lt hV.1.2.1, Nat.mod_eq_of_lt hV.1.2.1, Nat.mod_eq_of_lt hV.1.2.2.1,
        Nat.mod_eq_of_lt hV.1.2.2.1]
      exact ⟨rfl, rfl⟩)

theorem edZMul_double_pub {P : ExtPoint} (hP : P.Valid) (a : Int) :
    (edPointDouble (edZMul a P)).Equiv (edZMul (2 * a) P) := by
  rw [extPointEquiv_iff_aff (edPointDouble_valid (edZMul_valid hP a)) (edZMul_valid hP (2 * a)),
    aff_edPointDouble (edZMul_valid hP a), Int.two_mul,
    (extPointEquiv_iff_aff (edZMul_valid hP (a + a))
      (edPointAdd_valid (edZMul_valid hP a) (edZMul_valid hP a))).mp (edZMul_add_pub hP a a),
    aff_edPointAdd (edZMul_valid hP a) (edZMul_valid hP a)]

theorem edCombPoint_valid_equiv (c : Fin 2) (idx : Fin 8) :
    (edCombPoint c idx).Valid ∧
      (edCombPoint c idx).Equiv (edZMul (edCombCoeffInt c idx) edPointBase) := by
  have hTooth (e : Nat) (b : Bool) : (edSignedTooth e b).Valid ∧
      (edSignedTooth e b).Equiv
        (edZMul ((if b then (1 : Int) else -1) * (2 : Int) ^ e) edPointBase) := by
    have ⟨hv, heq⟩ := edBasePow2_valid_equiv e
    cases b
    · simp only [edSignedTooth, Bool.false_eq_true, ↓reduceIte, edPointNeg_eq_boot0 hv]
      refine ⟨edPointNeg_valid hv, ?_⟩
      rw [show ((-1 : Int) * (2 : Int) ^ e) = -((2 ^ e : Nat) : Int) by simp]
      exact extPointEquiv_trans (edPointNeg_valid (edNMul_valid edPointBase_valid (2 ^ e)))
        (edPointNeg_congr hv (edNMul_valid edPointBase_valid (2 ^ e)) heq)
        (extPointEquiv_symm (edZMul_neg_pub edPointBase_valid ((2 ^ e : Nat) : Int)))
    · simp only [edSignedTooth, ↓reduceIte, Int.one_mul]
      rw [show ((2 : Int) ^ e) = ((2 ^ e : Nat) : Int) by simp]
      exact ⟨hv, heq⟩
  have hCombine {P Q : ExtPoint} {a b : Int} (hP : P.Valid) (hQ : Q.Valid)
      (heP : P.Equiv (edZMul a edPointBase)) (heQ : Q.Equiv (edZMul b edPointBase)) :
      (edPointAdd P Q).Valid ∧ (edPointAdd P Q).Equiv (edZMul (a + b) edPointBase) :=
    ⟨edPointAdd_valid hP hQ, extPointEquiv_trans
      (edPointAdd_valid (edZMul_valid edPointBase_valid a) (edZMul_valid edPointBase_valid b))
      (edPointAdd_congr hP (edZMul_valid edPointBase_valid a) hQ (edZMul_valid edPointBase_valid b)
        heP heQ)
      (extPointEquiv_symm (edZMul_add_pub edPointBase_valid a b))⟩
  let sh := 32 * c.val
  have h0 := hTooth sh ((idx.val &&& 1) == 1)
  have h1 := hTooth (64 + sh) (((idx.val >>> 1) &&& 1) == 1)
  have h2 := hTooth (128 + sh) (((idx.val >>> 2) &&& 1) == 1)
  have h3 := edBasePow2_valid_equiv (192 + sh)
  have h32 := hCombine (a := (2 : Int) ^ (192 + sh)) h3.1 h2.1
    (by
      rw [show ((2 : Int) ^ (192 + sh)) = ((2 ^ (192 + sh) : Nat) : Int) by simp]
      exact h3.2) h2.2
  have h10 := hCombine h1.1 h0.1 h1.2 h0.2
  have hTot := hCombine h32.1 h10.1 h32.2 h10.2
  simpa only [edCombPoint, edCombCoeffInt, Int.add_assoc] using hTot

private theorem edScalarmultAux_add (a b k : Nat) (P Q : ExtPoint) :
    edScalarmultAux (a + b) k P Q = edScalarmultAux b k P (edScalarmultAux a (k / 2 ^ b) P Q) := by
  induction a generalizing Q with
  | zero => simp [edScalarmultAux]
  | succ m ih =>
    rw [Nat.succ_add]
    dsimp only [edScalarmultAux]
    rw [show k / 2 ^ (m + b) = k / 2 ^ b / 2 ^ m by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add,
      Nat.add_comm], ← ih]

/-- Order of Ed25519 base point `B`: `[edL] B ≡ edPointNeutral` (checked in four 64-bit chunks
to keep kernel recursion depth `< 100`). -/
theorem edScalarmult_edL_equiv_neutral :
    (edScalarmult edL edPointBase).Equiv edPointNeutral := by
  let q1 := edScalarmultAux 64 (edL / 2 ^ 192) edPointBase edPointNeutral
  let q2 := edScalarmultAux 64 (edL / 2 ^ 128) edPointBase q1
  let q3 := edScalarmultAux 64 (edL / 2 ^ 64) edPointBase q2
  let q4 := edScalarmultAux 64 edL edPointBase q3
  have hEq : edScalarmult edL edPointBase = q4 := by
    dsimp only [edScalarmult, q4, q3, q2, q1]
    rw [show (256 : Nat) = 64 + 192 from rfl, edScalarmultAux_add,
      show (192 : Nat) = 64 + 128 from rfl, edScalarmultAux_add,
      show (128 : Nat) = 64 + 64 from rfl, edScalarmultAux_add]
  have hok : (q4.X * 1) % p25519 = (0 * q4.Z) % p25519 ∧ (q4.Y * 1) % p25519 =
    (1 * q4.Z) % p25519 := by
    decide +kernel
  rwa [hEq]

/-- `[edOddAdjust r] B ≡ edScalarmultBase r` for every `ValidCombScalar r`. -/
theorem edZMul_edOddAdjust_equiv_edScalarmultBase {r : Nat} (hr : ValidCombScalar r) :
    (edZMul (edOddAdjust r : Int) edPointBase).Equiv (edScalarmultBase r) := by
  have hLlt : edL < 2 ^ 256 := by decide +kernel
  have hNML : (edNMul edL edPointBase).Equiv edPointNeutral :=
    extPointEquiv_trans (Boot0.edScalarmult_valid edPointBase_valid edL)
      (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hLlt))
        edScalarmult_edL_equiv_neutral
  unfold edOddAdjust edScalarmultBase
  by_cases hodd : r % 2 = 1
  · simp only [hodd, ↓reduceIte]
    exact extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid (by
        rcases hr with ⟨_, h⟩ | h
        exact h
        omega))
  · simp only [hodd, ↓reduceIte]
    have hrL : r + edL < 2 ^ 256 := by
      rcases hr with ⟨h1, _⟩ | h
      exact absurd h1 hodd
      exact h
    change (edNMul (r + edL) edPointBase).Equiv (edScalarmult r edPointBase)
    have hAdd : (edNMul (r + edL) edPointBase).Equiv
      (edPointAdd (edNMul r edPointBase) (edNMul edL edPointBase)) := by
      rw [extPointEquiv_iff_aff (edNMul_valid edPointBase_valid (r + edL))
        (edPointAdd_valid (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL)),
        aff_edPointAdd (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL)]
      exact aff_edNMul_add edPointBase_valid r edL
    have hStep1 :=
      extPointEquiv_trans
        (edPointAdd_valid (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL))
          hAdd
      (edPointAdd_congr (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid r)
        (edNMul_valid edPointBase_valid edL) edPointNeutral_valid (extPointEquiv_refl _) hNML)
    exact extPointEquiv_trans (edNMul_valid edPointBase_valid r)
      (extPointEquiv_trans
        (edPointAdd_valid (edNMul_valid edPointBase_valid r) edPointNeutral_valid) hStep1
        (edPointAdd_neutral_right (edNMul r edPointBase)))
      (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid (by omega)))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
