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
  dsimp only [ModP] at *; rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem modP_sub {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) : ModP (a - c) (b - d) :=
    by
  dsimp only [ModP] at *; rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem modP_neg {a b : Int} (h : ModP a b) : ModP (-a) (-b) := by
  simpa using modP_sub (a := 0) (b := 0) rfl h

private theorem modP_mul {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) : ModP (a * c) (b * d) :=
    by
  dsimp only [ModP] at *; rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem modP_of_natMod {a b : Nat} (h : a % p25519 =
    b % p25519) : ModP (a : Int) (b : Int) := by
  dsimp only [ModP]; rw [← Int.natCast_emod, ← Int.natCast_emod, h]

private theorem natMod_of_modP {a b : Nat} (h : ModP (a : Int) (b : Int)) : a % p25519 =
    b % p25519 := by
  dsimp only [ModP] at h
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

private theorem modP_natMod_left (a : Nat) : ModP ((a % p25519 : Nat) : Int) (a : Int) := by
  dsimp only [ModP]; rw [Int.natCast_emod, Int.emod_emod]

private theorem feAdd_lt (a b : Nat) : feAdd a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feSub_lt (a b : Nat) : feSub a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feNeg_lt (a : Nat) : feNeg a < p25519 := Nat.mod_lt _ p25519_pos
private theorem feMul_lt (a b : Nat) : feMul a b < p25519 := Nat.mod_lt _ p25519_pos

private theorem modP_of_eq {a b : Nat} (h : a % p25519 = b) : ModP (a : Int) (b : Int) := by
  dsimp only [ModP]; rw [← Int.natCast_emod, h]
  by_cases hlt : b < p25519
  · rw [← Int.natCast_emod, Nat.mod_eq_of_lt hlt]
  · exact absurd (h ▸ Nat.mod_lt a p25519_pos) hlt

private theorem modP_feAdd (a b : Nat) : ModP ((feAdd a b : Nat) : Int) ((a : Int) + (b : Int)) :=
    by
  dsimp only [ModP, feAdd]; rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add]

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
    rw [hbm, Int.mul_add, Int.mul_one]; omega
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem modP_feNeg (a : Nat) : ModP ((feNeg a : Nat) : Int) (-(a : Int)) := by
  simpa [feNeg] using modP_feSub 0 a

private theorem modP_feMul (a b : Nat) : ModP ((feMul a b : Nat) : Int) ((a : Int) * (b : Int)) :=
    by
  dsimp only [ModP, feMul]; rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]

private theorem modP_feSqr (a : Nat) : ModP ((feSqr a : Nat) : Int) ((a : Int) * (a : Int)) := by
  dsimp only [ModP, feSqr]; rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]

private theorem modP_cancel {k : Nat} {x y : Int} (hk : k % p25519 ≠ 0)
    (h : ModP ((k : Int) * x) ((k : Int) * y)) : ModP x y := by
  have hdvd : (p25519 : Int) ∣ (k : Int) * (x - y) := by
    rw [Int.mul_sub, Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  have hcop : Nat.Coprime p25519 k := by
    rcases p25519_prime.2 _ (Nat.gcd_dvd_left p25519 k) with h1 | hp
    · exact h1
    · exfalso; exact hk (Nat.mod_eq_zero_of_dvd (hp ▸ Nat.gcd_dvd_right p25519 k))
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
    · exfalso; exact ha (Nat.mod_eq_zero_of_dvd (hp ▸ Nat.gcd_dvd_right p25519 a))
  exact hb (Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hd))

private theorem extPoint_scale_valid_equiv {P Q : ExtPoint} {s : Nat}
    (hQ : Q.Valid) (hs : s % p25519 ≠ 0)
    (hXlt : P.X < p25519) (hYlt : P.Y < p25519) (hZlt : P.Z < p25519) (hTlt : P.T < p25519)
    (hX : ModP ((P.X : Int) * (s : Int)) (Q.X : Int))
    (hY : ModP ((P.Y : Int) * (s : Int)) (Q.Y : Int))
    (hZ : ModP ((P.Z : Int) * (s : Int)) (Q.Z : Int))
    (hT : ModP ((P.T : Int) * (s : Int)) (Q.T : Int)) :
    P.Valid ∧ P.Equiv Q := by
  have hs2 : (s * s) % p25519 ≠ 0 := mod_p_mul_ne_zero hs hs
  have hPZne : P.Z ≠ 0 := by
    intro h0
    have h0' : ModP (0 : Int) (Q.Z : Int) := by simpa [h0] using hZ
    have hQz : Q.Z % p25519 = 0 := (natMod_of_modP h0').symm
    exact hQ.2 (by rw [← Nat.mod_eq_of_lt hQ.1.2.2.1]; exact hQz)
  have hEq : P.Equiv Q := by
    constructor
    · apply natMod_of_modP; apply modP_cancel hs
      have h1 : (s : Int) * ((P.X * Q.Z : Nat) : Int) = ((P.X : Int) * (s : Int)) * (Q.Z : Int) :=
        by
        rw [Int.natCast_mul]; ac_rfl
      have h2 : (s : Int) * ((Q.X * P.Z : Nat) : Int) = (Q.X : Int) * ((P.Z : Int) * (s : Int)) :=
        by
        rw [Int.natCast_mul]; ac_rfl
      rw [h1, h2]; exact modP_trans (modP_mul hX rfl) (modP_symm (modP_mul rfl hZ))
    · apply natMod_of_modP; apply modP_cancel hs
      have h1 : (s : Int) * ((P.Y * Q.Z : Nat) : Int) = ((P.Y : Int) * (s : Int)) * (Q.Z : Int) :=
        by
        rw [Int.natCast_mul]; ac_rfl
      have h2 : (s : Int) * ((Q.Y * P.Z : Nat) : Int) = (Q.Y : Int) * ((P.Z : Int) * (s : Int)) :=
        by
        rw [Int.natCast_mul]; ac_rfl
      rw [h1, h2]; exact modP_trans (modP_mul hY rfl) (modP_symm (modP_mul rfl hZ))
  have hXY : (P.X * P.Y) % p25519 = (P.Z * P.T) % p25519 := by
    apply natMod_of_modP; apply modP_cancel hs2
    have hL : ((s * s : Nat) : Int) * ((P.X * P.Y : Nat) : Int) =
        ((P.X : Int) * (s : Int)) * ((P.Y : Int) * (s : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    have hR : ((s * s : Nat) : Int) * ((P.Z * P.T : Nat) : Int) =
        ((P.Z : Int) * (s : Int)) * ((P.T : Int) * (s : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [hL, hR]
    have hQxy : ModP ((Q.X : Int) * (Q.Y : Int)) ((Q.Z : Int) * (Q.T : Int)) := by
      simpa only [Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.2
    exact modP_trans (modP_mul hX hY) (modP_trans hQxy (modP_symm (modP_mul hZ hT)))
  have hCurve : (P.Y * P.Y) % p25519 = (P.X * P.X + P.Z * P.Z + edD * (P.T * P.T)) % p25519 := by
    apply natMod_of_modP; apply modP_cancel hs2
    have hL : ((s * s : Nat) : Int) * ((P.Y * P.Y : Nat) : Int) =
        ((P.Y : Int) * (s : Int)) * ((P.Y : Int) * (s : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    have hR : ((s * s : Nat) : Int) * ((P.X * P.X + P.Z * P.Z + edD * (P.T * P.T) : Nat) : Int) =
        ((P.X : Int) * (s : Int)) * ((P.X : Int) * (s : Int)) +
        ((P.Z : Int) * (s : Int)) * ((P.Z : Int) * (s : Int)) +
        (edD : Int) * (((P.T : Int) * (s : Int)) * ((P.T : Int) * (s : Int))) := by
      simp only [Int.natCast_add, Int.natCast_mul]; grind
    rw [hL, hR]
    have hQc : ModP ((Q.Y : Int) * (Q.Y : Int))
        ((Q.X : Int) * (Q.X : Int) + (Q.Z : Int) * (Q.Z : Int) +
          (edD : Int) * ((Q.T : Int) * (Q.T : Int))) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.1
    exact modP_trans (modP_mul hY hY) (modP_trans hQc (modP_symm
      (modP_add (modP_add (modP_mul hX hX) (modP_mul hZ hZ)) (modP_mul rfl (modP_mul hT hT)))))
  exact ⟨⟨⟨hXlt, hYlt, hZlt, hTlt, hCurve, hXY⟩, hPZne⟩, hEq⟩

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
  have hQne : Q.Z % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt hQ.1.2.2.1]; exact hQ.2
  have h4ne : 4 % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt p25519_gt4]; decide
  have hmYmx : ModP ((ymx : Int) * (Q.Z : Int)) ((Q.Y : Int) - (Q.X : Int)) :=
    modP_trans (by simpa only [Int.natCast_mul] using modP_of_eq hYmx) (modP_feSub Q.Y Q.X)
  have hmYpx : ModP ((ypx : Int) * (Q.Z : Int)) ((Q.Y : Int) + (Q.X : Int)) :=
    modP_trans (by simpa only [Int.natCast_mul] using modP_of_eq hYpx) (modP_feAdd Q.Y Q.X)
  let Q4 : ExtPoint :=
    ⟨(4 * Q.X) % p25519, (4 * Q.Y) % p25519, (4 * Q.Z) % p25519, (4 * Q.T) % p25519⟩
  have hQ4 : Q4.Valid ∧ Q4.Equiv Q := by
    have h4Z : (4 * Q.Z) % p25519 ≠ 0 := mod_p_mul_ne_zero h4ne hQne
    have hQxy : ModP ((Q.X : Int) * (Q.Y : Int)) ((Q.Z : Int) * (Q.T : Int)) := by
      simpa only [Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.2
    have hQc : ModP ((Q.Y : Int) * (Q.Y : Int))
        ((Q.X : Int) * (Q.X : Int) + (Q.Z : Int) * (Q.Z : Int) +
          (edD : Int) * ((Q.T : Int) * (Q.T : Int))) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.1
    have h4sq : ∀ v : Nat, ModP (((4 * v % p25519 : Nat) : Int) * ((4 * v % p25519 : Nat) : Int))
        ((16 : Int) * ((v : Int) * (v : Int))) := fun v => by
      have h1 := modP_mul (modP_natMod_left (4 * v)) (modP_natMod_left (4 * v))
      have heq : ((4 * v : Nat) : Int) * ((4 * v : Nat) : Int) =
        (16 : Int) * ((v : Int) * (v : Int)) := by
        rw [Int.natCast_mul]; change (4 : Int) * (v : Int) * ((4 : Int) * (v : Int)) = _; grind
      rwa [heq] at h1
    refine ⟨⟨⟨Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos,
      Nat.mod_lt _ p25519_pos, ?_, ?_⟩, h4Z⟩, ?_⟩
    · apply natMod_of_modP
      simp only [Int.natCast_add, Int.natCast_mul]
      have hR :=
        modP_add (modP_add (h4sq Q.X) (h4sq Q.Z)) (modP_mul (modP_refl (edD : Int)) (h4sq Q.T))
      have h16 := modP_mul (a := (16 : Int)) (b := (16 : Int)) rfl hQc
      have heq : (16 : Int) * ((Q.X : Int) * (Q.X : Int) + (Q.Z : Int) * (Q.Z : Int) +
          (edD : Int) * ((Q.T : Int) * (Q.T : Int))) =
          (16 : Int) * ((Q.X : Int) * (Q.X : Int)) + (16 : Int) * ((Q.Z : Int) * (Q.Z : Int)) +
          (edD : Int) * ((16 : Int) * ((Q.T : Int) * (Q.T : Int))) := by grind
      exact modP_trans (h4sq Q.Y) (modP_trans h16 (by rw [heq]; exact modP_symm hR))
    · apply natMod_of_modP
      simp only [Int.natCast_mul]
      have hL := modP_mul (modP_natMod_left (4 * Q.X)) (modP_natMod_left (4 * Q.Y))
      have hR := modP_mul (modP_natMod_left (4 * Q.Z)) (modP_natMod_left (4 * Q.T))
      have h16 := modP_mul (a := (16 : Int)) (b := (16 : Int)) rfl hQxy
      have hL' : ((4 * Q.X : Nat) : Int) * ((4 * Q.Y : Nat) : Int) =
        (16 : Int) * ((Q.X : Int) * (Q.Y : Int)) := by
        simp only [Int.natCast_mul]; grind
      have hR' : ((4 * Q.Z : Nat) : Int) * ((4 * Q.T : Nat) : Int) =
        (16 : Int) * ((Q.Z : Int) * (Q.T : Int)) := by
        simp only [Int.natCast_mul]; grind
      rw [hL'] at hL; rw [hR'] at hR
      exact modP_trans hL (modP_trans h16 (modP_symm hR))
    · constructor
      · apply natMod_of_modP; simp only [Int.natCast_mul]
        have h1 := modP_mul (modP_natMod_left (4 * Q.X)) (modP_refl (Q.Z : Int))
        have h2 := modP_mul (modP_refl (Q.X : Int)) (modP_natMod_left (4 * Q.Z))
        simp only [Int.natCast_mul] at h1 h2
        exact modP_trans h1 (by rw [show ((4 : Nat) : Int) * (Q.X : Int) * (Q.Z : Int) =
          (Q.X : Int) * (((4 : Nat) : Int) * (Q.Z : Int)) by ac_rfl]; exact modP_symm h2)
      · apply natMod_of_modP; simp only [Int.natCast_mul]
        have h1 := modP_mul (modP_natMod_left (4 * Q.Y)) (modP_refl (Q.Z : Int))
        have h2 := modP_mul (modP_refl (Q.Y : Int)) (modP_natMod_left (4 * Q.Z))
        simp only [Int.natCast_mul] at h1 h2
        exact modP_trans h1 (by rw [show ((4 : Nat) : Int) * (Q.Y : Int) * (Q.Z : Int) =
          (Q.Y : Int) * (((4 : Nat) : Int) * (Q.Z : Int)) by ac_rfl]; exact modP_symm h2)
  let P : ExtPoint := ⟨X % p25519, Y % p25519, Z % p25519, T % p25519⟩
  have hS := extPoint_scale_valid_equiv (P := P) hQ4.1 hQne
    (Nat.mod_lt _ p25519_pos) (Nat.mod_lt _ p25519_pos) (Nat.mod_lt _ p25519_pos)
      (Nat.mod_lt _ p25519_pos)
    ?_ ?_ ?_ ?_
  · exact ⟨hS.1, extPointEquiv_trans hQ4.1 hS.2 hQ4.2⟩
  · dsimp only [P, Q4]; rw [hX]
    have h1 := modP_trans (modP_feAdd _ _) (modP_add (modP_feSub ypx ymx) (modP_feSub ypx ymx))
    have h2 := modP_mul h1 (modP_refl (Q.Z : Int))
    have h3 : ((ypx : Int) - (ymx : Int) + ((ypx : Int) - (ymx : Int))) * (Q.Z : Int) =
        2 * ((ypx : Int) * (Q.Z : Int) - (ymx : Int) * (Q.Z : Int)) := by grind
    rw [h3] at h2
    have h4 := modP_mul (modP_refl (2 : Int)) (modP_sub hmYpx hmYmx)
    have h5 : (2 : Int) * ((Q.Y : Int) + (Q.X : Int) - ((Q.Y : Int) - (Q.X : Int))) =
      ((4 * Q.X : Nat) : Int) := by
      rw [Int.natCast_mul]; grind
    rw [h5] at h4
    exact modP_trans h2 (modP_trans h4 (modP_symm (modP_natMod_left _)))
  · dsimp only [P, Q4]; rw [hY]
    have h1 := modP_trans (modP_feAdd _ _) (modP_add (modP_feAdd ypx ymx) (modP_feAdd ypx ymx))
    have h2 := modP_mul h1 (modP_refl (Q.Z : Int))
    have h3 : ((ypx : Int) + (ymx : Int) + ((ypx : Int) + (ymx : Int))) * (Q.Z : Int) =
        2 * ((ypx : Int) * (Q.Z : Int) + (ymx : Int) * (Q.Z : Int)) := by grind
    rw [h3] at h2
    have h4 := modP_mul (modP_refl (2 : Int)) (modP_add hmYpx hmYmx)
    have h5 : (2 : Int) * ((Q.Y : Int) + (Q.X : Int) + ((Q.Y : Int) - (Q.X : Int))) =
      ((4 * Q.Y : Nat) : Int) := by
      rw [Int.natCast_mul]; grind
    rw [h5] at h4
    exact modP_trans h2 (modP_trans h4 (modP_symm (modP_natMod_left _)))
  · dsimp only [P, Q4]; rw [hZ]
    have h4z : ((4 : Nat) : Int) * (Q.Z : Int) = ((4 * Q.Z : Nat) : Int) := by rw [Int.natCast_mul]
    rw [h4z]; exact modP_symm (modP_natMod_left _)
  · dsimp only [P, Q4]; rw [hT]
    apply modP_cancel hQne
    have h1 := modP_trans (modP_feMul _ _) (modP_mul (modP_feSub ypx ymx) (modP_feAdd ypx ymx))
    have hL : (Q.Z : Int) * (((feMul (feSub ypx ymx) (feAdd ypx ymx) : Nat) : Int) * (Q.Z : Int)) =
        ((feMul (feSub ypx ymx) (feAdd ypx ymx) : Nat) : Int) * ((Q.Z : Int) * (Q.Z : Int)) := by
          ac_rfl
    rw [hL]
    have h2 := modP_mul h1 (modP_refl ((Q.Z : Int) * (Q.Z : Int)))
    have h3 : ((ypx : Int) - (ymx : Int)) * ((ypx : Int) +
      (ymx : Int)) * ((Q.Z : Int) * (Q.Z : Int)) =
        ((ypx : Int) * (Q.Z : Int) - (ymx : Int) * (Q.Z : Int)) *
        ((ypx : Int) * (Q.Z : Int) + (ymx : Int) * (Q.Z : Int)) := by grind
    rw [h3] at h2
    have h4 := modP_mul (modP_sub hmYpx hmYmx) (modP_add hmYpx hmYmx)
    have h5 : ((Q.Y : Int) + (Q.X : Int) - ((Q.Y : Int) - (Q.X : Int))) *
        ((Q.Y : Int) + (Q.X : Int) + ((Q.Y : Int) - (Q.X : Int))) =
        (4 : Int) * ((Q.X : Int) * (Q.Y : Int)) := by grind
    rw [h5] at h4
    have hQxy : ModP ((Q.X : Int) * (Q.Y : Int)) ((Q.Z : Int) * (Q.T : Int)) := by
      simpa only [Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.2
    have h6 := modP_mul (modP_refl (4 : Int)) hQxy
    have hR : (Q.Z : Int) * ((4 * Q.T % p25519 : Nat) : Int) =
      (Q.Z : Int) * ((4 * Q.T % p25519 : Nat) : Int) := rfl
    have h7 := modP_mul (modP_refl (Q.Z : Int)) (modP_natMod_left (4 * Q.T))
    have h8 : (4 : Int) * ((Q.Z : Int) * (Q.T : Int)) = (Q.Z : Int) * ((4 * Q.T : Nat) : Int) := by
      rw [Int.natCast_mul]; grind
    rw [h8] at h6
    exact modP_trans h2 (modP_trans h4 (modP_trans h6 (modP_symm h7)))

/-- `ed25519_1core`'s `4S + 4M` `DBL` (`0x592..0x5e0`) computes the EXACT same coordinates as
`edPointDouble P` (using only `P.X, P.Y, P.Z` — independent of `P.T`!). -/
theorem edDbl4S4M_eq_edPointDouble (P : ExtPoint)
    {S A B C H' G' E' F' X3 Y3 Z3 T3 : Nat}
    (hS : S % p25519 = feSqr (feAdd P.X P.Y))
    (hA : A % p25519 = feSqr P.X)
    (hB : B % p25519 = feSqr P.Y)
    (hC : C % p25519 = feAdd (feSqr P.Z) (feSqr P.Z))
    (hH' : H' % p25519 = feAdd A B)
    (hG' : G' % p25519 = feSub A B)
    (hE' : E' % p25519 = feSub H' S)
    (hF' : F' % p25519 = feAdd G' C)
    (hX3 : X3 % p25519 = feMul E' F')
    (hY3 : Y3 % p25519 = feMul G' H')
    (hZ3 : Z3 % p25519 = feMul F' G')
    (hT3 : T3 % p25519 = feMul E' H') :
    ExtPoint.mk (X3 % p25519) (Y3 % p25519) (Z3 % p25519) (T3 % p25519) = edPointDouble P := by
  have hmS : ModP (S : Int) ((feSqr (feAdd P.X P.Y) : Nat) : Int) := modP_of_eq hS
  have hmA : ModP (A : Int) ((feSqr P.X : Nat) : Int) := modP_of_eq hA
  have hmB : ModP (B : Int) ((feSqr P.Y : Nat) : Int) := modP_of_eq hB
  have hmC : ModP (C : Int) ((feAdd (feSqr P.Z) (feSqr P.Z) : Nat) : Int) := modP_of_eq hC
  have hmH' : ModP (H' : Int) (-((feNeg (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int)) := by
    have h1 := modP_trans (modP_of_eq hH') (modP_feAdd A B)
    have h2 := modP_trans h1 (modP_add hmA hmB)
    have h3 := modP_neg (modP_feNeg (feAdd (feSqr P.X) (feSqr P.Y)))
    rw [Int.neg_neg] at h3
    exact modP_trans h2 (modP_trans (modP_symm (modP_feAdd _ _)) (modP_symm h3))
  have hmG' : ModP (G' : Int) (-((feSub (feSqr P.Y) (feSqr P.X) : Nat) : Int)) := by
    have h1 := modP_trans (modP_of_eq hG') (modP_feSub A B)
    have h2 := modP_trans h1 (modP_sub hmA hmB)
    have h3 := modP_neg (modP_feSub (feSqr P.Y) (feSqr P.X))
    have h4 : -((feSqr P.Y : Int) - (feSqr P.X : Int)) = (feSqr P.X : Int) - (feSqr P.Y : Int) := by
      omega
    rw [h4] at h3
    exact modP_trans h2 (modP_symm h3)
  have hmE' : ModP (E' : Int)
    (-((feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)) : Nat) : Int)) := by
    have h1 := modP_trans (modP_of_eq hE') (modP_feSub H' S)
    have hH0 : ModP (H' : Int) ((feAdd (feSqr P.X) (feSqr P.Y) : Nat) : Int) :=
      modP_trans (modP_trans (modP_of_eq hH') (modP_feAdd A B))
        (modP_trans (modP_add hmA hmB) (modP_symm (modP_feAdd _ _)))
    have h2 := modP_trans h1 (modP_sub hH0 hmS)
    have h3 := modP_neg (modP_feSub (feSqr (feAdd P.X P.Y)) (feAdd (feSqr P.X) (feSqr P.Y)))
    have h4 : -((feSqr (feAdd P.X P.Y) : Int) - (feAdd (feSqr P.X) (feSqr P.Y) : Int)) =
        (feAdd (feSqr P.X) (feSqr P.Y) : Int) - (feSqr (feAdd P.X P.Y) : Int) := by omega
    rw [h4] at h3
    exact modP_trans h2 (modP_symm h3)
  have hmF' : ModP (F' : Int)
    (-((feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)) : Nat) : Int)) := by
    have h1 := modP_trans (modP_of_eq hF') (modP_feAdd G' C)
    have h2 := modP_trans h1 (modP_add hmG' hmC)
    have h3 := modP_neg (modP_feSub (feSub (feSqr P.Y) (feSqr P.X)) (feAdd (feSqr P.Z) (feSqr P.Z)))
    have h4 : -((feSub (feSqr P.Y) (feSqr P.X) : Int) - (feAdd (feSqr P.Z) (feSqr P.Z) : Int)) =
        -(feSub (feSqr P.Y) (feSqr P.X) : Int) + (feAdd (feSqr P.Z) (feSqr P.Z) : Int) := by omega
    rw [h4] at h3
    exact modP_trans h2 (modP_symm h3)
  have hmul : ∀ u v a b : Nat, ModP (u : Int) (-(a : Int)) → ModP (v : Int) (-(b : Int)) →
      feMul u v = feMul a b := fun u v a b hu hv => by
    have h1 := modP_trans (modP_feMul u v) (modP_mul hu hv)
    rw [Int.neg_mul_neg] at h1
    have h2 := natMod_of_modP (modP_trans h1 (modP_symm (modP_feMul a b)))
    rwa [Nat.mod_eq_of_lt (feMul_lt u v), Nat.mod_eq_of_lt (feMul_lt a b)] at h2
  dsimp only [edPointDouble]
  rw [hX3, hY3, hZ3, hT3, hmul E' F' _ _ hmE' hmF', hmul G' H' _ _ hmG' hmH',
    hmul F' G' _ _ hmF' hmG', hmul E' H' _ _ hmE' hmH']

/-- `ed25519_1core`'s signed Niels `ext_madd` (`0x43a..0x4e6`) computes a valid extended point
projectively equivalent to `edPointAdd P (if neg then edPointNeg Q else Q)`.
When `wantT = false`, `T3` is not stored in memory; `ExtPoint` with reconstructed `T3 = E*H mod p`
has the exact same `(X, Y, Z)` and is valid & equivalent. -/
theorem edExtMadd_valid_equiv {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    {ymx ypx dxy : Nat}
    (hYmx : (ymx * Q.Z) % p25519 = feSub Q.Y Q.X)
    (hYpx : (ypx * Q.Z) % p25519 = feAdd Q.Y Q.X)
    (hDxy : (dxy * (Q.Z * Q.Z)) % p25519 = (ed2D * Q.X * Q.Y) % p25519)
    (neg : Bool)
    {A B C D H E F0 G0 X3 Y3 Z3 T3 : Nat}
    (hA : A % p25519 = feMul (feSub P.Y P.X) (if neg then ypx else ymx))
    (hB : B % p25519 = feMul (feAdd P.Y P.X) (if neg then ymx else ypx))
    (hC : C % p25519 = feMul P.T dxy)
    (hD : D % p25519 = feAdd P.Z P.Z)
    (hH : H % p25519 = feAdd B A)
    (hE : E % p25519 = feSub B A)
    (hF0 : F0 % p25519 = feSub D C)
    (hG0 : G0 % p25519 = feAdd D C)
    (hX3 : X3 % p25519 = feMul E (if neg then G0 else F0))
    (hY3 : Y3 % p25519 = feMul H (if neg then F0 else G0))
    (hZ3 : Z3 % p25519 = feMul F0 G0)
    (hT3 : T3 % p25519 = feMul E H) :
    let Q' := if neg then Boot0.edPointNeg Q else Q
    let R : ExtPoint := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩
    R.Valid ∧ R.Equiv (edPointAdd P Q') := by
  have hQne : Q.Z % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt hQ.1.2.2.1]; exact hQ.2
  have hQZ2 : (Q.Z * Q.Z) % p25519 ≠ 0 := mod_p_mul_ne_zero hQne hQne
  have hmYmx : ModP ((ymx : Int) * (Q.Z : Int)) ((Q.Y : Int) - (Q.X : Int)) :=
    modP_trans (by simpa only [Int.natCast_mul] using modP_of_eq hYmx) (modP_feSub Q.Y Q.X)
  have hmYpx : ModP ((ypx : Int) * (Q.Z : Int)) ((Q.Y : Int) + (Q.X : Int)) :=
    modP_trans (by simpa only [Int.natCast_mul] using modP_of_eq hYpx) (modP_feAdd Q.Y Q.X)
  have hmDxy : ModP ((dxy : Int) * (Q.Z : Int)) ((ed2D : Int) * (Q.T : Int)) := by
    apply modP_cancel hQne
    have h1 : (Q.Z : Int) * ((dxy : Int) * (Q.Z : Int)) = ((dxy * (Q.Z * Q.Z) : Nat) : Int) := by
      simp only [Int.natCast_mul]; ac_rfl
    have h2 : ModP ((dxy * (Q.Z * Q.Z) : Nat) : Int) ((ed2D : Int) * ((Q.X : Int) * (Q.Y : Int))) :=
      by
      have := modP_of_natMod hDxy
      simpa only [Int.natCast_mul, Int.mul_assoc] using this
    have hQxy : ModP ((Q.X : Int) * (Q.Y : Int)) ((Q.Z : Int) * (Q.T : Int)) := by
      simpa only [Int.natCast_mul] using modP_of_natMod hQ.1.2.2.2.2.2
    have h3 : (ed2D : Int) * ((Q.Z : Int) * (Q.T : Int)) =
      (Q.Z : Int) * ((ed2D : Int) * (Q.T : Int)) := by ac_rfl
    rw [h1]; exact modP_trans h2 (by rw [← h3]; exact modP_mul rfl hQxy)
  let Q' := if neg then Boot0.edPointNeg Q else Q
  have hQ'V : Q'.Valid := by
    cases neg <;> simp only [Q', ↓reduceIte, Bool.false_eq_true]
    exact hQ
    exact edPointNeg_valid hQ
  have hAddV : (edPointAdd P Q').Valid := edPointAdd_valid hP hQ'V
  have hQZ' : Q'.Z = Q.Z := by
    cases neg
    · rfl
    · simp only [Q', ↓reduceIte, Boot0.edPointNeg, Nat.mod_eq_of_lt hQ.1.2.2.1]
  have hQY' : Q'.Y = Q.Y := by
    cases neg
    · rfl
    · simp only [Q', ↓reduceIte, Boot0.edPointNeg, Nat.mod_eq_of_lt hQ.1.2.1]
  -- Check (A*Q.Z, B*Q.Z, C*Q.Z, D*Q.Z) match edPointAdd P Q's (a, b, ±c, d)
  have hmA : ModP ((A : Int) * (Q.Z : Int))
    ((feMul (feSub P.Y P.X) (feSub Q'.Y Q'.X) : Nat) : Int) := by
    have h1 := modP_trans (modP_of_eq hA) (modP_feMul _ _)
    have h2 := modP_mul h1 (modP_refl (Q.Z : Int))
    rw [Int.mul_assoc] at h2
    have hq : ModP (((if neg then ypx else ymx : Nat) : Int) * (Q.Z : Int))
      ((feSub Q'.Y Q'.X : Nat) : Int) := by
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, Q']
        exact modP_trans hmYmx (modP_symm (modP_feSub Q.Y Q.X))
      · rw [hQY']; simp only [↓reduceIte, Q', Boot0.edPointNeg]
        have hsub := modP_trans (modP_feSub Q.Y (feNeg Q.X)) (modP_sub rfl (modP_feNeg Q.X))
        rw [Int.sub_neg] at hsub
        exact modP_trans hmYpx (modP_symm hsub)
    exact modP_trans h2 (modP_trans (modP_mul rfl hq) (modP_symm (modP_feMul _ _)))
  have hmB : ModP ((B : Int) * (Q.Z : Int))
    ((feMul (feAdd P.Y P.X) (feAdd Q'.Y Q'.X) : Nat) : Int) := by
    have h1 := modP_trans (modP_of_eq hB) (modP_feMul _ _)
    have h2 := modP_mul h1 (modP_refl (Q.Z : Int))
    rw [Int.mul_assoc] at h2
    have hq : ModP (((if neg then ymx else ypx : Nat) : Int) * (Q.Z : Int))
      ((feAdd Q'.Y Q'.X : Nat) : Int) := by
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, Q']
        exact modP_trans hmYpx (modP_symm (modP_feAdd Q.Y Q.X))
      · rw [hQY']; simp only [↓reduceIte, Q', Boot0.edPointNeg]
        have hadd := modP_trans (modP_feAdd Q.Y (feNeg Q.X)) (modP_add rfl (modP_feNeg Q.X))
        rw [← Int.sub_eq_add_neg] at hadd
        exact modP_trans hmYmx (modP_symm hadd)
    exact modP_trans h2 (modP_trans (modP_mul rfl hq) (modP_symm (modP_feMul _ _)))
  have hmD : ModP ((D : Int) * (Q.Z : Int))
    ((feAdd (feMul P.Z Q'.Z) (feMul P.Z Q'.Z) : Nat) : Int) := by
    rw [hQZ']
    have h1 := modP_trans (modP_of_eq hD) (modP_feAdd P.Z P.Z)
    have h2 := modP_mul h1 (modP_refl (Q.Z : Int))
    rw [Int.add_mul] at h2
    have h3 := modP_trans (modP_feAdd (feMul P.Z Q.Z) (feMul P.Z Q.Z))
      (modP_add (modP_feMul P.Z Q.Z) (modP_feMul P.Z Q.Z))
    exact modP_trans h2 (modP_symm h3)
  have hmC : ModP ((C : Int) * (Q.Z : Int))
      (if neg then -((feMul (feMul ed2D P.T) Q'.T : Nat) : Int)
       else ((feMul (feMul ed2D P.T) Q'.T : Nat) : Int)) := by
    have h1 := modP_trans (modP_of_eq hC) (modP_feMul P.T dxy)
    have h2 := modP_mul h1 (modP_refl (Q.Z : Int))
    rw [Int.mul_assoc] at h2
    have h3 := modP_trans h2 (modP_mul rfl hmDxy)
    have h4 : (P.T : Int) * ((ed2D : Int) * (Q.T : Int)) =
      ((ed2D : Int) * (P.T : Int)) * (Q.T : Int) := by ac_rfl
    rw [h4] at h3
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, Q']
      have h5 := modP_trans (modP_feMul (feMul ed2D P.T) Q.T) (modP_mul (modP_feMul ed2D P.T) rfl)
      exact modP_trans h3 (modP_symm h5)
    · simp only [↓reduceIte, Q', Boot0.edPointNeg]
      have h5 := modP_neg (modP_trans (modP_feMul (feMul ed2D P.T) (feNeg Q.T))
        (modP_mul (modP_feMul ed2D P.T) (modP_feNeg Q.T)))
      rw [Int.mul_neg, Int.neg_neg] at h5
      exact modP_trans h3 (modP_symm h5)
  let a := feMul (feSub P.Y P.X) (feSub Q'.Y Q'.X)
  let b := feMul (feAdd P.Y P.X) (feAdd Q'.Y Q'.X)
  let c := feMul (feMul ed2D P.T) Q'.T
  let d := feAdd (feMul P.Z Q'.Z) (feMul P.Z Q'.Z)
  let e := feSub b a; let f := feSub d c; let g := feAdd d c; let h := feAdd b a
  have hmE : ModP ((E : Int) * (Q.Z : Int)) (e : Int) := by
    have h1 := modP_mul (modP_trans (modP_of_eq hE) (modP_feSub B A)) (modP_refl (Q.Z : Int))
    rw [Int.sub_mul] at h1
    exact modP_trans h1 (modP_trans (modP_sub hmB hmA) (modP_symm (modP_feSub b a)))
  have hmH : ModP ((H : Int) * (Q.Z : Int)) (h : Int) := by
    have h1 := modP_mul (modP_trans (modP_of_eq hH) (modP_feAdd B A)) (modP_refl (Q.Z : Int))
    rw [Int.add_mul] at h1
    exact modP_trans h1 (modP_trans (modP_add hmB hmA) (modP_symm (modP_feAdd b a)))
  have hmPF : ModP (((if neg then G0 else F0 : Nat) : Int) * (Q.Z : Int)) (f : Int) := by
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
  have hmPG : ModP (((if neg then F0 else G0 : Nat) : Int) * (Q.Z : Int)) (g : Int) := by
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
  have hprod : ∀ u v x y : Nat,
      ModP ((u : Int) * (Q.Z : Int)) (x : Int) → ModP ((v : Int) * (Q.Z : Int)) (y : Int) →
      ModP (((feMul u v : Nat) : Int) * ((Q.Z * Q.Z : Nat) : Int)) ((feMul x y : Nat) : Int) :=
        fun u v x y hu hv => by
    have h1 := modP_mul (modP_feMul u v) (modP_refl ((Q.Z * Q.Z : Nat) : Int))
    have h2 : (u : Int) * (v : Int) * ((Q.Z * Q.Z : Nat) : Int) =
      ((u : Int) * (Q.Z : Int)) * ((v : Int) * (Q.Z : Int)) := by
      rw [Int.natCast_mul]; ac_rfl
    rw [h2] at h1
    exact modP_trans h1 (modP_trans (modP_mul hu hv) (modP_symm (modP_feMul x y)))
  have hFG : feMul F0 G0 = feMul (if neg then G0 else F0) (if neg then F0 else G0) := by
    cases neg
    · rfl
    · simp only [↓reduceIte, feMul, Nat.mul_comm]
  have hHG : feMul H (if neg then F0 else G0) = feMul (if neg then F0 else G0) H := by
    simp only [feMul, Nat.mul_comm]
  refine extPoint_scale_valid_equiv (P := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩)
    (Q := edPointAdd P Q') (s := Q.Z * Q.Z) hAddV hQZ2
    (Nat.mod_lt _ p25519_pos) (Nat.mod_lt _ p25519_pos) (Nat.mod_lt _ p25519_pos)
      (Nat.mod_lt _ p25519_pos)
    ?_ ?_ ?_ ?_
  · dsimp only [edPointAdd]; rw [hX3]; exact hprod E _ e f hmE hmPF
  · dsimp only [edPointAdd]; rw [hY3, hHG]; exact hprod _ H g h hmPG hmH
  · dsimp only [edPointAdd]; rw [hZ3, hFG]; exact hprod _ _ f g hmPF hmPG
  · dsimp only [edPointAdd]; rw [hT3]; exact hprod E H e h hmE hmH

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
  have h1 : ModP ((feSub 1 0 : Nat) : Int) 1 := by simpa using modP_feSub 1 0
  have h2 : ModP ((feAdd 1 0 : Nat) : Int) 1 := by simpa using modP_feAdd 1 0
  have ha : ModP ((feMul (feSub P.Y P.X) (feSub 1 0) : Nat) : Int) ((P.Y : Int) - (P.X : Int)) := by
    have := modP_trans (modP_feMul _ _) (modP_mul (modP_feSub P.Y P.X) h1)
    rwa [Int.mul_one] at this
  have hb : ModP ((feMul (feAdd P.Y P.X) (feAdd 1 0) : Nat) : Int) ((P.Y : Int) + (P.X : Int)) := by
    have := modP_trans (modP_feMul _ _) (modP_mul (modP_feAdd P.Y P.X) h2)
    rwa [Int.mul_one] at this
  have hc : ModP ((feMul (feMul ed2D P.T) 0 : Nat) : Int) 0 := by simp [feMul]
  have hd : ModP ((feAdd (feMul P.Z 1) (feMul P.Z 1) : Nat) : Int) (2 * (P.Z : Int)) := by
    have hz : ModP ((feMul P.Z 1 : Nat) : Int) (P.Z : Int) := by simpa using modP_feMul P.Z 1
    have := modP_trans (modP_feAdd _ _) (modP_add hz hz)
    rwa [show (P.Z : Int) + (P.Z : Int) = 2 * (P.Z : Int) by omega] at this
  have he : ModP ((feSub (feMul (feAdd P.Y P.X) (feAdd 1 0))
    (feMul (feSub P.Y P.X) (feSub 1 0)) : Nat) : Int)
      (2 * (P.X : Int)) := by
    have := modP_trans (modP_feSub _ _) (modP_sub hb ha)
    rwa [show (P.Y : Int) + (P.X : Int) - ((P.Y : Int) - (P.X : Int)) =
      2 * (P.X : Int) by omega] at this
  have hh : ModP ((feAdd (feMul (feAdd P.Y P.X) (feAdd 1 0))
    (feMul (feSub P.Y P.X) (feSub 1 0)) : Nat) : Int)
      (2 * (P.Y : Int)) := by
    have := modP_trans (modP_feAdd _ _) (modP_add hb ha)
    rwa [show (P.Y : Int) + (P.X : Int) + ((P.Y : Int) - (P.X : Int)) =
      2 * (P.Y : Int) by omega] at this
  have hf : ModP ((feSub (feAdd (feMul P.Z 1) (feMul P.Z 1))
    (feMul (feMul ed2D P.T) 0) : Nat) : Int)
      (2 * (P.Z : Int)) := by
    have := modP_trans (modP_feSub _ _) (modP_sub hd hc); rwa [Int.sub_zero] at this
  have hg : ModP ((feAdd (feAdd (feMul P.Z 1) (feMul P.Z 1))
    (feMul (feMul ed2D P.T) 0) : Nat) : Int)
      (2 * (P.Z : Int)) := by
    have := modP_trans (modP_feAdd _ _) (modP_add hd hc); rwa [Int.add_zero] at this
  constructor <;> dsimp only [edPointAdd, edPointNeutral] <;> apply natMod_of_modP <;>
    simp only [Int.natCast_mul]
  · have hL := modP_mul (modP_trans (modP_feMul _ _) (modP_mul he hf)) (modP_refl (P.Z : Int))
    have hR := modP_mul (modP_refl (P.X : Int)) (modP_trans (modP_feMul _ _) (modP_mul hf hg))
    exact modP_trans hL (by rw [show 2 * (P.X : Int) * (2 * (P.Z : Int)) * (P.Z : Int) =
      (P.X : Int) * (2 * (P.Z : Int) * (2 * (P.Z : Int))) by grind]; exact modP_symm hR)
  · have hL := modP_mul (modP_trans (modP_feMul _ _) (modP_mul hg hh)) (modP_refl (P.Z : Int))
    have hR := modP_mul (modP_refl (P.Y : Int)) (modP_trans (modP_feMul _ _) (modP_mul hf hg))
    exact modP_trans hL (by rw [show 2 * (P.Z : Int) * (2 * (P.Y : Int)) * (P.Z : Int) =
      (P.Y : Int) * (2 * (P.Z : Int) * (2 * (P.Z : Int))) by grind]; exact modP_symm hR)

private theorem edPointAdd_comm_pub (P Q : ExtPoint) :
    (edPointAdd P Q).Equiv (edPointAdd Q P) := by
  have hEq : edPointAdd P Q = edPointAdd Q P := by
    dsimp only [edPointAdd]
    have hmul : ∀ x y, feMul x y = feMul y x := fun x y => by simp only [feMul, Nat.mul_comm]
    have h1 : feMul (feSub P.Y P.X) (feSub Q.Y Q.X) = feMul (feSub Q.Y Q.X) (feSub P.Y P.X) :=
      hmul _ _
    have h2 : feMul (feAdd P.Y P.X) (feAdd Q.Y Q.X) = feMul (feAdd Q.Y Q.X) (feAdd P.Y P.X) :=
      hmul _ _
    have h3 : feMul (feMul ed2D P.T) Q.T = feMul (feMul ed2D Q.T) P.T := by
      simp only [feMul, Nat.mod_mul_mod]; congr 1; ac_rfl
    have h4 : feMul P.Z Q.Z = feMul Q.Z P.Z := hmul _ _
    rw [h1, h2, h3, h4]
  rw [hEq]; exact extPointEquiv_refl _

private theorem edPointAdd_neg_right_pub {P : ExtPoint} (hP : P.Valid) :
    (edPointAdd P (Boot0.edPointNeg P)).Equiv edPointNeutral := by
  have hQ : (Boot0.edPointNeg P).Valid := edPointNeg_valid hP
  have hNegX := modP_feNeg P.X
  have hNegT := modP_feNeg P.T
  have ha : ModP ((feMul (feSub P.Y P.X) (feSub P.Y (feNeg P.X)) : Nat) : Int)
      (((P.Y : Int) - (P.X : Int)) * ((P.Y : Int) + (P.X : Int))) := by
    have hs := modP_trans (modP_feSub P.Y (feNeg P.X)) (modP_sub rfl hNegX)
    rw [Int.sub_neg] at hs
    exact modP_trans (modP_feMul _ _) (modP_mul (modP_feSub P.Y P.X) hs)
  have hb : ModP ((feMul (feAdd P.Y P.X) (feAdd P.Y (feNeg P.X)) : Nat) : Int)
      (((P.Y : Int) + (P.X : Int)) * ((P.Y : Int) - (P.X : Int))) := by
    have hs := modP_trans (modP_feAdd P.Y (feNeg P.X)) (modP_add rfl hNegX)
    rw [← Int.sub_eq_add_neg] at hs
    exact modP_trans (modP_feMul _ _) (modP_mul (modP_feAdd P.Y P.X) hs)
  have he : ModP ((feSub (feMul (feAdd P.Y P.X) (feAdd P.Y (feNeg P.X)))
      (feMul (feSub P.Y P.X) (feSub P.Y (feNeg P.X))) : Nat) : Int) 0 := by
    have := modP_trans (modP_feSub _ _) (modP_sub hb ha)
    rwa [show ((P.Y : Int) + (P.X : Int)) * ((P.Y : Int) - (P.X : Int)) -
      ((P.Y : Int) - (P.X : Int)) * ((P.Y : Int) + (P.X : Int)) = 0 by grind] at this
  have hh : ModP ((feAdd (feMul (feAdd P.Y P.X) (feAdd P.Y (feNeg P.X)))
      (feMul (feSub P.Y P.X) (feSub P.Y (feNeg P.X))) : Nat) : Int)
      (2 * ((P.Y : Int) * (P.Y : Int) - (P.X : Int) * (P.X : Int))) := by
    have := modP_trans (modP_feAdd _ _) (modP_add hb ha)
    rwa [show ((P.Y : Int) + (P.X : Int)) * ((P.Y : Int) - (P.X : Int)) +
      ((P.Y : Int) - (P.X : Int)) * ((P.Y : Int) + (P.X : Int)) =
      2 * ((P.Y : Int) * (P.Y : Int) - (P.X : Int) * (P.X : Int)) by grind] at this
  have hc : ModP ((feMul (feMul ed2D P.T) (feNeg P.T) : Nat) : Int)
      (-(2 * (edD : Int) * ((P.T : Int) * (P.T : Int)))) := by
    have h2d : ModP (ed2D : Int) (2 * (edD : Int)) := by
      dsimp only [ModP, ed2D]; rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]; rfl
    have h1 :=
      modP_trans (modP_feMul _ _)
      (modP_mul (modP_trans (modP_feMul ed2D P.T) (modP_mul h2d rfl)) hNegT)
    rwa [show 2 * (edD : Int) * (P.T : Int) * -(P.T : Int) =
      -(2 * (edD : Int) * ((P.T : Int) * (P.T : Int))) by grind] at h1
  have hd : ModP ((feAdd (feMul P.Z P.Z) (feMul P.Z P.Z) : Nat) : Int)
    (2 * ((P.Z : Int) * (P.Z : Int))) := by
    have := modP_trans (modP_feAdd _ _) (modP_add (modP_feMul P.Z P.Z) (modP_feMul P.Z P.Z))
    rwa [show (P.Z : Int) * (P.Z : Int) + (P.Z : Int) * (P.Z : Int) =
      2 * ((P.Z : Int) * (P.Z : Int)) by grind] at this
  have hf : ModP ((feSub (feAdd (feMul P.Z P.Z) (feMul P.Z P.Z))
    (feMul (feMul ed2D P.T) (feNeg P.T)) : Nat) : Int)
      (2 * ((P.Y : Int) * (P.Y : Int) - (P.X : Int) * (P.X : Int))) := by
    have h1 := modP_trans (modP_feSub _ _) (modP_sub hd hc)
    have hQc : ModP ((P.Y : Int) * (P.Y : Int))
        ((P.X : Int) * (P.X : Int) + (P.Z : Int) * (P.Z : Int) +
          (edD : Int) * ((P.T : Int) * (P.T : Int))) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using modP_of_natMod hP.1.2.2.2.2.1
    have h2 := modP_mul (modP_refl (2 : Int)) (modP_sub hQc (modP_refl ((P.X : Int) * (P.X : Int))))
    have h3 : 2 * ((P.Z : Int) * (P.Z : Int)) - -(2 * (edD : Int) * ((P.T : Int) * (P.T : Int))) =
        2 * ((P.X : Int) * (P.X : Int) + (P.Z : Int) * (P.Z : Int) +
          (edD : Int) * ((P.T : Int) * (P.T : Int)) - (P.X : Int) * (P.X : Int)) := by grind
    rw [h3] at h1
    exact modP_trans h1 (modP_symm h2)
  constructor <;>
  · dsimp only [edPointAdd, Boot0.edPointNeg, edPointNeutral]
    rw [Nat.mod_eq_of_lt hP.1.2.1, Nat.mod_eq_of_lt hP.1.2.2.1]
    apply natMod_of_modP; simp only [Int.natCast_mul]
    first
    | (have h1 := modP_mul (modP_trans (modP_feMul _ (feSub (feAdd (feMul P.Z P.Z) (feMul P.Z P.Z))
        (feMul (feMul ed2D P.T) (feNeg P.T)))) (modP_mul he (modP_refl _))) (modP_refl (1 : Int))
       simpa using h1)
    | (have hL := modP_mul (modP_trans (modP_feMul (feAdd (feAdd (feMul P.Z P.Z) (feMul P.Z P.Z))
        (feMul (feMul ed2D P.T) (feNeg P.T))) _) (modP_mul (modP_refl _) hh)) (modP_refl (1 : Int))
       have hR :=
         modP_mul (modP_refl (1 : Int))
         (modP_trans (modP_feMul _ (feAdd (feAdd (feMul P.Z P.Z) (feMul P.Z P.Z))
        (feMul (feMul ed2D P.T) (feNeg P.T)))) (modP_mul hf (modP_refl _)))
       have h1 : ((1 : Nat) : Int) = 1 := rfl
       rw [h1, Int.mul_one, Int.one_mul]
       rw [Int.mul_one] at hL; rw [Int.one_mul] at hR
       rw [Int.mul_one] at hL; rw [Int.one_mul] at hR
       exact modP_trans hL (by rw [Int.mul_comm]; exact modP_symm hR))

theorem edZMul_add_pub {P : ExtPoint} (hP : P.Valid) (a b : Int) :
    (edZMul (a + b) P).Equiv (edPointAdd (edZMul a P) (edZMul b P)) := by
  -- Use `edZMul_straus_step` with `A = P, B = P, Q = edPointNeutral, u = 0, v = 0`? No,
  -- use `aff` directly with `edPointAdd_neutral_right`, `edPointAdd_neg_right_pub`,
  -- `aff_edNMul_add`!
  have hAffNeut : ∀ Q : ExtPoint, Q.Valid → affAdd (aff Q) (aff edPointNeutral) = aff Q :=
    fun Q hQ => by
    rw [← aff_edPointAdd hQ edPointNeutral_valid]
    exact (extPointEquiv_iff_aff (edPointAdd_valid hQ edPointNeutral_valid) hQ).mp
      (edPointAdd_neutral_right Q)
  have hAffComm : ∀ Q R : ExtPoint,
    Q.Valid → R.Valid → affAdd (aff Q) (aff R) = affAdd (aff R) (aff Q) :=
    fun Q R hQ hR => by
      rw [← aff_edPointAdd hQ hR, ← aff_edPointAdd hR hQ]
      exact (extPointEquiv_iff_aff (edPointAdd_valid hQ hR)
        (edPointAdd_valid hR hQ)).mp (edPointAdd_comm_pub Q R)
  have hAffAssoc : ∀ Q R S : ExtPoint, Q.Valid → R.Valid → S.Valid →
      affAdd (affAdd (aff Q) (aff R)) (aff S) = affAdd (aff Q) (affAdd (aff R) (aff S)) :=
    fun Q R S hQ hR hS => by
      rw [← aff_edPointAdd hQ hR, ← aff_edPointAdd (edPointAdd_valid hQ hR) hS,
        ← aff_edPointAdd hR hS, ← aff_edPointAdd hQ (edPointAdd_valid hR hS)]
      exact (extPointEquiv_iff_aff (edPointAdd_valid (edPointAdd_valid hQ hR) hS)
        (edPointAdd_valid hQ (edPointAdd_valid hR hS))).mp (Boot0.edPointAdd_assoc hQ hR hS)
  have hAffNeg : ∀ Q : ExtPoint,
    Q.Valid → affAdd (aff Q) (aff (Boot0.edPointNeg Q)) = aff edPointNeutral :=
    fun Q hQ => by
      rw [← aff_edPointAdd hQ (edPointNeg_valid hQ)]
      exact
        (extPointEquiv_iff_aff (edPointAdd_valid hQ (edPointNeg_valid hQ)) edPointNeutral_valid).mp
        (edPointAdd_neg_right_pub hQ)
  have hNegAdd : ∀ Q R : ExtPoint, Q.Valid → R.Valid →
      aff (Boot0.edPointNeg (edPointAdd Q R)) =
        affAdd (aff (Boot0.edPointNeg Q)) (aff (Boot0.edPointNeg R)) := by
    intro Q R hQ hR
    have hQR := edPointAdd_valid hQ hR
    have hNQ := edPointNeg_valid hQ; have hNR := edPointNeg_valid hR
    have hsum : affAdd (aff (edPointAdd Q R))
      (affAdd (aff (Boot0.edPointNeg Q)) (aff (Boot0.edPointNeg R))) =
        aff edPointNeutral := by
      rw [aff_edPointAdd hQ hR, hAffComm (Boot0.edPointNeg Q) (Boot0.edPointNeg R) hNQ hNR,
        ← aff_edPointAdd hNR hNQ,
        hAffAssoc Q R (edPointAdd (Boot0.edPointNeg R)
          (Boot0.edPointNeg Q)) hQ hR (edPointAdd_valid hNR hNQ),
        aff_edPointAdd hNR hNQ, ← hAffAssoc R (Boot0.edPointNeg R) (Boot0.edPointNeg Q) hR hNR hNQ,
        hAffNeg R hR, hAffComm edPointNeutral (Boot0.edPointNeg Q) edPointNeutral_valid hNQ,
        hAffNeut _ hNQ, hAffNeg Q hQ]
    have huniq := congrArg (affAdd (aff (Boot0.edPointNeg (edPointAdd Q R)))) hsum
    rw [← aff_edPointAdd hNQ hNR] at huniq
    rw [← hAffAssoc (Boot0.edPointNeg (edPointAdd Q R)) (edPointAdd Q R)
      (edPointAdd (Boot0.edPointNeg Q) (Boot0.edPointNeg R))
        (edPointNeg_valid hQR) hQR (edPointAdd_valid hNQ hNR),
      hAffComm (Boot0.edPointNeg (edPointAdd Q R)) (edPointAdd Q R) (edPointNeg_valid hQR) hQR,
      hAffNeg (edPointAdd Q R) hQR,
      hAffComm edPointNeutral (edPointAdd (Boot0.edPointNeg Q)
        (Boot0.edPointNeg R)) edPointNeutral_valid (edPointAdd_valid hNQ hNR),
      hAffNeut _ (edPointAdd_valid hNQ hNR), hAffNeut _ (edPointNeg_valid hQR),
      aff_edPointAdd hNQ hNR] at huniq
    exact huniq.symm
  have hSubNat : ∀ m n : Nat,
      aff (edZMul ((m : Int) - (n : Int)) P) =
        affAdd (aff (edNMul m P)) (aff (Boot0.edPointNeg (edNMul n P))) := by
    intro m n
    by_cases hle : n ≤ m
    · rw [← Int.ofNat_sub hle]; change aff (edNMul (m - n) P) = _
      have hm := aff_edNMul_add hP (m - n) n; rw [Nat.sub_add_cancel hle] at hm
      rw [hm, hAffAssoc (edNMul (m - n) P) (edNMul n P) (Boot0.edPointNeg (edNMul n P))
        (edNMul_valid hP _) (edNMul_valid hP _) (edPointNeg_valid (edNMul_valid hP _)),
        hAffNeg _ (edNMul_valid hP _), hAffNeut _ (edNMul_valid hP _)]
    · have hlt : m < n := Nat.lt_of_not_ge hle
      let k := n - m - 1
      have hk : k + 1 = n - m := by omega
      have hInt : (m : Int) - (n : Int) = Int.negSucc k := by omega
      rw [hInt]; change aff (Boot0.edPointNeg (edNMul (k + 1) P)) = _
      rw [hk]
      have hn := aff_edNMul_add hP (n - m) m; rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)] at hn
      have hNegEq : aff (Boot0.edPointNeg (edNMul n P)) =
          affAdd (aff (Boot0.edPointNeg (edNMul (n - m) P)))
            (aff (Boot0.edPointNeg (edNMul m P))) := by
        have hEqN : (edNMul n P).Equiv (edPointAdd (edNMul (n - m) P) (edNMul m P)) := by
          rw [extPointEquiv_iff_aff (edNMul_valid hP n)
            (edPointAdd_valid (edNMul_valid hP _) (edNMul_valid hP _)),
            aff_edPointAdd (edNMul_valid hP _) (edNMul_valid hP _)]; exact hn
        have hNegCongr :=
          edPointNeg_congr (edNMul_valid hP n)
          (edPointAdd_valid (edNMul_valid hP _) (edNMul_valid hP _)) hEqN
        rw [(extPointEquiv_iff_aff (edPointNeg_valid (edNMul_valid hP n))
          (edPointNeg_valid (edPointAdd_valid (edNMul_valid hP _)
            (edNMul_valid hP _)))).mp hNegCongr]
        exact hNegAdd (edNMul (n - m) P) (edNMul m P) (edNMul_valid hP _) (edNMul_valid hP _)
      rw [hNegEq, hAffComm (Boot0.edPointNeg (edNMul (n - m) P)) (Boot0.edPointNeg (edNMul m P))
        (edPointNeg_valid (edNMul_valid hP _)) (edPointNeg_valid (edNMul_valid hP _)),
        ← hAffAssoc (edNMul m P) (Boot0.edPointNeg (edNMul m P))
          (Boot0.edPointNeg (edNMul (n - m) P))
          (edNMul_valid hP _) (edPointNeg_valid (edNMul_valid hP _))
            (edPointNeg_valid (edNMul_valid hP _)),
        hAffNeg _ (edNMul_valid hP _),
        hAffComm edPointNeutral _ edPointNeutral_valid (edPointNeg_valid (edNMul_valid hP _)),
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
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega]
      exact hSubNat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [show Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega,
        hSubNat n (m + 1), hAffComm (edNMul n P) (Boot0.edPointNeg (edNMul (m + 1) P))
          (edNMul_valid hP n) (edPointNeg_valid (edNMul_valid hP (m + 1)))]
      rfl
    | negSucc n =>
      rw [show Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) from rfl]
      dsimp only [edZMul]
      have hEqSum : (edNMul (m + n + 1 +
        1) P).Equiv (edPointAdd (edNMul (m + 1) P) (edNMul (n + 1) P)) := by
        rw [extPointEquiv_iff_aff (edNMul_valid hP _)
          (edPointAdd_valid (edNMul_valid hP _) (edNMul_valid hP _)),
          aff_edPointAdd (edNMul_valid hP _) (edNMul_valid hP _),
          show m + n + 1 + 1 = (m + 1) + (n + 1) by omega]
        exact aff_edNMul_add hP (m + 1) (n + 1)
      have hNC :=
        edPointNeg_congr (edNMul_valid hP _)
        (edPointAdd_valid (edNMul_valid hP _) (edNMul_valid hP _)) hEqSum
      rw [(extPointEquiv_iff_aff (edPointNeg_valid (edNMul_valid hP _))
        (edPointNeg_valid (edPointAdd_valid (edNMul_valid hP _) (edNMul_valid hP _)))).mp hNC]
      exact hNegAdd (edNMul (m + 1) P) (edNMul (n + 1) P) (edNMul_valid hP _) (edNMul_valid hP _)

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
    have hnn : (Boot0.edPointNeg (Boot0.edPointNeg (edNMul (n + 1) P))).Equiv (edNMul (n + 1) P) :=
      by
      dsimp only [Boot0.edPointNeg]
      have hX : feNeg (feNeg (edNMul (n + 1) P).X) = (edNMul (n + 1) P).X := by
        have h1 := modP_trans (modP_feNeg _) (modP_neg (modP_feNeg (edNMul (n + 1) P).X))
        rw [Int.neg_neg] at h1
        have h2 := natMod_of_modP h1
        rwa [Nat.mod_eq_of_lt (feNeg_lt _), Nat.mod_eq_of_lt hV.1.1] at h2
      rw [hX, Nat.mod_eq_of_lt hV.1.2.1, Nat.mod_eq_of_lt hV.1.2.1,
        Nat.mod_eq_of_lt hV.1.2.2.1, Nat.mod_eq_of_lt hV.1.2.2.1]
      exact ⟨rfl, rfl⟩
    exact extPointEquiv_symm hnn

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
  have hTooth : ∀ (e : Nat) (b : Bool),
      (edSignedTooth e b).Valid ∧
      (edSignedTooth e b).Equiv (edZMul ((if b then (1 : Int) else -1) *
        (2 : Int) ^ e) edPointBase) := by
    intro e b
    have ⟨hv, heq⟩ := edBasePow2_valid_equiv e
    cases b
    · simp only [edSignedTooth, Bool.false_eq_true, ↓reduceIte, edPointNeg_eq_boot0 hv]
      refine ⟨edPointNeg_valid hv, ?_⟩
      have h1 : ((-1 : Int) * (2 : Int) ^ e) = -((2 ^ e : Nat) : Int) := by
        rw [Int.neg_mul, Int.one_mul]; simp
      rw [h1]
      exact extPointEquiv_trans (edPointNeg_valid (edNMul_valid edPointBase_valid (2 ^ e)))
        (edPointNeg_congr hv (edNMul_valid edPointBase_valid (2 ^ e)) heq)
        (extPointEquiv_symm (edZMul_neg_pub edPointBase_valid ((2 ^ e : Nat) : Int)))
    · simp only [edSignedTooth, ↓reduceIte, Int.one_mul]
      have h1 : ((2 : Int) ^ e) = ((2 ^ e : Nat) : Int) := by simp
      rw [h1]; exact ⟨hv, heq⟩
  let sh := 32 * c.val
  have h0 := hTooth sh ((idx.val &&& 1) == 1)
  have h1 := hTooth (64 + sh) (((idx.val >>> 1) &&& 1) == 1)
  have h2 := hTooth (128 + sh) (((idx.val >>> 2) &&& 1) == 1)
  have h3 := edBasePow2_valid_equiv (192 + sh)
  have h3z : (edBasePow2 (192 + sh)).Equiv (edZMul ((2 : Int) ^ (192 + sh)) edPointBase) := by
    have : ((2 : Int) ^ (192 + sh)) = ((2 ^ (192 + sh) : Nat) : Int) := by simp
    rw [this]; exact h3.2
  dsimp only [edCombPoint, edCombCoeffInt]
  have h32V := edPointAdd_valid h3.1 h2.1
  have h10V := edPointAdd_valid h1.1 h0.1
  refine ⟨edPointAdd_valid h32V h10V, ?_⟩
  have h32Eq := extPointEquiv_trans
    (edPointAdd_valid (edZMul_valid edPointBase_valid _) (edZMul_valid edPointBase_valid _))
    (edPointAdd_congr h3.1 (edZMul_valid edPointBase_valid _) h2.1
      (edZMul_valid edPointBase_valid _) h3z h2.2)
    (extPointEquiv_symm (edZMul_add_pub edPointBase_valid _ _))
  have h10Eq := extPointEquiv_trans
    (edPointAdd_valid (edZMul_valid edPointBase_valid _) (edZMul_valid edPointBase_valid _))
    (edPointAdd_congr h1.1 (edZMul_valid edPointBase_valid _) h0.1
      (edZMul_valid edPointBase_valid _) h1.2 h0.2)
    (extPointEquiv_symm (edZMul_add_pub edPointBase_valid _ _))
  have hTot := extPointEquiv_trans
    (edPointAdd_valid (edZMul_valid edPointBase_valid _) (edZMul_valid edPointBase_valid _))
    (edPointAdd_congr h32V (edZMul_valid edPointBase_valid _) h10V
      (edZMul_valid edPointBase_valid _) h32Eq h10Eq)
    (extPointEquiv_symm (edZMul_add_pub edPointBase_valid _ _))
  simpa only [Int.add_assoc] using hTot

private theorem edScalarmultAux_add (a b k : Nat) (P Q : ExtPoint) :
    edScalarmultAux (a + b) k P Q = edScalarmultAux b k P (edScalarmultAux a (k / 2 ^ b) P Q) := by
  induction a generalizing Q with
  | zero => simp [edScalarmultAux]
  | succ m ih =>
    rw [Nat.succ_add]
    dsimp only [edScalarmultAux]
    have hdiv : k / 2 ^ (m + b) = k / 2 ^ b / 2 ^ m := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm]
    rw [hdiv, ← ih]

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
  have hok : (q4.X * 1) % p25519 = (0 * q4.Z) % p25519 ∧
      (q4.Y * 1) % p25519 = (1 * q4.Z) % p25519 := by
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
    have hrLt : r < 2 ^ 256 := by rcases hr with ⟨_, h⟩ | h; exact h; omega
    exact extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hrLt)
  · simp only [hodd, ↓reduceIte]
    have hrL : r + edL < 2 ^ 256 := by rcases hr with ⟨h1, _⟩ | h; exact absurd h1 hodd; exact h
    have hrLt : r < 2 ^ 256 := by omega
    change (edNMul (r + edL) edPointBase).Equiv (edScalarmult r edPointBase)
    have hAdd : (edNMul (r +
      edL) edPointBase).Equiv (edPointAdd (edNMul r edPointBase) (edNMul edL edPointBase)) := by
      rw [extPointEquiv_iff_aff (edNMul_valid edPointBase_valid (r + edL))
        (edPointAdd_valid (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL)),
        aff_edPointAdd (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL)]
      exact aff_edNMul_add edPointBase_valid r edL
    have hStep1 := extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL))
      hAdd
      (edPointAdd_congr (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid r)
        (edNMul_valid edPointBase_valid edL) edPointNeutral_valid
        (extPointEquiv_refl _) hNML)
    have hStep2 := extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid edPointBase_valid r) edPointNeutral_valid)
      hStep1 (edPointAdd_neutral_right (edNMul r edPointBase))
    exact extPointEquiv_trans (edNMul_valid edPointBase_valid r) hStep2
      (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hrLt))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

