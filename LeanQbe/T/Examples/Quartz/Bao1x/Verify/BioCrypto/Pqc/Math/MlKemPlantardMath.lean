/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

/-!
# Unsigned Plantard Arithmetic & 16-bit SWAR Bounds (`MlKemPlantardMath`)

Pure mathematical foundation (`<= std3`, `0` sorry, `0` Kraken TCB types) for Bao1x firmware
modular arithmetic and 16-bit SWAR lane invariants:
1. Generic radix-`R` and 32-bit Unsigned Plantard reduction (`plantardU`, `makePlantardZu`,
   `makeRawZu`), Euclidean identity, unconditional `< q` bound, and exact congruence modulo `q`.
2. Specializations for ML-KEM (`q = 3329`, incl. `UNSCALE_1976` and `SCALE_1888`),
   Kronecker `FNT-257` (`p' = 257`), and Kronecker `NTT-769` (`p' = 769`).
3. 16-bit SWAR lane packing/isolation, 7-layer CT NTT `+7q` pre-bias bounds, and
   7-layer GS INTT `1/8`-poly mid-reduce + 32-bit L6 bounds.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. Generic Radix-`R` & 32-bit Unsigned Plantard Modular Arithmetic -/

/-- Bao1x 2-instruction Unsigned Plantard step (`mul` + `mulhu`):
`((a * zu) mod 2^32 * q) / 2^32`. -/
def plantardU (q a zu : Nat) : Nat :=
  ((a * zu) % 2 ^ 32 * q) / 2 ^ 32

/-- Precomputed Unsigned Plantard constant `zu = ((-z * 2^32) mod q * q⁻¹) mod 2^32`. -/
def makePlantardZu (q qInv32 z : Nat) : Nat :=
  (q - (z * 2 ^ 32) % q) % q * qInv32 % 2 ^ 32

/-- Raw Unsigned Plantard constant `zu = (b * q⁻¹) mod 2^32` (for pre-scaled `b`). -/
def makeRawZu (qInv32 b : Nat) : Nat :=
  (b * qInv32) % 2 ^ 32

theorem mod_eq_of_add_mod_zero (q x y c : Nat) (hq : 0 < q)
    (hx : (x + c) % q = 0) (hy : (y + c) % q = 0) : x % q = y % q := by
  have h1 : (x % q + c % q) % q = 0 := by
    rw [← Nat.add_mod, hx]
  have h2 : (y % q + c % q) % q = 0 := by
    rw [← Nat.add_mod, hy]
  have hxl := Nat.mod_lt x hq
  have hyl := Nat.mod_lt y hq
  have hcl := Nat.mod_lt c hq
  have hsum : ∀ a b : Nat, a < q → b < q → (a + b) % q = 0 → a + b = 0 ∨ a + b = q := by
    intro a b ha hb hab
    by_cases hlt : a + b < q
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt hlt] at hab)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab
      exact Or.inr (by omega)
  have hx0 := hsum (x % q) (c % q) hxl hcl h1
  have hy0 := hsum (y % q) (c % q) hyl hcl h2
  omega

/-- Generic radix-`R` Euclidean identity for Unsigned Plantard arithmetic (shared across
32-bit `R = 2^32` and 64-bit `R = 2^64`). -/
theorem plantardU_radix_raw_identity (R q qInv a b : Nat)
    (hinv : (q * qInv) % R = 1) (hfit : a * b < R) :
    ((a * ((b * qInv) % R)) % R * q) / R * R + a * b =
      (a * ((b * qInv) % R)) % R * q := by
  have hrem : (a * ((b * qInv) % R) % R * q) % R = a * b := by
    have h1 : (a * ((b * qInv) % R) % R * q) % R = (a * b * (q * qInv)) % R := by
      rw [Nat.mul_mod (a * _ % R), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod (a * _), Nat.mul_mod a ((b * qInv) % R), Nat.mod_mod,
        ← Nat.mul_mod a (b * qInv), ← Nat.mul_mod]
      congr 1
      ac_rfl
    rw [h1, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hfit]
  have hdm := Nat.div_add_mod (a * ((b * qInv) % R) % R * q) R
  rw [hrem, Nat.mul_comm R] at hdm
  exact hdm

/-- Generic radix-`R` exact modular congruence for Unsigned Plantard arithmetic. -/
theorem plantardU_radix_mul_mod (R q qInv rInv a z : Nat)
    (hR : 0 < R) (hq : 0 < q) (hinv : (q * qInv) % R = 1) (hr : (R * rInv) % q = 1)
    (ha : a * (q - 1) < R) :
    ((a * (((q - (z * R) % q) % q * qInv) % R)) % R * q) / R = (a * z) % q := by
  let b := (q - (z * R) % q) % q
  have hb_lt : b < q := Nat.mod_lt _ hq
  have hfit : a * b < R :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_sub_one_of_lt hb_lt)) ha
  have hid := plantardU_radix_raw_identity R q qInv a b hinv hfit
  have hsum : (b + z * R) % q = 0 := by
    have hz := Nat.mod_lt (z * R) hq
    rw [Nat.add_mod, show b % q = (q - z * R % q) % q from Nat.mod_mod _ _]
    have h2 : ((q - z * R % q) % q + z * R % q) % q = ((q - z * R % q) + z * R % q) % q := by
      rw [Nat.add_mod (q - z * R % q), Nat.mod_mod]
    rw [h2, Nat.sub_add_cancel (Nat.le_of_lt hz), Nat.mod_self]
  have hcongr : (((a * ((b * qInv) % R)) % R * q) / R * R) % q = (a * z * R) % q := by
    apply mod_eq_of_add_mod_zero q _ _ (a * b) hq
    · rw [hid, Nat.mul_mod_left]
    · rw [show a * z * R + a * b = a * (b + z * R) by grind, Nat.mul_mod, hsum,
        Nat.mul_zero, Nat.zero_mod]
  have hlt : ((a * ((b * qInv) % R)) % R * q) / R < q :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hR) hq)
  have hx : (((a * ((b * qInv) % R)) % R * q) / R * R * rInv) % q =
      ((a * ((b * qInv) % R)) % R * q) / R % q := by
    rw [Nat.mul_assoc, Nat.mul_mod, hr, Nat.mul_one, Nat.mod_mod]
  have hy : (a * z * R * rInv) % q = (a * z) % q := by
    rw [Nat.mul_assoc, Nat.mul_mod, hr, Nat.mul_one, Nat.mod_mod]
  rw [← Nat.mod_eq_of_lt hlt, ← hx, ← hy, Nat.mul_mod (_ * R), hcongr, ← Nat.mul_mod]

/-- Unconditional output range of `plantardU`: strictly `< q` for all `a, zu` when `0 < q`. -/
theorem plantardU_lt (q a zu : Nat) (hq : 0 < q) : plantardU q a zu < q :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) hq)

/-- Master Euclidean identity for 32-bit Unsigned Plantard arithmetic. -/
theorem plantardU_raw_identity (q qInv32 a b : Nat)
    (hinv : (q * qInv32) % 2 ^ 32 = 1) (hfit : a * b < 2 ^ 32) :
    let u := (a * makeRawZu qInv32 b) % 2 ^ 32
    plantardU q a (makeRawZu qInv32 b) * 2 ^ 32 + a * b = u * q :=
  plantardU_radix_raw_identity (2 ^ 32) q qInv32 a b hinv hfit

/-- Exact modular congruence of `plantardU` with `makePlantardZu`. -/
theorem plantardU_eq_mul_mod (q qInv32 rInv a z : Nat)
    (hq : 0 < q) (hinv : (q * qInv32) % 2 ^ 32 = 1) (hr : (2 ^ 32 * rInv) % q = 1)
    (ha : a * (q - 1) < 2 ^ 32) :
    plantardU q a (makePlantardZu q qInv32 z) = (a * z) % q :=
  plantardU_radix_mul_mod (2 ^ 32) q qInv32 rInv a z (by decide) hq hinv hr ha

/-- Exact congruence for raw `makeRawZu qInv32 z`: `y = (a * z * negRInv) % q`. -/
theorem plantardU_raw_eq_neg_mul_mod (q qInv32 negRInv a z : Nat)
    (hq : 0 < q) (hinv : (q * qInv32) % 2 ^ 32 = 1)
    (hneg : (negRInv * 2 ^ 32 + 1) % q = 0) (hfit : a * z < 2 ^ 32) :
    plantardU q a (makeRawZu qInv32 z) = (a * z * negRInv) % q := by
  have hid := plantardU_raw_identity q qInv32 a z hinv hfit
  have hq0 : (plantardU q a (makeRawZu qInv32 z) * 2 ^ 32 + a * z) % q = 0 := by
    rw [hid, Nat.mul_mod_left]
  have h1 : (plantardU q a (makeRawZu qInv32 z) * (negRInv * 2 ^ 32 + 1)) % q = 0 := by
    rw [Nat.mul_mod, hneg, Nat.mul_zero, Nat.zero_mod]
  have h2 : (plantardU q a (makeRawZu qInv32 z) * (negRInv * 2 ^ 32 + 1) +
      a * z * negRInv) % q = (a * z * negRInv) % q := by
    rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod]
  have h3 : plantardU q a (makeRawZu qInv32 z) * (negRInv * 2 ^ 32 + 1) + a * z * negRInv =
      plantardU q a (makeRawZu qInv32 z) +
        (plantardU q a (makeRawZu qInv32 z) * 2 ^ 32 + a * z) * negRInv := by
    grind
  have h4 : ((plantardU q a (makeRawZu qInv32 z) * 2 ^ 32 + a * z) * negRInv) % q = 0 := by
    rw [Nat.mul_mod, hq0, Nat.zero_mul, Nat.zero_mod]
  rw [h3, Nat.add_mod, h4, Nat.add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt (plantardU_lt q a _ hq)] at h2
  exact h2

/-! ## 2. Specializations for `q = 3329`, `p' = 257`, and `p' = 769` -/

def mlkemQInv32 : Nat := 1806234369
def mlkemPlantardUnscale : Nat := 1976
def mlkemPlantardScale1888 : Nat := 1888
def mlkemInvPow32 : Nat := 1929
def mlkemNegInvPow32 : Nat := 1400

def fnt257Q : Nat := 257
def fnt257Zeta : Nat := 3
def fnt257Inv128 : Nat := 255
def fnt257QInv32 : Nat := 4278255361
def fnt257InvPow32 : Nat := 1
def fnt257NegInvPow32 : Nat := 256

def ntt769Q : Nat := 769
def ntt769Zeta : Nat := 343
def ntt769Inv128 : Nat := 763
def ntt769QInv32 : Nat := 3842571521
def ntt769InvPow32 : Nat := 81
def ntt769NegInvPow32 : Nat := 688

theorem mlkemQInv32_spec : (mlkemQ * mlkemQInv32) % 2 ^ 32 = 1 := by decide
theorem mlkemPlantardUnscale_spec : (mlkemPlantardUnscale + 2 ^ 32) % mlkemQ = 0 := by decide
theorem mlkemPlantardScale1888_spec :
    (mlkemPlantardScale1888 + mlkemInv128 * 2 ^ 32) % mlkemQ = 0 := by decide
theorem mlkemInvPow32_spec : (2 ^ 32 * mlkemInvPow32) % mlkemQ = 1 := by decide
theorem mlkemNegInvPow32_spec : (mlkemNegInvPow32 * 2 ^ 32 + 1) % mlkemQ = 0 := by decide

theorem fnt257QInv32_spec : (fnt257Q * fnt257QInv32) % 2 ^ 32 = 1 := by decide
theorem fnt257InvPow32_spec : (2 ^ 32 * fnt257InvPow32) % fnt257Q = 1 := by decide
theorem fnt257NegInvPow32_spec : (fnt257NegInvPow32 * 2 ^ 32 + 1) % fnt257Q = 0 := by decide

theorem ntt769QInv32_spec : (ntt769Q * ntt769QInv32) % 2 ^ 32 = 1 := by decide
theorem ntt769InvPow32_spec : (2 ^ 32 * ntt769InvPow32) % ntt769Q = 1 := by decide
theorem ntt769NegInvPow32_spec : (ntt769NegInvPow32 * 2 ^ 32 + 1) % ntt769Q = 0 := by decide

/-- ML-KEM `q = 3329` Unsigned Plantard exactness (for all `a ≤ 1290167`). -/
theorem mlkem_plantardU_exact (a z : Nat) (ha : a ≤ 1290167) :
    plantardU mlkemQ a (makePlantardZu mlkemQ mlkemQInv32 z) = (a * z) % mlkemQ ∧
    plantardU mlkemQ a (makePlantardZu mlkemQ mlkemQInv32 z) < mlkemQ :=
  ⟨plantardU_eq_mul_mod mlkemQ mlkemQInv32 mlkemInvPow32 a z (by decide) mlkemQInv32_spec
      mlkemInvPow32_spec (by
        unfold mlkemQ
        omega),
   plantardU_lt mlkemQ a _ (by decide)⟩

/-- ML-KEM `UNSCALE_KEYGEN` (`1976`) reduces any `a ≤ 1290167` to `a % 3329`. -/
theorem mlkem_plantardU_reduce (a : Nat) (ha : a ≤ 1290167) :
    plantardU mlkemQ a (makeRawZu mlkemQInv32 mlkemPlantardUnscale) = a % mlkemQ := by
  have heq : makeRawZu mlkemQInv32 mlkemPlantardUnscale =
      makePlantardZu mlkemQ mlkemQInv32 1 := by decide
  rw [heq, (mlkem_plantardU_exact a 1 ha).1, Nat.mul_one]

/-- ML-KEM `SCALE_1888` fused final INTT scaling multiplies `a ≤ 1290167` by `128⁻¹ mod 3329`. -/
theorem mlkem_plantardU_scale1888 (a : Nat) (ha : a ≤ 1290167) :
    plantardU mlkemQ a (makeRawZu mlkemQInv32 mlkemPlantardScale1888) =
      (a * mlkemInv128) % mlkemQ := by
  have heq : makeRawZu mlkemQInv32 mlkemPlantardScale1888 =
      makePlantardZu mlkemQ mlkemQInv32 mlkemInv128 := by decide
  rw [heq, (mlkem_plantardU_exact a mlkemInv128 ha).1]

/-- ML-KEM raw `makeRawZu` congruence matching `sec_rev_math_proofs.py`. -/
theorem mlkem_plantardU_raw (a z : Nat) (hfit : a * z < 2 ^ 32) :
    plantardU mlkemQ a (makeRawZu mlkemQInv32 z) = (a * z * mlkemNegInvPow32) % mlkemQ :=
  plantardU_raw_eq_neg_mul_mod mlkemQ mlkemQInv32 mlkemNegInvPow32 a z (by decide)
    mlkemQInv32_spec mlkemNegInvPow32_spec hfit

/-- FNT-257 (`p' = 257`) Unsigned Plantard exactness for all `a ≤ 16777215`. -/
theorem fnt257_plantardU_exact (a z : Nat) (ha : a ≤ 16777215) :
    plantardU fnt257Q a (makePlantardZu fnt257Q fnt257QInv32 z) = (a * z) % fnt257Q ∧
    plantardU fnt257Q a (makePlantardZu fnt257Q fnt257QInv32 z) < fnt257Q :=
  ⟨plantardU_eq_mul_mod fnt257Q fnt257QInv32 fnt257InvPow32 a z (by decide) fnt257QInv32_spec
      fnt257InvPow32_spec (by
        unfold fnt257Q
        omega),
   plantardU_lt fnt257Q a _ (by decide)⟩

/-- FNT-257 raw `makeRawZu` congruence (`y = (-a*z*2⁻³²) mod 257`). -/
theorem fnt257_plantardU_raw (a z : Nat) (hfit : a * z < 2 ^ 32) :
    plantardU fnt257Q a (makeRawZu fnt257QInv32 z) = (a * z * fnt257NegInvPow32) % fnt257Q :=
  plantardU_raw_eq_neg_mul_mod fnt257Q fnt257QInv32 fnt257NegInvPow32 a z (by decide)
    fnt257QInv32_spec fnt257NegInvPow32_spec hfit

/-- NTT-769 (`p' = 769`) Unsigned Plantard exactness for all `a ≤ 5592405`. -/
theorem ntt769_plantardU_exact (a z : Nat) (ha : a ≤ 5592405) :
    plantardU ntt769Q a (makePlantardZu ntt769Q ntt769QInv32 z) = (a * z) % ntt769Q ∧
    plantardU ntt769Q a (makePlantardZu ntt769Q ntt769QInv32 z) < ntt769Q :=
  ⟨plantardU_eq_mul_mod ntt769Q ntt769QInv32 ntt769InvPow32 a z (by decide) ntt769QInv32_spec
      ntt769InvPow32_spec (by
        unfold ntt769Q
        omega),
   plantardU_lt ntt769Q a _ (by decide)⟩

/-- NTT-769 raw `makeRawZu` congruence (`y = (-a*z*2⁻³²) mod 769`). -/
theorem ntt769_plantardU_raw (a z : Nat) (hfit : a * z < 2 ^ 32) :
    plantardU ntt769Q a (makeRawZu ntt769QInv32 z) = (a * z * ntt769NegInvPow32) % ntt769Q :=
  plantardU_raw_eq_neg_mul_mod ntt769Q ntt769QInv32 ntt769NegInvPow32 a z (by decide)
    ntt769QInv32_spec ntt769NegInvPow32_spec hfit

/-! ## 3. 16-bit SWAR Lane Isolation & NTT/INTT Overflow/Underflow Bounds -/

def packSwar16 (lo hi : Nat) : Nat := lo + hi * 2 ^ 16
def swarLo16 (w : Nat) : Nat := w % 2 ^ 16
def swarHi16 (w : Nat) : Nat := w / 2 ^ 16

theorem swar16_unpack_pack (lo hi : Nat) (hlo : lo < 2 ^ 16) :
    swarLo16 (packSwar16 lo hi) = lo ∧ swarHi16 (packSwar16 lo hi) = hi := by
  unfold swarLo16 swarHi16 packSwar16
  omega

theorem swar16_add_exact (a0 a1 b0 b1 : Nat) (h0 : a0 + b0 < 2 ^ 16) (h1 : a1 + b1 < 2 ^ 16) :
    packSwar16 a0 a1 + packSwar16 b0 b1 = packSwar16 (a0 + b0) (a1 + b1) ∧
    packSwar16 (a0 + b0) (a1 + b1) < 2 ^ 32 := by
  unfold packSwar16
  omega

theorem swar16_sub_exact (a0 a1 b0 b1 : Nat) (ha0 : a0 < 2 ^ 16) (ha1 : a1 < 2 ^ 16)
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) :
    packSwar16 a0 a1 - packSwar16 b0 b1 = packSwar16 (a0 - b0) (a1 - b1) ∧
    packSwar16 (a0 - b0) (a1 - b1) < 2 ^ 32 := by
  unfold packSwar16
  omega

theorem swar16_ct_step_bounds (q lo hi a t : Nat) (hlo : q - 1 ≤ lo) (ha1 : lo ≤ a)
    (ha2 : a ≤ hi) (ht : t < q) :
    lo - (q - 1) ≤ a + t ∧ a + t ≤ hi + (q - 1) ∧
    lo - (q - 1) ≤ a - t ∧ a - t ≤ hi + (q - 1) ∧ t ≤ a := by
  omega

theorem swar16_ct_ntt_7layer_bounds (q maxIn L : Nat) (hq : 0 < q) (hL : L ≤ 7)
    (hfit : 14 * q + maxIn - 7 < 65536) :
    0 < 7 * q - L * (q - 1) ∧
    7 * q + maxIn + L * (q - 1) < 65536 ∧
    (L < 7 → q - 1 ≤ 7 * q - L * (q - 1)) := by
  have hle1 : L * (q - 1) ≤ 7 * (q - 1) := Nat.mul_le_mul_right (q - 1) hL
  have hmul7 : 7 * (q - 1) = 7 * q - 7 := by omega
  refine ⟨by omega, by omega, fun h => ?_⟩
  have hlt1 : (L + 1) * (q - 1) ≤ 7 * (q - 1) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at hlt1
  omega

theorem mlkem_swar16_ct_ntt_bounds :
    7 * mlkemQ - 7 * (mlkemQ - 1) = 7 ∧
    7 * mlkemQ + (mlkemQ + 3) + 7 * (mlkemQ - 1) = 49931 ∧
    49931 < 65536 := by decide

theorem fnt257_swar16_ct_ntt_bounds :
    7 * fnt257Q - 7 * (fnt257Q - 1) = 7 ∧
    7 * fnt257Q + (fnt257Q - 1) + 7 * (fnt257Q - 1) = 3847 ∧
    3847 < 65536 := by decide

theorem ntt769_swar16_ct_ntt_bounds :
    7 * ntt769Q - 7 * (ntt769Q - 1) = 7 ∧
    7 * ntt769Q + (ntt769Q - 1) + 7 * (ntt769Q - 1) = 11527 ∧
    11527 < 65536 := by decide

def inttL3Mult (r : Nat) : Nat :=
  if r < 2 then 16 else if r < 4 then 8 else if r < 8 then 4 else if r < 16 then 2 else 1

def inttPostMid8Mult (r : Nat) : Nat :=
  if r < 4 then 1 else inttL3Mult r

theorem mlkem_swar16_gs_intt_bounds (r : Nat) :
    inttL3Mult r * (mlkemQ - 1) ≤ 53248 ∧
    inttPostMid8Mult r ≤ 4 ∧
    4 * inttPostMid8Mult r * (mlkemQ - 1) ≤ 53248 ∧
    8 * inttPostMid8Mult r * (mlkemQ - 1) ≤ 106496 ∧
    16 * mlkemQ > 4 * inttPostMid8Mult r * (mlkemQ - 1) ∧
    4 * inttPostMid8Mult r * (mlkemQ - 1) + 16 * mlkemQ ≤ 1290167 := by
  unfold inttPostMid8Mult inttL3Mult mlkemQ
  by_cases h1 : r < 2 <;> by_cases h2 : r < 4 <;> by_cases h3 : r < 8 <;>
    by_cases h4 : r < 16 <;> simp [h1, h2, h3, h4] <;> omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
