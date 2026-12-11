/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2

/-!
# Phase-2B Tier 2C (Part 1): `Scalar29` Montgomery Algebra, `Scalar29::sub_l` (`0x6000_df36`),
(Self-Contained)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarSubL`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-`omega`-on-255-bit-sums, 100% self-contained:
1. Pure algebraic specifications & soundness for `Scalar29::sub_l` (`dalekScalarSubLSpec`,
   `dalekScalarSubLSpec_sound`), `Scalar29::mul_internal` (`dalekScalarMulInternal`,
   `scalarKaratsubaProd65`), and `Scalar29::montgomery_mul` (`dalekScalarMontReduceSpec`,
   `dalekScalarMontMulSpec`, `dalekScalarMontMulSpec_mod_L`:
   `((2 ^ 232 * 2 ^ 29) * scalar29Val out) % edL = (scalar29Val a * scalar29Val b) % edL ∧
    scalar29Val out < edL ∧ ∀ i, (out i).toNat < 2 ^ 29`).
2. Complete machine-code verification of `Scalar29::sub_l` (`0x6000_df36`, 70 insns, 2×9-iter
   loops reading `.rodata` `L` at `0x6001_6980`, self-contained `memset36`/`memcpy36`/`black_box`)
   → `bao1xBoot0_scalar29_sub_l_correct` & `scalar29SubLCallSpec`.
3. Phase 1 of `Scalar29::montgomery_mul` (`0x6000_e164..0x6000_e548`, `303` branchless RV32IMAC
   insns in 4 `<= 76`-insn sub-traces, `65` Karatsuba `(mul, mulhu)` products into `120`-word
   depth-4 `WordTree4`) → `scalar29_mmul_phase1_correct`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Pure Algebraic Specifications & Mod-`edL` Montgomery Soundness -/

/-- Helper: `Fin 9` literal constructor. -/
abbrev f9 (n : Nat) (h : n < 9 := by decide) : Fin 9 := ⟨n, h⟩

/-- Helper: `Fin 17` literal constructor. -/
abbrev f17 (n : Nat) (h : n < 17 := by decide) : Fin 17 := ⟨n, h⟩

/-- Helper: `Fin 65` literal constructor. -/
abbrev f65 (n : Nat) (h : n < 65 := by decide) : Fin 65 := ⟨n, h⟩

/-- Exact 9 radix-29 limbs of Ed25519 group order `edL` from `.rodata` (`0x6001_6980`). -/
@[expose] def edL29 (i : Fin 9) : BitVec 32 := boot0Scalar29At RODATA_BASEPOINT_L_OFF i

/-- `curve25519-dalek` Montgomery constant `LFACTOR = -L_0^{-1} mod 2^29 = 0x12547e1b`. -/
@[expose] def SCALAR_LFACTOR : BitVec 32 := 0x12547e1b#32

/-- 29-bit limb mask `2^29 - 1 = 0x1fffffff`. -/
@[expose] def SCALAR_M29 : BitVec 32 := 0x1fffffff#32

/-- Pass-1 borrow state of `Scalar29::sub_l` after `k` limbs (`k ≤ 9`). -/
@[expose] def sublBorrow (inW : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => (sublBorrow inW k).sshiftRight 31 + inW k -
      if hk : k < 9 then edL29 ⟨k, hk⟩ else 0#32

/-- Pass-2 carry state of `Scalar29::sub_l` after `k` limbs (`k ≤ 9`). -/
@[expose] def sublCarry (diffArr : Nat → BitVec 32) (uf : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | k + 1 => (sublCarry diffArr uf k).ushiftRight 29 + diffArr k +
      ((0#32 - (uf &&& 255#32)) &&& if hk : k < 9 then edL29 ⟨k, hk⟩ else 0#32)

/-- Pure 2-pass constant-time specification of `Scalar29::sub_l` (`0x6000_df36`). -/
@[expose] def dalekScalarSubLSpec (a : Fin 9 → BitVec 32) (i : Fin 9) : BitVec 32 :=
  let inW : Nat → BitVec 32 := fun k => if hk : k < 9 then a ⟨k, hk⟩ else 0#32
  let diffArr : Nat → BitVec 32 := fun k => sublBorrow inW (k + 1) &&& SCALAR_M29
  sublCarry diffArr ((sublBorrow inW 9).ushiftRight 31) (i.val + 1) &&& SCALAR_M29

private theorem bv32_and_m29_toNat (x : BitVec 32) :
    (x &&& SCALAR_M29).toNat = x.toNat % 2 ^ 29 := by
  have hm : SCALAR_M29 = BitVec.ofNat 32 (2 ^ 29 - 1) := rfl
  rw [hm, BitVec.toNat_and]
  have h1 : (BitVec.ofNat 32 (2 ^ 29 - 1)).toNat = 2 ^ 29 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv32_ushr_toNat (x : BitVec 32) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = x.toNat / 2 ^ k
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_sshr31 (x : BitVec 32) :
    x.sshiftRight 31 = if x.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hmsb : x.msb = decide (2 ^ 31 ≤ x.toNat) := BitVec.msb_eq_toNat
  have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := rfl
  by_cases h : x.toNat < 2 ^ 31
  · have hm : x.msb = false := by rw [hmsb]; exact decide_eq_false (by omega)
    rw [ite_eq_left h]
    by_cases hi0 : i = 0
    · subst hi0; simp [BitVec.getLsbD, Nat.testBit_lt_two_pow h]
    · simp [show ¬(31 + i < 32) by omega, hm]
  · have hm : x.msb = true := by rw [hmsb]; exact decide_eq_true (by omega)
    rw [ite_eq_right h, hall, BitVec.getLsbD_allOnes, decide_eq_true hi]
    by_cases hi0 : i = 0
    · subst hi0; have hxlt := x.isLt
      have htb : x.toNat.testBit 31 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
      simpa [BitVec.getLsbD] using htb
    · simp [show ¬(31 + i < 32) by omega, hm, hi]

private theorem subl_pass1_step (bPrev a L : BitVec 32)
    (hA : a.toNat < 2 ^ 29) (hL : L.toNat < 2 ^ 29) :
    let bNext := bPrev.sshiftRight 31 + a - L
    let borrowIn : Nat := if bPrev.toNat < 2 ^ 31 then 0 else 1
    let borrowOut : Nat := if bNext.toNat < 2 ^ 31 then 0 else 1
    (bNext &&& SCALAR_M29).toNat + L.toNat + borrowIn = a.toNat + borrowOut * 2 ^ 29 := by
  intro bNext borrowIn borrowOut
  have hS : bPrev.sshiftRight 31 = if bPrev.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 :=
    bv32_sshr31 bPrev
  have hMod : (bNext &&& SCALAR_M29).toNat = bNext.toNat % 2 ^ 29 := bv32_and_m29_toNat bNext
  rw [hMod]
  by_cases hb : bPrev.toNat < 2 ^ 31
  · have hBn : bNext.toNat = (a.toNat + (2 ^ 32 - L.toNat)) % 2 ^ 32 := by
      dsimp only [bNext]; rw [hS, ite_eq_left hb, BitVec.zero_add, BitVec.toNat_sub]
      rw [Nat.add_comm]
    dsimp only [borrowIn, borrowOut]; rw [ite_eq_left hb]
    by_cases hle : L.toNat ≤ a.toNat
    · have hEq : bNext.toNat = a.toNat - L.toNat := by
        rw [hBn]; have h1 : a.toNat + (2 ^ 32 - L.toNat) = (a.toNat - L.toNat) + 2 ^ 32 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hEq, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · have hEq : bNext.toNat = 2 ^ 32 + a.toNat - L.toNat := by
        rw [hBn, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hEq, ite_eq_right (by omega)]
      have h29 : 2 ^ 32 + a.toNat - L.toNat = (2 ^ 29 + a.toNat - L.toNat) + 7 * 2 ^ 29 := by omega
      rw [h29, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  · have hBn : bNext.toNat = (2 ^ 32 - 1 + a.toNat + (2 ^ 32 - L.toNat)) % 2 ^ 32 := by
      dsimp only [bNext]; rw [hS, ite_eq_right hb, BitVec.toNat_sub, BitVec.toNat_add]
      have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
      rw [hff, Nat.add_comm (2 ^ 32 - L.toNat), Nat.mod_add_mod]
    dsimp only [borrowIn, borrowOut]; rw [ite_eq_right hb]
    by_cases hle : L.toNat + 1 ≤ a.toNat
    · have hEq : bNext.toNat = a.toNat - L.toNat - 1 := by
        rw [hBn]
        have h1 : 2 ^ 32 - 1 + a.toNat + (2 ^ 32 - L.toNat) =
            (a.toNat - L.toNat - 1) + 2 * 2 ^ 32 := by omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hEq, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · have hEq : bNext.toNat = 2 ^ 32 + a.toNat - L.toNat - 1 := by
        rw [hBn]
        have h1 : 2 ^ 32 - 1 + a.toNat + (2 ^ 32 - L.toNat) =
            (2 ^ 32 + a.toNat - L.toNat - 1) + 2 ^ 32 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hEq, ite_eq_right (by omega)]
      have h29 : 2 ^ 32 + a.toNat - L.toNat - 1 =
          (2 ^ 29 + a.toNat - L.toNat - 1) + 7 * 2 ^ 29 := by omega
      rw [h29, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega

private theorem subl_pass2_step (cPrev d L mask : BitVec 32)
    (hC : cPrev.toNat < 2 ^ 30) (hD : d.toNat < 2 ^ 29) (hL : L.toNat < 2 ^ 29)
    (hM : mask = 0#32 ∨ mask = 0xffffffff#32) :
    let cNext := cPrev.ushiftRight 29 + d + (mask &&& L)
    let addL : Nat := if mask = 0#32 then 0 else L.toNat
    cNext.toNat < 2 ^ 30 ∧
    (cNext &&& SCALAR_M29).toNat + (cNext.ushiftRight 29).toNat * 2 ^ 29 =
      (cPrev.ushiftRight 29).toNat + d.toNat + addL := by
  intro cNext addL
  have hML : (mask &&& L).toNat = addL := by
    dsimp only [addL]; rcases hM with rfl | rfl
    · simp
    · simp only [show (0xffffffff#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
      have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := rfl
      rw [hall, BitVec.allOnes_and]
  have hAddL : addL < 2 ^ 29 := by dsimp only [addL]; split <;> omega
  have hCp : (cPrev.ushiftRight 29).toNat ≤ 1 := by rw [bv32_ushr_toNat]; omega
  have hCn : cNext.toNat = (cPrev.ushiftRight 29).toNat + d.toNat + addL := by
    dsimp only [cNext]
    rw [BitVec.toNat_add, BitVec.toNat_add, hML,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, ?_⟩
  rw [bv32_and_m29_toNat, bv32_ushr_toNat, hCn]
  have hd := Nat.div_add_mod ((cPrev.ushiftRight 29).toNat + d.toNat + addL) (2 ^ 29)
  rw [Nat.mul_comm (2 ^ 29)] at hd; omega

private theorem edL29_lt_29 (i : Fin 9) : (edL29 i).toNat < 2 ^ 29 :=
  (show ∀ k : Fin 9, (edL29 k).toNat < 2 ^ 29 by decide) i

private theorem scalar29Val_edL29 : scalar29Val edL29 = edL :=
  bao1xBoot0_ed25519_rodata_exact.2.2.2.2.2.2.1

private theorem scalar29Val_lt_261 (x : Fin 9 → BitVec 32)
    (h : ∀ i : Fin 9, (x i).toNat < 2 ^ 29) : scalar29Val x < 2 ^ 232 * 2 ^ 29 := by
  unfold scalar29Val
  have h0 := h (f9 0); have h1 := h (f9 1); have h2 := h (f9 2); have h3 := h (f9 3)
  have h4 := h (f9 4); have h5 := h (f9 5); have h6 := h (f9 6); have h7 := h (f9 7)
  have h8 := h (f9 8)
  have step : ∀ {acc v p : Nat}, acc < 2 ^ p → v < 2 ^ 29 → acc + v * 2 ^ p < 2 ^ (p + 29) := by
    intro acc v p ha hv
    have h1 : v + 1 ≤ 2 ^ 29 := hv
    have h2 : (v + 1) * 2 ^ p ≤ 2 ^ 29 * 2 ^ p := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm 29 p] at h2
    omega
  have b1 := step h0 h1; have b2 := step b1 h2; have b3 := step b2 h3; have b4 := step b3 h4
  have b5 := step b4 h5; have b6 := step b5 h6; have b7 := step b6 h7
  have h10 := Nat.mul_le_mul_right (2 ^ 232) (show (x (f9 8)).toNat + 1 ≤ 2 ^ 29 from h8)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ 29) (2 ^ 232)] at h10
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right b7 _) (by rw [Nat.add_comm] at h10; exact h10)

private theorem telescope9_add {d L a b : Nat → Nat}
    (h0 : d 0 + L 0 + 0 = a 0 + b 1 * 2 ^ 29)
    (h1 : d 1 + L 1 + b 1 = a 1 + b 2 * 2 ^ 29)
    (h2 : d 2 + L 2 + b 2 = a 2 + b 3 * 2 ^ 29)
    (h3 : d 3 + L 3 + b 3 = a 3 + b 4 * 2 ^ 29)
    (h4 : d 4 + L 4 + b 4 = a 4 + b 5 * 2 ^ 29)
    (h5 : d 5 + L 5 + b 5 = a 5 + b 6 * 2 ^ 29)
    (h6 : d 6 + L 6 + b 6 = a 6 + b 7 * 2 ^ 29)
    (h7 : d 7 + L 7 + b 7 = a 7 + b 8 * 2 ^ 29)
    (h8 : d 8 + L 8 + b 8 = a 8 + b 9 * 2 ^ 29) :
    (d 0 + d 1 * 2 ^ 29 + d 2 * 2 ^ 58 + d 3 * 2 ^ 87 + d 4 * 2 ^ 116 +
     d 5 * 2 ^ 145 + d 6 * 2 ^ 174 + d 7 * 2 ^ 203 + d 8 * 2 ^ 232) +
    (L 0 + L 1 * 2 ^ 29 + L 2 * 2 ^ 58 + L 3 * 2 ^ 87 + L 4 * 2 ^ 116 +
     L 5 * 2 ^ 145 + L 6 * 2 ^ 174 + L 7 * 2 ^ 203 + L 8 * 2 ^ 232) =
    (a 0 + a 1 * 2 ^ 29 + a 2 * 2 ^ 58 + a 3 * 2 ^ 87 + a 4 * 2 ^ 116 +
     a 5 * 2 ^ 145 + a 6 * 2 ^ 174 + a 7 * 2 ^ 203 + a 8 * 2 ^ 232) + b 9 * (2 ^ 232 * 2 ^ 29) := by
  have st : ∀ {S1 S2 SA bi bi1 di Li ai p : Nat},
      S1 + S2 = SA + bi * 2 ^ p → di + Li + bi = ai + bi1 * 2 ^ 29 →
      (S1 + di * 2 ^ p) + (S2 + Li * 2 ^ p) = (SA + ai * 2 ^ p) + bi1 * 2 ^ (p + 29) := by
    intro S1 S2 SA bi bi1 di Li ai p hAcc hSt
    have hm := congrArg (· * 2 ^ p) hSt
    simp only [Nat.add_mul] at hm
    rw [Nat.mul_assoc bi1 (2 ^ 29) (2 ^ p), ← Nat.pow_add, Nat.add_comm 29 p] at hm
    have hL : (S1 + di * 2 ^ p) + (S2 + Li * 2 ^ p) =
        (S1 + S2) + (di * 2 ^ p + Li * 2 ^ p) := by ac_rfl
    rw [hL, hAcc]
    have hM : SA + bi * 2 ^ p + (di * 2 ^ p + Li * 2 ^ p) =
        SA + (di * 2 ^ p + Li * 2 ^ p + bi * 2 ^ p) := by ac_rfl
    rw [hM, hm, Nat.add_assoc]
  have e0 : d 0 + L 0 = a 0 + b 1 * 2 ^ 29 := by simpa only [Nat.add_zero] using h0
  have e1 := st e0 h1; have e2 := st e1 h2; have e3 := st e2 h3; have e4 := st e3 h4
  have stEnd : ∀ {S1 S2 SA bi bi1 di Li ai : Nat},
      S1 + S2 = SA + bi * 2 ^ 232 → di + Li + bi = ai + bi1 * 2 ^ 29 →
      (S1 + di * 2 ^ 232) + (S2 + Li * 2 ^ 232) =
        (SA + ai * 2 ^ 232) + bi1 * (2 ^ 232 * 2 ^ 29) := by
    intro S1 S2 SA bi bi1 di Li ai hAcc hSt
    have hm := congrArg (· * 2 ^ 232) hSt; simp only [Nat.add_mul] at hm
    rw [Nat.mul_assoc bi1 (2 ^ 29) (2 ^ 232), Nat.mul_comm (2 ^ 29) (2 ^ 232)] at hm
    have hL : (S1 + di * 2 ^ 232) + (S2 + Li * 2 ^ 232) =
        (S1 + S2) + (di * 2 ^ 232 + Li * 2 ^ 232) := by ac_rfl
    rw [hL, hAcc]
    have hM : SA + bi * 2 ^ 232 + (di * 2 ^ 232 + Li * 2 ^ 232) =
        SA + (di * 2 ^ 232 + Li * 2 ^ 232 + bi * 2 ^ 232) := by ac_rfl
    rw [hM, hm, Nat.add_assoc]
  have e5 := st e4 h5; have e6 := st e5 h6; have e7 := st e6 h7; exact stEnd e7 h8

private theorem zero_poly9 :
    0 + 0 * 2 ^ 29 + 0 * 2 ^ 58 + 0 * 2 ^ 87 + 0 * 2 ^ 116 +
    0 * 2 ^ 145 + 0 * 2 ^ 174 + 0 * 2 ^ 203 + 0 * 2 ^ 232 = 0 := by
  simp only [Nat.zero_mul, Nat.add_zero]

/-- **Pure Algebraic Soundness of `dalekScalarSubLSpec` (`<= std3`, zero 255-bit `omega`):**
For ALL 9-limb inputs `a` with `∀ i, (a i).toNat < 2 ^ 29`, `dalekScalarSubLSpec a` computes
exact conditional subtraction `if scalar29Val a < edL then scalar29Val a else scalar29Val a - edL`
with all output limbs strictly `< 2 ^ 29`! -/
theorem dalekScalarSubLSpec_sound (a : Fin 9 → BitVec 32)
    (hA : ∀ i : Fin 9, (a i).toNat < 2 ^ 29) :
    (∀ i : Fin 9, (dalekScalarSubLSpec a i).toNat < 2 ^ 29) ∧
    scalar29Val (dalekScalarSubLSpec a) =
      if scalar29Val a < edL then scalar29Val a else scalar29Val a - edL := by
  let inW : Nat → BitVec 32 := fun k => if hk : k < 9 then a ⟨k, hk⟩ else 0#32
  let bv (k : Nat) : BitVec 32 := sublBorrow inW k
  let diff : Fin 9 → BitVec 32 := fun i => bv (i.val + 1) &&& SCALAR_M29
  let diffArr : Nat → BitVec 32 := fun k => bv (k + 1) &&& SCALAR_M29
  let uf : BitVec 32 := (bv 9).ushiftRight 31
  let mask : BitVec 32 := 0#32 - (uf &&& 255#32)
  let cv (k : Nat) : BitVec 32 := sublCarry diffArr uf k
  have hDiffLt : ∀ i : Fin 9, (diff i).toNat < 2 ^ 29 := fun i => by
    dsimp only [diff]; rw [bv32_and_m29_toNat]; exact Nat.mod_lt _ (by decide)
  let bw (k : Nat) : Nat := if (bv k).toNat < 2 ^ 31 then 0 else 1
  have hP1 : ∀ (k : Nat) (hk : k < 9),
      (diff ⟨k, hk⟩).toNat + (edL29 ⟨k, hk⟩).toNat + bw k =
        (a ⟨k, hk⟩).toNat + bw (k + 1) * 2 ^ 29 := fun k hk => by
    have hEq : bv (k + 1) = (bv k).sshiftRight 31 + a ⟨k, hk⟩ - edL29 ⟨k, hk⟩ := by
      dsimp only [bv, sublBorrow, inW]; rw [dite_eq_left hk, dite_eq_left hk]
    have hSt := subl_pass1_step (bv k) (a ⟨k, hk⟩) (edL29 ⟨k, hk⟩)
      (hA ⟨k, hk⟩) (edL29_lt_29 ⟨k, hk⟩)
    dsimp only [diff, bw] at hSt ⊢; rw [hEq]; exact hSt
  have hPass1 : scalar29Val diff + edL = scalar29Val a + bw 9 * (2 ^ 232 * 2 ^ 29) := by
    rw [← scalar29Val_edL29]; unfold scalar29Val
    let dFn (k : Nat) : Nat := if hk : k < 9 then (diff ⟨k, hk⟩).toNat else 0
    let lFn (k : Nat) : Nat := if hk : k < 9 then (edL29 ⟨k, hk⟩).toNat else 0
    let aFn (k : Nat) : Nat := if hk : k < 9 then (a ⟨k, hk⟩).toNat else 0
    have hP1' : ∀ (k : Nat) (hk : k < 9), dFn k + lFn k + bw k = aFn k + bw (k + 1) * 2 ^ 29 := by
      intro k hk; dsimp only [dFn, lFn, aFn]
      rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk]; exact hP1 k hk
    have hT := telescope9_add (d := dFn) (L := lFn) (a := aFn) (b := bw)
      (hP1' 0 (by decide)) (hP1' 1 (by decide)) (hP1' 2 (by decide)) (hP1' 3 (by decide))
      (hP1' 4 (by decide)) (hP1' 5 (by decide)) (hP1' 6 (by decide)) (hP1' 7 (by decide))
      (hP1' 8 (by decide))
    dsimp only [dFn, lFn, aFn] at hT
    simp only [dite_eq_left (by decide : 0 < 9), dite_eq_left (by decide : 1 < 9),
      dite_eq_left (by decide : 2 < 9), dite_eq_left (by decide : 3 < 9),
      dite_eq_left (by decide : 4 < 9), dite_eq_left (by decide : 5 < 9),
      dite_eq_left (by decide : 6 < 9), dite_eq_left (by decide : 7 < 9),
      dite_eq_left (by decide : 8 < 9)] at hT
    exact hT
  have hMask : mask = if (bv 9).toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
    dsimp only [mask, uf]
    have hSh : (bv 9).ushiftRight 31 = if (bv 9).toNat < 2 ^ 31 then 0#32 else 1#32 := by
      apply BitVec.eq_of_toNat_eq; rw [bv32_ushr_toNat]; have hlt := (bv 9).isLt
      by_cases h : (bv 9).toNat < 2 ^ 31
      · rw [ite_eq_left h]; exact Nat.div_eq_of_lt h
      · rw [ite_eq_right h]; show (bv 9).toNat / 2 ^ 31 = 1
        exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt))
          (Nat.div_pos (Nat.le_of_not_lt h) (by decide))
    rw [hSh]; split <;> rfl
  have hMaskOr : mask = 0#32 ∨ mask = 0xffffffff#32 := by
    rw [hMask]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hP2 : ∀ (k : Nat) (hk : k < 9), (cv k).toNat < 2 ^ 30 →
      (cv (k + 1)).toNat < 2 ^ 30 ∧
      (dalekScalarSubLSpec a ⟨k, hk⟩).toNat + ((cv (k + 1)).ushiftRight 29).toNat * 2 ^ 29 =
        ((cv k).ushiftRight 29).toNat + (diff ⟨k, hk⟩).toNat +
          if mask = 0#32 then 0 else (edL29 ⟨k, hk⟩).toNat := fun k hk hck => by
    have hEq : cv (k + 1) = (cv k).ushiftRight 29 + diff ⟨k, hk⟩ + (mask &&& edL29 ⟨k, hk⟩) := by
      dsimp only [cv, sublCarry, diff, diffArr, mask]; rw [dite_eq_left hk]
    have hSt := subl_pass2_step (cv k) (diff ⟨k, hk⟩) (edL29 ⟨k, hk⟩) mask hck
      (hDiffLt ⟨k, hk⟩) (edL29_lt_29 ⟨k, hk⟩) hMaskOr
    have hOutK : dalekScalarSubLSpec a ⟨k, hk⟩ = cv (k + 1) &&& SCALAR_M29 := rfl
    rw [hOutK, hEq]; exact hSt
  obtain ⟨u1, p2_0⟩ := hP2 0 (by decide) (show (0#32 : BitVec 32).toNat < 2 ^ 30 by decide)
  obtain ⟨u2, p2_1⟩ := hP2 1 (by decide) u1; obtain ⟨u3, p2_2⟩ := hP2 2 (by decide) u2
  obtain ⟨u4, p2_3⟩ := hP2 3 (by decide) u3; obtain ⟨u5, p2_4⟩ := hP2 4 (by decide) u4
  obtain ⟨u6, p2_5⟩ := hP2 5 (by decide) u5; obtain ⟨u7, p2_6⟩ := hP2 6 (by decide) u6
  obtain ⟨u8, p2_7⟩ := hP2 7 (by decide) u7; obtain ⟨u9, p2_8⟩ := hP2 8 (by decide) u8
  have hOutLt : ∀ i : Fin 9, (dalekScalarSubLSpec a i).toNat < 2 ^ 29 := fun i => by
    dsimp only [dalekScalarSubLSpec]; rw [bv32_and_m29_toNat]; exact Nat.mod_lt _ (by decide)
  refine ⟨hOutLt, ?_⟩
  have hDiff261 := scalar29Val_lt_261 diff hDiffLt
  have hOut261 := scalar29Val_lt_261 (dalekScalarSubLSpec a) hOutLt
  have hC0z : ((cv 0).ushiftRight 29).toNat = 0 :=
    show ((0#32 : BitVec 32).ushiftRight 29).toNat = 0 by decide
  let dFn (k : Nat) : Nat := if hk : k < 9 then (diff ⟨k, hk⟩).toNat else 0
  let oFn (k : Nat) : Nat := if hk : k < 9 then (dalekScalarSubLSpec a ⟨k, hk⟩).toNat else 0
  let lFn (k : Nat) : Nat := if hk : k < 9 then (edL29 ⟨k, hk⟩).toNat else 0
  let cFn (k : Nat) : Nat := ((cv k).ushiftRight 29).toNat
  by_cases hlt : (bv 9).toNat < 2 ^ 31
  · have hBw : bw 9 = 0 := by dsimp only [bw]; rw [ite_eq_left hlt]
    rw [hBw, Nat.zero_mul, Nat.add_zero] at hPass1
    have hGe : ¬(scalar29Val a < edL) := Nat.not_lt.mpr (hPass1 ▸ Nat.le_add_left edL _)
    rw [ite_eq_right hGe]
    have hM0 : mask = 0#32 := by rw [hMask, ite_eq_left hlt]
    have hIf0 : ∀ {x y z : Nat}, x = y + (if mask = 0#32 then 0 else z) → x = y := by
      intro x y z h; rw [hM0, ite_eq_left rfl, Nat.add_zero] at h; exact h
    replace p2_0 := hIf0 p2_0; replace p2_1 := hIf0 p2_1; replace p2_2 := hIf0 p2_2
    replace p2_3 := hIf0 p2_3; replace p2_4 := hIf0 p2_4; replace p2_5 := hIf0 p2_5
    replace p2_6 := hIf0 p2_6; replace p2_7 := hIf0 p2_7; replace p2_8 := hIf0 p2_8
    have hEqOut : scalar29Val (dalekScalarSubLSpec a) +
        ((cv 9).ushiftRight 29).toNat * (2 ^ 232 * 2 ^ 29) = scalar29Val diff := by
      have mk0 : dFn 0 + 0 + 0 = oFn 0 + cFn 1 * 2 ^ 29 := by
        dsimp only [dFn, oFn, cFn]
        rw [dite_eq_left (by decide), dite_eq_left (by decide),
            Nat.add_zero, p2_0, hC0z, Nat.zero_add]
      have mkS : ∀ (k : Nat) (hk : k < 9),
          (dalekScalarSubLSpec a ⟨k, hk⟩).toNat + cFn (k + 1) * 2 ^ 29 =
            cFn k + (diff ⟨k, hk⟩).toNat →
          dFn k + 0 + cFn k = oFn k + cFn (k + 1) * 2 ^ 29 := by
        intro k hk hp; dsimp only [dFn, oFn]
        rw [dite_eq_left hk, dite_eq_left hk, Nat.add_zero, Nat.add_comm, hp]
      have hT := telescope9_add (d := dFn) (L := fun _ => 0) (a := oFn) (b := cFn)
        mk0 (mkS 1 (by decide) p2_1) (mkS 2 (by decide) p2_2) (mkS 3 (by decide) p2_3)
        (mkS 4 (by decide) p2_4) (mkS 5 (by decide) p2_5) (mkS 6 (by decide) p2_6)
        (mkS 7 (by decide) p2_7) (mkS 8 (by decide) p2_8)
      rw [zero_poly9, Nat.add_zero] at hT
      dsimp only [dFn, oFn, cFn] at hT
      simp only [dite_eq_left (by decide : 0 < 9), dite_eq_left (by decide : 1 < 9),
        dite_eq_left (by decide : 2 < 9), dite_eq_left (by decide : 3 < 9),
        dite_eq_left (by decide : 4 < 9), dite_eq_left (by decide : 5 < 9),
        dite_eq_left (by decide : 6 < 9), dite_eq_left (by decide : 7 < 9),
        dite_eq_left (by decide : 8 < 9)] at hT
      unfold scalar29Val; exact hT.symm
    have hC9z : ((cv 9).ushiftRight 29).toNat = 0 := by
      by_cases h0 : ((cv 9).ushiftRight 29).toNat = 0
      · exact h0
      · exfalso; have h1 : 1 ≤ ((cv 9).ushiftRight 29).toNat := Nat.pos_of_ne_zero h0
        have h2 := Nat.mul_le_mul_right (2 ^ 232 * 2 ^ 29) h1
        rw [Nat.one_mul] at h2
        have h3 := Nat.le_trans h2 (Nat.le_add_left _ (scalar29Val (dalekScalarSubLSpec a)))
        rw [hEqOut] at h3; exact Nat.not_le_of_lt hDiff261 h3
    rw [hC9z, Nat.zero_mul, Nat.add_zero] at hEqOut
    rw [hEqOut, ← hPass1, Nat.add_sub_cancel]
  · have hBw : bw 9 = 1 := by dsimp only [bw]; rw [ite_eq_right hlt]
    rw [hBw, Nat.one_mul] at hPass1
    have hLtA : scalar29Val a < edL := by
      have h1 : scalar29Val a + (2 ^ 232 * 2 ^ 29) < (2 ^ 232 * 2 ^ 29) + edL :=
        hPass1 ▸ Nat.add_lt_add_right hDiff261 edL
      rw [Nat.add_comm (2 ^ 232 * 2 ^ 29) edL] at h1
      exact Nat.lt_of_add_lt_add_right h1
    rw [ite_eq_left hLtA]
    have hM1 : mask = 0xffffffff#32 := by rw [hMask, ite_eq_right hlt]
    have hMne : ¬(mask = 0#32) := by rw [hM1]; decide
    have hIf1 : ∀ {x y z : Nat}, x = y + (if mask = 0#32 then 0 else z) → x = y + z := by
      intro x y z h; rw [ite_eq_right hMne] at h; exact h
    replace p2_0 := hIf1 p2_0; replace p2_1 := hIf1 p2_1; replace p2_2 := hIf1 p2_2
    replace p2_3 := hIf1 p2_3; replace p2_4 := hIf1 p2_4; replace p2_5 := hIf1 p2_5
    replace p2_6 := hIf1 p2_6; replace p2_7 := hIf1 p2_7; replace p2_8 := hIf1 p2_8
    have hEqOut : scalar29Val diff + edL =
        scalar29Val (dalekScalarSubLSpec a) +
        ((cv 9).ushiftRight 29).toNat * (2 ^ 232 * 2 ^ 29) := by
      rw [← scalar29Val_edL29]; unfold scalar29Val
      have mk0 : dFn 0 + lFn 0 + 0 = oFn 0 + cFn 1 * 2 ^ 29 := by
        dsimp only [dFn, lFn, oFn, cFn]
        rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide),
            Nat.add_zero, p2_0, hC0z, Nat.zero_add]
      have mkS : ∀ (k : Nat) (hk : k < 9),
          (dalekScalarSubLSpec a ⟨k, hk⟩).toNat + cFn (k + 1) * 2 ^ 29 =
            cFn k + (diff ⟨k, hk⟩).toNat + (edL29 ⟨k, hk⟩).toNat →
          dFn k + lFn k + cFn k = oFn k + cFn (k + 1) * 2 ^ 29 := by
        intro k hk hp; dsimp only [dFn, lFn, oFn]
        rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk, hp]; ac_rfl
      have hT := telescope9_add (d := dFn) (L := lFn) (a := oFn) (b := cFn)
        mk0 (mkS 1 (by decide) p2_1) (mkS 2 (by decide) p2_2) (mkS 3 (by decide) p2_3)
        (mkS 4 (by decide) p2_4) (mkS 5 (by decide) p2_5) (mkS 6 (by decide) p2_6)
        (mkS 7 (by decide) p2_7) (mkS 8 (by decide) p2_8)
      dsimp only [dFn, lFn, oFn, cFn] at hT
      simp only [dite_eq_left (by decide : 0 < 9), dite_eq_left (by decide : 1 < 9),
        dite_eq_left (by decide : 2 < 9), dite_eq_left (by decide : 3 < 9),
        dite_eq_left (by decide : 4 < 9), dite_eq_left (by decide : 5 < 9),
        dite_eq_left (by decide : 6 < 9), dite_eq_left (by decide : 7 < 9),
        dite_eq_left (by decide : 8 < 9)] at hT
      exact hT
    have hC9b : ((cv 9).ushiftRight 29).toNat ≤ 1 := by
      rw [bv32_ushr_toNat]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul u9)
    have hC9eq : ((cv 9).ushiftRight 29).toNat = 1 := by
      by_cases h0 : ((cv 9).ushiftRight 29).toNat = 0
      · rw [h0, Nat.zero_mul, Nat.add_zero] at hEqOut
        have h1 : scalar29Val a + (2 ^ 232 * 2 ^ 29) < 2 ^ 232 * 2 ^ 29 :=
          hPass1 ▸ hEqOut ▸ hOut261
        exact False.elim (Nat.not_lt.mpr (Nat.le_add_left _ _) h1)
      · exact Nat.le_antisymm hC9b (Nat.pos_of_ne_zero h0)
    rw [hC9eq, Nat.one_mul] at hEqOut
    exact Nat.add_right_cancel (hEqOut.symm.trans hPass1)

/-! ## 2. Self-Contained `Scalar29::sub_l` (`0x6000_df36`, 70 insns) Machine-Code Proof -/

private noncomputable def tr_bb_s1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000df28#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x6000df2a#32, 4, .SB .a0 ⟨.sp, (.int64 15)⟩),
  (0x6000df2e#32, 4, .LBU .a0 ⟨.sp, (.int64 15)⟩), (0x6000df32#32, 2, .ADDI .sp .sp (.int64 16))
]
private theorem chk_bb_s1 : boot0CheckTrace tr_bb_s1 := by decide
private theorem boot0_bb_ret_s1 :
    boot0FetchDecode 0x6000df34#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private noncomputable def tr_ms36_p1 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013dfc#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_ms36_p2 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e02#32, 4, .SUB .a3 .x0 .a0), (0x60013e06#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e0a#32, 4, .ADD .a4 .a0 .a6)]
private noncomputable def tr_ms36_p3 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e20#32, 4, .SUB .a2 .a2 .a6), (0x60013e24#32, 4, .ANDI .a3 .a2 (.int64 (-4))),
  (0x60013e28#32, 2, .ADD .a3 .a3 .a4)]
private noncomputable def tr_ms36_p4 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e2e#32, 4, .ANDI .a6 .a1 (.int64 255)), (0x60013e32#32, 4, .LUI .a5 (.int64 0x1010)),
  (0x60013e36#32, 4, .ADDI .a5 .a5 (.int64 257)), (0x60013e3a#32, 4, .MUL .a5 .a6 .a5)]
private noncomputable def tr_ms36_wl : List (BitVec 32 × Nat × Operation) := [
  (0x60013e3e#32, 2, .SW .a5 ⟨.a4, (.int64 0)⟩), (0x60013e40#32, 2, .ADDI .a4 .a4 (.int64 4))]
private noncomputable def tr_ms36_ep : List (BitVec 32 × Nat × Operation) := [
  (0x60013e46#32, 2, .ANDI .a2 .a2 (.int64 3)), (0x60013e48#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_mc36_p1 : List (BitVec 32 × Nat × Operation) := [
  (0x60013df4#32, 4, .AUIPC .t1 (.int64 0x0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116))]
private noncomputable def tr_mc36_p2 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, (.int64 12)⟩),
  (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_mc36_p3 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)]
private noncomputable def tr_mc36_p4 : List (BitVec 32 × Nat × Operation) := [
  (0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
  (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
  (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)]
private noncomputable def tr_mc36_p5 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013eb2#32, 2, .ADD .a2 .x0 .s0)]
private noncomputable def tr_mc36_wl : List (BitVec 32 × Nat × Operation) := [
  (0x60013eb4#32, 2, .LW .a5 ⟨.a2, (.int64 0)⟩), (0x60013eb6#32, 4, .SW .a5 ⟨.t6, (.int64 0)⟩),
  (0x60013eba#32, 2, .ADDI .t6 .t6 (.int64 4)), (0x60013ebc#32, 2, .ADDI .a2 .a2 (.int64 4))]
private noncomputable def tr_mc36_e1 : List (BitVec 32 × Nat × Operation) := [
  (0x60013ec2#32, 4, .ADD .a1 .s0 .a4), (0x60013ec6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013eca#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_mc36_e2 : List (BitVec 32 × Nat × Operation) :=
  [(0x60013ed2#32, 2, .JAL .x0 (.int64 28))]
private noncomputable def tr_mc36_e3 : List (BitVec 32 × Nat × Operation) := [
  (0x60013eee#32, 2, .LW .s0 ⟨.sp, (.int64 12)⟩), (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]

private theorem chk_ms36_p1 : boot0CheckTrace tr_ms36_p1 := by decide
private theorem chk_ms36_p2 : boot0CheckTrace tr_ms36_p2 := by decide
private theorem chk_ms36_p3 : boot0CheckTrace tr_ms36_p3 := by decide
private theorem chk_ms36_p4 : boot0CheckTrace tr_ms36_p4 := by decide
private theorem chk_ms36_wl : boot0CheckTrace tr_ms36_wl := by decide
private theorem chk_ms36_ep : boot0CheckTrace tr_ms36_ep := by decide
private theorem chk_mc36_p1 : boot0CheckTrace tr_mc36_p1 := by decide
private theorem chk_mc36_p2 : boot0CheckTrace tr_mc36_p2 := by decide
private theorem chk_mc36_p3 : boot0CheckTrace tr_mc36_p3 := by decide
private theorem chk_mc36_p4 : boot0CheckTrace tr_mc36_p4 := by decide
private theorem chk_mc36_p5 : boot0CheckTrace tr_mc36_p5 := by decide
private theorem chk_mc36_wl : boot0CheckTrace tr_mc36_wl := by decide
private theorem chk_mc36_e1 : boot0CheckTrace tr_mc36_e1 := by decide
private theorem chk_mc36_e2 : boot0CheckTrace tr_mc36_e2 := by decide
private theorem chk_mc36_e3 : boot0CheckTrace tr_mc36_e3 := by decide

private abbrev bfd := boot0FetchDecode

private theorem dec_ms36_1 : bfd 0x60013dfe#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 94)⟩) := by decide
private theorem dec_ms36_2 : bfd 0x60013e0e#32 = some (4, ⟨.BGEU .a0 .a4 (.int64 18)⟩) := by decide
private theorem dec_ms36_3 : bfd 0x60013e2a#32 = some (4, ⟨.BGEU .a4 .a3 (.int64 28)⟩) := by decide
private theorem dec_ms36_4 :
    bfd 0x60013e42#32 = some (4, ⟨.BLTU .a4 .a3 (.int64 (-4))⟩) := by decide
private theorem dec_ms36_5 : bfd 0x60013e4c#32 = some (4, ⟨.BGEU .a3 .a4 (.int64 14)⟩) := by decide
private theorem dec_ms36_r : bfd 0x60013e5a#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
private theorem dec_mc36_1 : bfd 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) := by decide
private theorem dec_mc36_2 : bfd 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) := by decide
private theorem dec_mc36_3 : bfd 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) := by decide
private theorem dec_mc36_4 : bfd 0x60013eae#32 = some (4, ⟨.BGEU .t6 .a3 (.int64 20)⟩) := by decide
private theorem dec_mc36_5 :
    bfd 0x60013ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) := by decide
private theorem dec_mc36_6 : bfd 0x60013ece#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 16)⟩) := by decide
private theorem dec_mc36_r : bfd 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private noncomputable def tr_subl_pre : List (BitVec 32 × Nat × Operation) := [
  (0x6000df36#32, 2, .ADDI .sp .sp (.int64 (-80))), (0x6000df38#32, 2, .SW .ra ⟨.sp, (.int64 76)⟩),
  (0x6000df3a#32, 2, .SW .s0 ⟨.sp, (.int64 72)⟩), (0x6000df3c#32, 2, .SW .s1 ⟨.sp, (.int64 68)⟩),
  (0x6000df3e#32, 2, .SW .s2 ⟨.sp, (.int64 64)⟩), (0x6000df40#32, 2, .SW .s3 ⟨.sp, (.int64 60)⟩),
  (0x6000df42#32, 2, .SW .s4 ⟨.sp, (.int64 56)⟩), (0x6000df44#32, 2, .SW .s5 ⟨.sp, (.int64 52)⟩),
  (0x6000df46#32, 2, .SW .s6 ⟨.sp, (.int64 48)⟩), (0x6000df48#32, 2, .ADD .s1 .x0 .a1),
  (0x6000df4a#32, 2, .ADD .s2 .x0 .a0), (0x6000df4c#32, 4, .LUI .s5 (.int64 0x20000)),
  (0x6000df50#32, 2, .ADDI .s5 .s5 (.int64 (-1))), (0x6000df52#32, 2, .ADDI .a0 .sp (.int64 12)),
  (0x6000df54#32, 4, .ADDI .a2 .x0 (.int64 36)), (0x6000df58#32, 2, .ADDI .s0 .sp (.int64 12)),
  (0x6000df5a#32, 2, .ADDI .a1 .x0 (.int64 0)), (0x6000df5c#32, 4, .AUIPC .ra (.int64 0x6)),
  (0x6000df60#32, 4, .JALR .ra .ra (.int64 (-352)))
] -- 19 insns
private noncomputable def tr_subl_l1ini : List (BitVec 32 × Nat × Operation) := [
  (0x6000df64#32, 2, .ADDI .a0 .x0 (.int64 0)), (0x6000df66#32, 4, .LUI .a1 (.int64 0x60017)),
  (0x6000df6a#32, 4, .ADDI .a1 .a1 (.int64 (-1664))), (0x6000df6e#32, 4, .ADDI .s3 .sp (.int64 48))
] -- 4 insns
private noncomputable def tr_subl_l1bod : List (BitVec 32 × Nat × Operation) := [
  (0x6000df72#32, 2, .LW .a2 ⟨.s1, (.int64 0)⟩), (0x6000df74#32, 2, .LW .a3 ⟨.a1, (.int64 0)⟩),
  (0x6000df76#32, 2, .SRAI .a0 .a0 31), (0x6000df78#32, 2, .ADD .a0 .a0 .a2),
  (0x6000df7a#32, 2, .SUB .a0 .a0 .a3), (0x6000df7c#32, 4, .AND .a2 .a0 .s5),
  (0x6000df80#32, 2, .SW .a2 ⟨.s0, (.int64 0)⟩), (0x6000df82#32, 2, .ADDI .s0 .s0 (.int64 4)),
  (0x6000df84#32, 2, .ADDI .a1 .a1 (.int64 4)), (0x6000df86#32, 2, .ADDI .s1 .s1 (.int64 4))
] -- 10 insns
private noncomputable def tr_subl_l2ini : List (BitVec 32 × Nat × Operation) := [
  (0x6000df8c#32, 2, .ADDI .s6 .x0 (.int64 0)), (0x6000df8e#32, 4, .SRLI .s4 .a0 31),
  (0x6000df92#32, 2, .ADDI .s0 .sp (.int64 12)), (0x6000df94#32, 4, .LUI .s1 (.int64 0x60017)),
  (0x6000df98#32, 4, .ADDI .s1 .s1 (.int64 (-1664)))
] -- 5 insns
private noncomputable def tr_subl_l2a : List (BitVec 32 × Nat × Operation) := [
  (0x6000df9c#32, 2, .ADD .a0 .x0 .s4), (0x6000df9e#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x6000dfa2#32, 4, .JALR .ra .ra (.int64 (-118)))
] -- 3 insns
private noncomputable def tr_subl_l2b : List (BitVec 32 × Nat × Operation) := [
  (0x6000dfa6#32, 2, .LW .a1 ⟨.s1, (.int64 0)⟩), (0x6000dfa8#32, 4, .ANDI .a0 .a0 (.int64 255)),
  (0x6000dfac#32, 2, .LW .a2 ⟨.s0, (.int64 0)⟩), (0x6000dfae#32, 4, .SUB .a0 .x0 .a0),
  (0x6000dfb2#32, 2, .AND .a0 .a0 .a1), (0x6000dfb4#32, 4, .SRLI .a1 .s6 29),
  (0x6000dfb8#32, 2, .ADD .a1 .a1 .a2), (0x6000dfba#32, 4, .ADD .s6 .a1 .a0),
  (0x6000dfbe#32, 4, .AND .a0 .s6 .s5), (0x6000dfc2#32, 2, .SW .a0 ⟨.s0, (.int64 0)⟩),
  (0x6000dfc4#32, 2, .ADDI .s0 .s0 (.int64 4)), (0x6000dfc6#32, 2, .ADDI .s1 .s1 (.int64 4))
] -- 12 insns
private noncomputable def tr_subl_post1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000dfcc#32, 2, .ADDI .a1 .sp (.int64 12)), (0x6000dfce#32, 4, .ADDI .a2 .x0 (.int64 36)),
  (0x6000dfd2#32, 2, .ADD .a0 .x0 .s2), (0x6000dfd4#32, 4, .AUIPC .ra (.int64 0x6)),
  (0x6000dfd8#32, 4, .JALR .ra .ra (.int64 (-480)))
] -- 5 insns
private noncomputable def tr_subl_epil : List (BitVec 32 × Nat × Operation) := [
  (0x6000dfdc#32, 2, .LW .ra ⟨.sp, (.int64 76)⟩), (0x6000dfde#32, 2, .LW .s0 ⟨.sp, (.int64 72)⟩),
  (0x6000dfe0#32, 2, .LW .s1 ⟨.sp, (.int64 68)⟩), (0x6000dfe2#32, 2, .LW .s2 ⟨.sp, (.int64 64)⟩),
  (0x6000dfe4#32, 2, .LW .s3 ⟨.sp, (.int64 60)⟩), (0x6000dfe6#32, 2, .LW .s4 ⟨.sp, (.int64 56)⟩),
  (0x6000dfe8#32, 2, .LW .s5 ⟨.sp, (.int64 52)⟩), (0x6000dfea#32, 2, .LW .s6 ⟨.sp, (.int64 48)⟩),
  (0x6000dfec#32, 2, .ADDI .sp .sp (.int64 80))
] -- 9 insns

private theorem chk_subl_pre : boot0CheckTrace tr_subl_pre := by decide
private theorem chk_subl_l1ini : boot0CheckTrace tr_subl_l1ini := by decide
private theorem chk_subl_l1bod : boot0CheckTrace tr_subl_l1bod := by decide
private theorem chk_subl_l2ini : boot0CheckTrace tr_subl_l2ini := by decide
private theorem chk_subl_l2a : boot0CheckTrace tr_subl_l2a := by decide
private theorem chk_subl_l2b : boot0CheckTrace tr_subl_l2b := by decide
private theorem chk_subl_post1 : boot0CheckTrace tr_subl_post1 := by decide
private theorem chk_subl_epil : boot0CheckTrace tr_subl_epil := by decide
private theorem dec_subl_bne1 :
    bfd 0x6000df88#32 = some (4, ⟨.BNE .s0 .s3 (.int64 (-22))⟩) := by decide
private theorem dec_subl_bne2 :
    bfd 0x6000dfc8#32 = some (4, ⟨.BNE .s0 .s3 (.int64 (-44))⟩) := by decide
private theorem dec_subl_ret : bfd 0x6000dfee#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem step1 {env : MmioEnv 32} {a b : MmioState 32} (h : Boot0Step env a b) :
    Boot0Steps env 1 a b := .step h (.refl (cfg := bao1xCfg) b)

private theorem neg_and3_eq_zero {p : BitVec 32} (h : p.toNat % 4 = 0) :
    (0#32 - p) &&& 3#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (3#32 : BitVec 32).toNat = 3 := rfl
  rw [BitVec.toNat_and, h3, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub]; have h0 : (0#32 : BitVec 32).toNat = 0 := rfl; rw [h0]
  have hp := p.isLt; omega

private theorem and3_eq_zero {p : BitVec 32} (h : p.toNat % 4 = 0) : p &&& 3#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (3#32 : BitVec 32).toNat = 3 := rfl
  rw [BitVec.toNat_and, h3, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem bv32_ult_add4 {base : BitVec 32} {k : Nat} (hk : k < 9)
    (hFit : base.toNat + 36 < 2 ^ 32) :
    (base + BitVec.ofNat 32 (4 * k)).ult (base + 36#32) = true := by
  change decide ((base + BitVec.ofNat 32 (4 * k)).toNat < (base + 36#32).toNat) = true
  have h36 : (36#32 : BitVec 32).toNat = 36 := rfl
  have h4k : (BitVec.ofNat 32 (4 * k)).toNat = 4 * k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hL : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, h4k, Nat.mod_eq_of_lt (by omega)]
  have hR : (base + 36#32).toNat = base.toNat + 36 := by
    rw [BitVec.toNat_add, h36, Nat.mod_eq_of_lt (by omega)]
  rw [hL, hR]; exact decide_eq_true (by omega)

private theorem bv32_ult_self_false (x : BitVec 32) : x.ult x = false := by
  change decide (x.toNat < x.toNat) = false; exact decide_eq_false (Nat.lt_irrefl _)

private theorem flatMap_congr_s1 {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem wordRegionV2_congr_s1 (base : BitVec 32) (n : Nat) (w1 w2 : Nat → BitVec 32)
    (h : ∀ i < n, w1 i = w2 i) :
    (CryptoRegionV2.word base n w1).asSep = (CryptoRegionV2.word base n w2).asSep := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
  congr 2; apply flatMap_congr_s1; intro i hi; rw [List.mem_range] at hi; rw [h i hi]


private theorem wordRegionV2_update_lt (base : BitVec 32) (n k : Nat)
    (f g : Nat → BitVec 32) :
    (CryptoRegionV2.word base n
      (fun j => if j == k then f k else if j < k then f j else g j)).asSep =
    (CryptoRegionV2.word base n (fun j => if j < k + 1 then f j else g j)).asSep := by
  apply wordRegionV2_congr_s1; intro j _
  by_cases hjk : j = k
  · subst hjk; simp
  · have hb : (j == k) = false := beq_false_of_ne hjk
    rw [hb, ite_eq_right Bool.false_ne_true]
    by_cases hjl : j < k
    · rw [ite_eq_left hjl, ite_eq_left (by omega)]
    · rw [ite_eq_right hjl, ite_eq_right (by omega)]

private theorem word4_to_byte16 (base : BitVec 32) (w : Nat → BitVec 32)
    (hV : (CryptoRegionV2.word base 4 w).Valid) :
    ∃ bs : Nat → UInt8, (CryptoRegionV2.byte base 16 bs).Valid ∧
      (CryptoRegionV2.word base 4 w).asSep = (CryptoRegionV2.byte base 16 bs).asSep := by
  let l := (CryptoRegionV2.word base 4 w).toBytes
  have hLen : l.length = 16 := by
    dsimp only [l, CryptoRegionV2.toBytes]
    have h4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [h4]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, Int.toBytes_length]
  refine ⟨fun i => l.getD i 0, by rcases hV with ⟨_, hf⟩; exact hf, ?_⟩
  have hEq : (CryptoRegionV2.word base 4 w).toBytes =
      (CryptoRegionV2.byte base 16 (fun i => l.getD i 0)).toBytes := by
    apply List.ext_getElem
    · change l.length = ((List.range 16).map _).length
      rw [hLen, List.length_map, List.length_range]
    · intro i hi1 hi2
      simp only [CryptoRegionV2.toBytes, List.getElem_map, List.getElem_range]
      change l[i]'hi1 = l.getD i 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
  unfold CryptoRegionV2.asSep; dsimp only [CryptoRegionV2.base]; rw [hEq]

private theorem u32_pack4_toBytes (b0 b1 b2 b3 : UInt8) :
    Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3])).toInt = [b0, b1, b2, b3] := by
  let x : Int := Int.ofBytes [b0, b1, b2, b3]
  have hMod : (BitVec.ofInt 32 x).toInt.take 32 = x.take 32 := by
    simp only [Int.take]
    have h1 : (BitVec.ofInt 32 x).toInt =
        ((BitVec.ofInt 32 x).toNat : Int) -
        if (BitVec.ofInt 32 x).toNat < 2 ^ 31 then 0 else 2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have h2 : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
      rw [BitVec.toNat_ofInt]; have hnn : 0 ≤ x % (2 ^ 32 : Int) := Int.emod_nonneg x (by decide)
      omega
    rw [h1, h2]; split
    · rw [Int.sub_zero, Int.emod_emod]
    · rw [show x % (2 ^ 32 : Int) - (2 ^ 32 : Int) =
            x % (2 ^ 32 : Int) + (-1) * (2 ^ 32 : Int) by omega,
          Int.add_mul_emod_self_right, Int.emod_emod]
  rw [← Int.toBytes_emod 4, hMod, Int.toBytes_emod 4]
  exact Int.toBytes_ofBytes_all [b0, b1, b2, b3]

private theorem byte16_to_word4 (base : BitVec 32) (bs : Nat → UInt8)
    (hAl : base.toNat % 4 = 0) (hV : (CryptoRegionV2.byte base 16 bs).Valid) :
    ∃ w : Nat → BitVec 32, (CryptoRegionV2.word base 4 w).Valid ∧
      (CryptoRegionV2.byte base 16 bs).asSep = (CryptoRegionV2.word base 4 w).asSep := by
  let w (k : Nat) : BitVec 32 :=
    BitVec.ofInt 32 (Int.ofBytes [bs (4 * k), bs (4 * k + 1), bs (4 * k + 2), bs (4 * k + 3)])
  refine ⟨w, ⟨hAl, hV⟩, ?_⟩
  have hEq : (CryptoRegionV2.byte base 16 bs).toBytes =
      (CryptoRegionV2.word base 4 w).toBytes := by
    dsimp only [CryptoRegionV2.toBytes, w]
    have h16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
    have h4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [h16, h4]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
               u32_pack4_toBytes, List.cons_append, List.nil_append]
  unfold CryptoRegionV2.asSep; dsimp only [CryptoRegionV2.base]; rw [hEq]


private theorem cryptoMemV2_mk0_matches (dmem : Mem 32) :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem) dmem := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep
  simp only [Std.ExtHashMap.emp_sep]

private theorem cryptoMemV2_mk0_unmatch {dmem0 dmem : Mem 32}
    (hM : (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).Matches (Eq dmem0) dmem) :
    dmem = dmem0 := by
  rcases hM with ⟨_, _, _, _, _, _, hS⟩
  unfold CryptoMemV2.asSep CryptoRegionV2.asSep at hS
  simp only [Std.ExtHashMap.emp_sep] at hS
  exact hS.symm

private theorem sep_ac_s1 {m : Mem 32} {P Q : Mem 32 → Prop} (h : P = Q) (hm : m =⋆ P) :
    m =⋆ Q := h ▸ hm

private structure SubLCal8 where
  sp : BitVec 32
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32

private noncomputable def getCal8 (cr : CryptoRegsV2) : SubLCal8 :=
  { sp := (cr.get .sp).eval, s0 := (cr.get .s0).eval, s1 := (cr.get .s1).eval,
    s2 := (cr.get .s2).eval, s3 := (cr.get .s3).eval, s4 := (cr.get .s4).eval,
    s5 := (cr.get .s5).eval, s6 := (cr.get .s6).eval, s7 := (cr.get .s7).eval }

private noncomputable def rfCal8 (rf : RegFile 32) : SubLCal8 :=
  { sp := rf.X2, s0 := rf.X8, s1 := rf.X9, s2 := rf.X18,
    s3 := rf.X19, s4 := rf.X20, s5 := rf.X21, s6 := rf.X22, s7 := rf.X23 }

private theorem cal8_eq_regs {cr : CryptoRegsV2} {m : CryptoMemV2} {rf rf0 : RegFile 32}
    (hAg : cr.agrees m rf) (hEq : getCal8 cr = rfCal8 rf0) :
    ∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7], rf.get r = rf0.get r := by
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hAg .sp).1.trans (congrArg SubLCal8.sp hEq)
  · exact (hAg .s0).1.trans (congrArg SubLCal8.s0 hEq)
  · exact (hAg .s1).1.trans (congrArg SubLCal8.s1 hEq)
  · exact (hAg .s2).1.trans (congrArg SubLCal8.s2 hEq)
  · exact (hAg .s3).1.trans (congrArg SubLCal8.s3 hEq)
  · exact (hAg .s4).1.trans (congrArg SubLCal8.s4 hEq)
  · exact (hAg .s5).1.trans (congrArg SubLCal8.s5 hEq)
  · exact (hAg .s6).1.trans (congrArg SubLCal8.s6 hEq)
  · exact (hAg .s7).1.trans (congrArg SubLCal8.s7 hEq)

private theorem subtle_black_box_v2 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase val ra : BitVec 32) (bs : Nat → UInt8)
    (hPc : st.mach.pc = pc64 0x6000_df28#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = val) (hValLt : val.toNat < 256)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.byte spBase 16 bs).Valid)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte spBase 16 bs).asSep ⋆ frame) :
    ∃ (st' : MmioState 32) (bs' : Nat → UInt8),
      Boot0Steps env 5 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧ st'.mach.data.regs.get .a0 = val ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (CryptoRegionV2.byte spBase 16 bs').Valid ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte spBase 16 bs').asSep ⋆ frame) := by
  let m0 : CryptoMemV2 := ⟨.byte spBase 16 bs, .empty, .empty, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 spBase 16#32), (.a0, .val val), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
  let bs' : Nat → UInt8 := fun j => if j == 15 then UInt8.ofBitVec (val.setWidth 8) else bs j
  let sum (s : CryptoSymStateV2) :=
    (s.pc, (s.regs.get .a0).eval, (s.regs.get .ra).eval, getCal8 s.regs, s.mem)
  let exp :=
    (0x6000_df34#32, (UInt8.ofBitVec (val.setWidth 8)).toBitVec.zeroExtend 32, ra,
     { rfCal8 st.mach.data.regs with sp := spBase + 16#32 },
     CryptoMemV2.mk (.byte spBase 16 bs') .empty .empty .empty .empty .empty)
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr_bb_s1 chk_bb_s1 ⟨0x6000_df28#32, r0, m0⟩ frame st sum exp
      ⟨hPc, hAg0, cryptoMemV2_mk1_matches hV0 hMem⟩ rfl
  have hValEq : (UInt8.ofBitVec (val.setWidth 8)).toBitVec.zeroExtend 32 = val := by
    apply BitVec.eq_of_toNat_eq
    change ((val.setWidth 8).setWidth 32).toNat = val.toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hValLt,
        Nat.mod_eq_of_lt val.isLt]
  obtain ⟨st2, hRet, hL2, hPc2, hRegs2, hDmem2⟩ := boot0Step_ret env
    (hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk)))
    ((hAg1 .ra).1.trans (congrArg (fun x => x.2.2.1) hCk)) hRaAl boot0_bb_ret_s1
  have hMemEq : cs1.mem = CryptoMemV2.mk (.byte spBase 16 bs') .empty .empty .empty .empty .empty :=
    congrArg (fun x => x.2.2.2.2) hCk
  rw [hMemEq] at hMem1
  obtain ⟨hV', hSep'⟩ := cryptoMemV2_mk1_unmatch hMem1
  have hCalEq : getCal8 cs1.regs = rfCal8 st.mach.data.regs := by
    have hE : getCal8 cs1.regs = { rfCal8 st.mach.data.regs with sp := spBase + 16#32 } :=
      congrArg (fun x => x.2.2.2.1) hCk
    rw [hE]; dsimp only [rfCal8]; congr 1; exact hSp.symm
  have hCal1 := cal8_eq_regs hAg1 hCalEq
  refine ⟨st2, bs', hB1.trans (step1 hRet), hL2.trans hL1, hPc2,
    by rw [hRegs2]; exact (hCal1 .sp (by simp)).trans hSp,
    by rw [hRegs2]; exact ((hAg1 .a0).1.trans (congrArg (fun x => x.2.1) hCk)).trans hValEq,
    fun r hr => by rw [hRegs2]; exact hCal1 r (by simp at hr ⊢; right; exact hr),
    hV', by rw [hDmem2]; exact hSep'⟩

private theorem memset36_step (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (dst ra : BitVec 32) (w : Nat → BitVec 32) (k : Nat)
    (hk : k < 9) (hFit : dst.toNat + 36 < 2 ^ 32) (hV : (CryptoRegionV2.word dst 9 w).Valid)
    (hPc : st.mach.pc = pc64 0x6001_3e3e#32)
    (hA2 : st.mach.data.regs.get .a2 = 36#32) (hA3 : st.mach.data.regs.get .a3 = dst + 36#32)
    (hA4 : st.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * k))
    (hA5 : st.mach.data.regs.get .a5 = 0#32) (hRa : st.mach.data.regs.get .ra = ra)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word dst 9 w).asSep ⋆ frame) :
    let w' : Nat → BitVec 32 := fun j => if j == k then 0#32 else w j
    let nextPc : BitVec 32 := if k + 1 < 9 then 0x6001_3e3e#32 else 0x6001_3e46#32
    ∃ st', Boot0Steps env 3 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs.get .a2 = 36#32 ∧ st'.mach.data.regs.get .a3 = dst + 36#32 ∧
      st'.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * (k + 1)) ∧
      st'.mach.data.regs.get .a5 = 0#32 ∧ st'.mach.data.regs.get .ra = ra ∧
      (∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word dst 9 w').asSep ⋆ frame) := by
  intro w' nextPc
  let m0 : CryptoMemV2 := ⟨.word dst 9 w, .empty, .empty, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.a4, .ptr 0 dst (BitVec.ofNat 32 (4 * k))), (.a5, .val 0#32)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hA4, rfl⟩
    · exact ⟨by simp, hA5, trivial⟩
  have hRun :
      (cryptoSymTraceV2 tr_ms36_wl ⟨0x6001_3e3e#32, r0, m0⟩).map
        (fun s => (s.pc, (s.regs.get .a4).eval, (s.regs.get .a2).eval, (s.regs.get .a3).eval,
                   (s.regs.get .a5).eval, (s.regs.get .ra).eval, getCal8 s.regs, s.mem)) =
        some (0x6001_3e42#32, dst + (BitVec.ofNat 32 (4 * k) + 4#32),
              st.mach.data.regs.X12, st.mach.data.regs.X13, 0#32, st.mach.data.regs.X1,
              rfCal8 st.mach.data.regs,
              CryptoMemV2.mk (.word dst 9 w') .empty .empty .empty .empty .empty) := by
    dsimp only [r0, m0, w']; match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr_ms36_wl chk_ms36_wl ⟨0x6001_3e3e#32, r0, m0⟩ frame st _ _
      ⟨hPc, hAg0, cryptoMemV2_mk1_matches hV hMem⟩ hRun
  have hPc1Eq : st1.mach.pc = pc64 0x6001_3e42#32 :=
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk))
  have hA4_1 : st1.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * (k + 1)) := by
    have h1 := (hAg1 .a4).1.trans (congrArg (fun x => x.2.1) hCk)
    rw [h1]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hA3_1 : st1.mach.data.regs.get .a3 = dst + 36#32 :=
    ((hAg1 .a3).1.trans (congrArg (fun x => x.2.2.2.1) hCk)).trans hA3
  obtain ⟨st2, hBr, hL2, hPc2, hRegs2, hDmem2⟩ :=
    boot0Step_bltu env hPc1Eq dec_ms36_4 (by decide)
  have hPc2Eq : st2.mach.pc = pc64 nextPc := by
    rw [hPc2, hA4_1, hA3_1]; dsimp only [nextPc]
    by_cases hlt : k + 1 < 9
    · rw [ite_eq_left hlt, bv32_ult_add4 hlt hFit]; rfl
    · have hk8 : k + 1 = 9 := by omega
      rw [ite_eq_right hlt, hk8, show BitVec.ofNat 32 (4 * 9) = 36#32 from rfl,
          bv32_ult_self_false]; rfl
  have hCal1 := cal8_eq_regs hAg1 (congrArg (fun x => x.2.2.2.2.2.2.1) hCk)
  have hMemEq : cs1.mem = CryptoMemV2.mk (.word dst 9 w') .empty .empty .empty .empty .empty :=
    congrArg (fun x => x.2.2.2.2.2.2.2) hCk
  rw [hMemEq] at hMem1
  refine ⟨st2, hB1.trans (step1 hBr), hL2.trans hL1, hPc2Eq,
    by rw [hRegs2]; exact ((hAg1 .a2).1.trans (congrArg (fun x => x.2.2.1) hCk)).trans hA2,
    by rw [hRegs2]; exact hA3_1,
    by rw [hRegs2]; exact hA4_1,
    by rw [hRegs2]; exact (hAg1 .a5).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk),
    by rw [hRegs2]; exact ((hAg1 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk)).trans hRa,
    fun r hr => by rw [hRegs2]; exact hCal1 r hr,
    by rw [hDmem2]; exact (cryptoMemV2_mk1_unmatch hMem1).2⟩

private theorem memset36_zero (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (dst ra : BitVec 32) (w : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 0x6001_3dfc#32)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = 0#32)
    (hA2 : st.mach.data.regs.get .a2 = 36#32) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hV : (CryptoRegionV2.word dst 9 w).Valid) (hFit : dst.toNat + 36 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word dst 9 w).asSep ⋆ frame) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      (∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word dst 9 (fun _ => 0#32)).asSep ⋆ frame) := by
  let m0 : CryptoMemV2 := ⟨.word dst 9 w, .empty, .empty, .empty, .empty, .empty⟩
  have hM0 : m0.Matches frame st.mach.data.dmem := cryptoMemV2_mk1_matches hV hMem
  let r1 := mkCryptoRegsV2 st.mach.data.regs [(.a2, .val 36#32)]
  have hAg1 : r1.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp; exact ⟨by simp, hA2, trivial⟩
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hA1', hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_ms36_p1 chk_ms36_p1 ⟨0x6001_3dfc#32, r1, m0⟩ frame st
      (fun s => (s.pc, (s.regs.get .a2).eval, (s.regs.get .a3).eval, (s.regs.get .a0).eval,
                 (s.regs.get .a1).eval, (s.regs.get .ra).eval, getCal8 s.regs, s.mem))
      (0x6001_3dfe#32, 36#32, 16#32, st.mach.data.regs.X10, st.mach.data.regs.X11,
       st.mach.data.regs.X1, rfCal8 st.mach.data.regs, m0) ⟨hPc, hAg1, hM0⟩ rfl
  have hPc1Eq : st1.mach.pc = pc64 0x6001_3dfe#32 :=
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1))
  obtain ⟨st2, hBr1, hL2, hPc2, hR2, hD2⟩ := boot0Step_bltu env hPc1Eq dec_ms36_1 (by decide)
  have hPc2Eq : st2.mach.pc = pc64 0x6001_3e02#32 := by
    rw [hPc2, (hA1' .a2).1.trans (congrArg (fun x => x.2.1) hCk1),
        (hA1' .a3).1.trans (congrArg (fun x => x.2.2.1) hCk1)]; rfl
  have hM1Eq : cs1.mem = m0 := congrArg (fun x => x.2.2.2.2.2.2.2) hCk1
  have hM2 : m0.Matches frame st2.mach.data.dmem := by rw [hD2, ← hM1Eq]; exact hM1
  have hSt2A0 : st2.mach.data.regs.get .a0 = dst := by
    rw [hR2]; exact ((hA1' .a0).1.trans (congrArg (fun x => x.2.2.2.1) hCk1)).trans hA0
  have hSt2A1 : st2.mach.data.regs.get .a1 = 0#32 := by
    rw [hR2]; exact ((hA1' .a1).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk1)).trans hA1
  have hSt2A2 : st2.mach.data.regs.get .a2 = 36#32 := by
    rw [hR2]; exact (hA1' .a2).1.trans (congrArg (fun x => x.2.1) hCk1)
  have hSt2Ra : st2.mach.data.regs.get .ra = ra := by
    rw [hR2]; exact ((hA1' .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk1)).trans hRa
  have hSt2Cal : ∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
      st2.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
    rw [hR2]; exact cal8_eq_regs hA1' (congrArg (fun x => x.2.2.2.2.2.2.1) hCk1) r hr
  let r2 := mkCryptoRegsV2 st2.mach.data.regs [(.a0, .val dst)]
  have hAg2 : r2.agrees m0 st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp; exact ⟨by simp, hSt2A0, trivial⟩
  obtain ⟨cs2, st3, hB3, hL3, ⟨hPc3, hA3', hM3⟩, hCk2⟩ :=
    cryptoSymTraceV2_checkpoint env tr_ms36_p2 chk_ms36_p2 ⟨0x6001_3e02#32, r2, m0⟩ frame st2
      (fun s => (s.pc, (s.regs.get .a0).eval, (s.regs.get .a4).eval, (s.regs.get .a6).eval,
                 (s.regs.get .a1).eval, (s.regs.get .a2).eval, (s.regs.get .ra).eval,
                 getCal8 s.regs, s.mem))
      (0x6001_3e0e#32, dst, dst + ((0#32 - dst) &&& 3#32), (0#32 - dst) &&& 3#32,
       st2.mach.data.regs.X11, st2.mach.data.regs.X12, st2.mach.data.regs.X1,
       rfCal8 st2.mach.data.regs, m0) ⟨hPc2Eq, hAg2, hM2⟩ rfl
  have hA6_3 : st3.mach.data.regs.get .a6 = 0#32 :=
    ((hA3' .a6).1.trans (congrArg (fun x => x.2.2.2.1) hCk2)).trans (neg_and3_eq_zero hV.1)
  have hA4_3 : st3.mach.data.regs.get .a4 = dst := by
    rw [(hA3' .a4).1.trans (congrArg (fun x => x.2.2.1) hCk2),
        neg_and3_eq_zero hV.1, BitVec.add_zero]
  have hPc3Eq : st3.mach.pc = pc64 0x6001_3e0e#32 :=
    hPc3.trans (congrArg pc64 (congrArg Prod.fst hCk2))
  obtain ⟨st4, hBr2, hL4, hPc4, hR4, hD4⟩ := boot0Step_bgeu env hPc3Eq dec_ms36_2 (by decide)
  have hPc4Eq : st4.mach.pc = pc64 0x6001_3e20#32 := by
    rw [hPc4, (hA3' .a0).1.trans (congrArg (fun x => x.2.1) hCk2), hA4_3, bv32_ult_self_false]; rfl
  have hM3Eq : cs2.mem = m0 := congrArg (fun x => x.2.2.2.2.2.2.2.2) hCk2
  have hM4 : m0.Matches frame st4.mach.data.dmem := by rw [hD4, ← hM3Eq]; exact hM3
  have hSt4A1 : st4.mach.data.regs.get .a1 = 0#32 := by
    rw [hR4]; exact ((hA3' .a1).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk2)).trans hSt2A1
  have hSt4A2 : st4.mach.data.regs.get .a2 = 36#32 := by
    rw [hR4]; exact ((hA3' .a2).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk2)).trans hSt2A2
  have hSt4Ra : st4.mach.data.regs.get .ra = ra := by
    rw [hR4]; exact ((hA3' .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk2)).trans hSt2Ra
  have hSt4Cal : ∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
      st4.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
    rw [← hSt2Cal r hr, hR4]
    exact cal8_eq_regs hA3' (congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk2) r hr
  let r4 := mkCryptoRegsV2 st4.mach.data.regs [(.a2, .val 36#32), (.a4, .val dst), (.a6, .val 0#32)]
  have hAg4 : r4.agrees m0 st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, hSt4A2, trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact hA4_3, trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact hA6_3, trivial⟩
  obtain ⟨cs3, st5, hB5, hL5, ⟨hPc5, hA5', hM5⟩, hCk3⟩ :=
    cryptoSymTraceV2_checkpoint env tr_ms36_p3 chk_ms36_p3 ⟨0x6001_3e20#32, r4, m0⟩ frame st4
      (fun s => (s.pc, (s.regs.get .a2).eval, (s.regs.get .a3).eval, (s.regs.get .a4).eval,
                 (s.regs.get .a1).eval, (s.regs.get .ra).eval, getCal8 s.regs, s.mem))
      (0x6001_3e2a#32, 36#32, 36#32 + dst, dst, st4.mach.data.regs.X11, st4.mach.data.regs.X1,
       rfCal8 st4.mach.data.regs, m0) ⟨hPc4Eq, hAg4, hM4⟩ rfl
  have hA3_5 : st5.mach.data.regs.get .a3 = dst + 36#32 :=
    ((hA5' .a3).1.trans (congrArg (fun x => x.2.2.1) hCk3)).trans (BitVec.add_comm 36#32 dst)
  have hA4_5 : st5.mach.data.regs.get .a4 = dst :=
    (hA5' .a4).1.trans (congrArg (fun x => x.2.2.2.1) hCk3)
  have hPc5Eq : st5.mach.pc = pc64 0x6001_3e2a#32 :=
    hPc5.trans (congrArg pc64 (congrArg Prod.fst hCk3))
  obtain ⟨st6, hBr3, hL6, hPc6, hR6, hD6⟩ := boot0Step_bgeu env hPc5Eq dec_ms36_3 (by decide)
  have hPc6Eq : st6.mach.pc = pc64 0x6001_3e2e#32 := by
    rw [hPc6, hA4_5, hA3_5]
    have hu := bv32_ult_add4 (base := dst) (k := 0) (by decide) hFit
    simp only [Nat.mul_zero, BitVec.add_zero] at hu
    rw [hu]; rfl
  have hM5Eq : cs3.mem = m0 := congrArg (fun x => x.2.2.2.2.2.2.2) hCk3
  have hM6 : m0.Matches frame st6.mach.data.dmem := by rw [hD6, ← hM5Eq]; exact hM5
  let r6 := mkCryptoRegsV2 st6.mach.data.regs [(.a1, .val 0#32)]
  have hAg6 : r6.agrees m0 st6.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp
    exact ⟨by simp,
      (by rw [hR6]; exact ((hA5' .a1).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk3)).trans hSt4A1),
      trivial⟩
  obtain ⟨cs4, st7, hB7, hL7, ⟨hPc7, hA7', hM7⟩, hCk4⟩ :=
    cryptoSymTraceV2_checkpoint env tr_ms36_p4 chk_ms36_p4 ⟨0x6001_3e2e#32, r6, m0⟩ frame st6
      (fun s => (s.pc, (s.regs.get .a5).eval, (s.regs.get .a2).eval, (s.regs.get .a3).eval,
                 (s.regs.get .a4).eval, (s.regs.get .ra).eval, getCal8 s.regs, s.mem))
      (0x6001_3e3e#32, 0#32, st6.mach.data.regs.X12, st6.mach.data.regs.X13,
       st6.mach.data.regs.X14, st6.mach.data.regs.X1, rfCal8 st6.mach.data.regs, m0)
      ⟨hPc6Eq, hAg6, hM6⟩ rfl
  have hSt7Cal : ∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
      st7.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
    rw [← hSt4Cal r hr]
    exact (cal8_eq_regs hA7' (congrArg (fun x => x.2.2.2.2.2.2.1) hCk4) r hr).trans
      (by rw [hR6]; exact cal8_eq_regs hA5' (congrArg (fun x => x.2.2.2.2.2.2.1) hCk3) r hr)
  have hSt7Mem : st7.mach.data.dmem =⋆ (CryptoRegionV2.word dst 9 w).asSep ⋆ frame := by
    have he : cs4.mem = m0 := congrArg (fun x => x.2.2.2.2.2.2.2) hCk4
    rw [he] at hM7; exact (cryptoMemV2_mk1_unmatch hM7).2
  have hSt7A2 : st7.mach.data.regs.get .a2 = 36#32 :=
    ((hA7' .a2).1.trans (congrArg (fun x => x.2.2.1) hCk4)).trans
      (by change st6.mach.data.regs.get .a2 = _
          rw [hR6]; exact (hA5' .a2).1.trans (congrArg (fun x => x.2.1) hCk3))
  have hSt7A3 : st7.mach.data.regs.get .a3 = dst + 36#32 :=
    ((hA7' .a3).1.trans (congrArg (fun x => x.2.2.2.1) hCk4)).trans
      (by change st6.mach.data.regs.get .a3 = _; rw [hR6]; exact hA3_5)
  have hSt7A4 : st7.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * 0) :=
    ((hA7' .a4).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk4)).trans
      (by change st6.mach.data.regs.get .a4 = _
          rw [hR6, hA4_5, Nat.mul_zero, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero])
  have hSt7A5 : st7.mach.data.regs.get .a5 = 0#32 :=
    (hA7' .a5).1.trans (congrArg (fun x => x.2.1) hCk4)
  have hSt7Ra : st7.mach.data.regs.get .ra = ra :=
    ((hA7' .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk4)).trans
      (by change st6.mach.data.regs.get .ra = _
          rw [hR6]
          exact ((hA5' .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk3)).trans hSt4Ra)
  have hSt7Pc : st7.mach.pc = pc64 0x6001_3e3e#32 :=
    hPc7.trans (congrArg pc64 (congrArg Prod.fst hCk4))
  have hLoop : ∀ (n : Nat), n ≤ 9 →
      ∃ u, Boot0Steps env (3 * n) st7 u ∧ u.mmioLog = st7.mmioLog ∧
        u.mach.pc = pc64 (if n < 9 then 0x6001_3e3e#32 else 0x6001_3e46#32) ∧
        u.mach.data.regs.get .a2 = 36#32 ∧ u.mach.data.regs.get .a3 = dst + 36#32 ∧
        u.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 (4 * n) ∧
        u.mach.data.regs.get .a5 = 0#32 ∧ u.mach.data.regs.get .ra = ra ∧
        (∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
          u.mach.data.regs.get r = st7.mach.data.regs.get r) ∧
        (u.mach.data.dmem =⋆
          (CryptoRegionV2.word dst 9 (fun j => if j < n then 0#32 else w j)).asSep ⋆ frame) := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨st7, .refl (cfg := bao1xCfg) st7, rfl, hSt7Pc, hSt7A2, hSt7A3, hSt7A4,
        hSt7A5, hSt7Ra, fun _ _ => rfl, ?_⟩
      simpa only [Nat.not_lt_zero, ↓reduceIte] using hSt7Mem
    | succ k ih =>
      intro hk
      obtain ⟨uk, hbk, hlk, hpk, ha2, ha3, ha4, ha5, hra, hcal, hmk⟩ := ih (by omega)
      have hlt : k < 9 := by omega
      rw [ite_eq_left hlt] at hpk
      obtain ⟨uk1, hst, hls, hp1, ha2', ha3', ha4', ha5', hra', hcal', hmk'⟩ :=
        memset36_step env uk frame dst ra (fun j => if j < k then 0#32 else w j) k hlt
          hFit hV hpk ha2 ha3 ha4 ha5 hra hmk
      rw [wordRegionV2_update_lt dst 9 k (fun _ => 0#32) w] at hmk'
      exact ⟨uk1, hbk.trans hst, hls.trans hlk, hp1, ha2', ha3', ha4', ha5', hra',
        fun r hr => (hcal' r hr).trans (hcal r hr), hmk'⟩
  obtain ⟨u9, huAll, luAll, p9, a2_9, a3_9, _, _, ra9, calAll, m9⟩ := hLoop 9 (by decide)
  rw [ite_eq_right (by decide : ¬(9 < 9))] at p9
  have hZeroMem : u9.mach.data.dmem =⋆
      (CryptoRegionV2.word dst 9 (fun _ => 0#32)).asSep ⋆ frame := by
    rw [wordRegionV2_congr_s1 dst 9 _ (fun _ => 0#32)] at m9
    · exact m9
    · intro i hi; simp [hi]
  let mZ : CryptoMemV2 := ⟨.word dst 9 (fun _ => 0#32), .empty, .empty, .empty, .empty, .empty⟩
  let rE := mkCryptoRegsV2 u9.mach.data.regs
    [(.a2, .val 36#32), (.a3, .val (dst + 36#32)), (.ra, .val ra)]
  have hAgE : rE.agrees mZ u9.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp, a2_9, trivial⟩
    · exact ⟨by simp, a3_9, trivial⟩
    · exact ⟨by simp, ra9, trivial⟩
  obtain ⟨csE, stE, hBE, hLE, ⟨hPcE, hAgE', hMemE⟩, hCkE⟩ :=
    cryptoSymTraceV2_checkpoint env tr_ms36_ep chk_ms36_ep ⟨0x6001_3e46#32, rE, mZ⟩ frame u9
      (fun s => (s.pc, (s.regs.get .a3).eval, (s.regs.get .a4).eval, (s.regs.get .ra).eval,
                 getCal8 s.regs, s.mem))
      (0x6001_3e4c#32, dst + 36#32, (dst + 36#32) + 0#32, ra, rfCal8 u9.mach.data.regs, mZ)
      ⟨p9, hAgE, cryptoMemV2_mk1_matches hV hZeroMem⟩ rfl
  have hPcEEq : stE.mach.pc = pc64 0x6001_3e4c#32 :=
    hPcE.trans (congrArg pc64 (congrArg Prod.fst hCkE))
  obtain ⟨stF, hBrF, hLF, hPcF, hRF, hDF⟩ := boot0Step_bgeu env hPcEEq dec_ms36_5 (by decide)
  have hPcFEq : stF.mach.pc = pc64 0x6001_3e5a#32 := by
    rw [hPcF, (hAgE' .a3).1.trans (congrArg (fun x => x.2.1) hCkE),
        (hAgE' .a4).1.trans (congrArg (fun x => x.2.2.1) hCkE), BitVec.add_zero,
        bv32_ult_self_false]; rfl
  have hRaF : stF.mach.data.regs.get .ra = ra := by
    rw [hRF]; exact (hAgE' .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCkE)
  obtain ⟨stG, hRetG, hLG, hPcG, hRG, hDG⟩ := boot0Step_ret env hPcFEq hRaF hRaAl dec_ms36_r
  have hMemG : stG.mach.data.dmem =⋆ (CryptoRegionV2.word dst 9 (fun _ => 0#32)).asSep ⋆ frame := by
    rw [hDG, hDF]
    have he : csE.mem = mZ := congrArg (fun x => x.2.2.2.2.2) hCkE
    rw [he] at hMemE; exact (cryptoMemV2_mk1_unmatch hMemE).2
  refine ⟨_, stG,
    (((((((hB1.trans (step1 hBr1)).trans hB3).trans (step1 hBr2)).trans hB5).trans
      (step1 hBr3)).trans hB7).trans huAll).trans (hBE.trans ((step1 hBrF).trans (step1 hRetG))),
    by rw [hLG, hLF, hLE, luAll, hL7, hL6, hL5, hL4, hL3, hL2, hL1],
    hPcG, ?_, hMemG⟩
  intro r hr
  have hU9 : u9.mach.data.regs.get r = st.mach.data.regs.get r :=
    (calAll r hr).trans (hSt7Cal r hr)
  rw [← hU9, hRG, hRF]
  exact cal8_eq_regs hAgE' (congrArg (fun x => x.2.2.2.2.1) hCkE) r hr

private theorem memcpy36_step (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spB dst src ra : BitVec 32)
    (sw dstW srcW : Nat → BitVec 32) (k : Nat) (hk : k < 9)
    (hFit : dst.toNat + 36 < 2 ^ 32)
    (hV0 : (CryptoRegionV2.word spB 4 sw).Valid) (hV1 : (CryptoRegionV2.word dst 9 dstW).Valid)
    (hV2 : (CryptoRegionV2.word src 9 srcW).Valid)
    (hPc : st.mach.pc = pc64 0x6001_3eb4#32)
    (hSp : st.mach.data.regs.get .sp = spB) (hRa : st.mach.data.regs.get .ra = ra)
    (hS0 : st.mach.data.regs.get .s0 = src)
    (hA2 : st.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * k))
    (hA3 : st.mach.data.regs.get .a3 = dst + 36#32)
    (hA4 : st.mach.data.regs.get .a4 = 36#32) (hA7 : st.mach.data.regs.get .a7 = 36#32)
    (hT6 : st.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * k))
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spB 4 sw).asSep ⋆ (CryptoRegionV2.word dst 9 dstW).asSep ⋆
      (CryptoRegionV2.word src 9 srcW).asSep ⋆ frame) :
    let dstW' : Nat → BitVec 32 := fun j => if j == k then srcW k else dstW j
    let nextPc : BitVec 32 := if k + 1 < 9 then 0x6001_3eb4#32 else 0x6001_3ec2#32
    ∃ st', Boot0Steps env 5 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs.get .sp = spB ∧ st'.mach.data.regs.get .ra = ra ∧
      st'.mach.data.regs.get .s0 = src ∧
      st'.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * (k + 1)) ∧
      st'.mach.data.regs.get .a3 = dst + 36#32 ∧ st'.mach.data.regs.get .a4 = 36#32 ∧
      st'.mach.data.regs.get .a7 = 36#32 ∧
      st'.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (k + 1)) ∧
      (∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spB 4 sw).asSep ⋆ (CryptoRegionV2.word dst 9 dstW').asSep ⋆
        (CryptoRegionV2.word src 9 srcW).asSep ⋆ frame) := by
  intro dstW' nextPc
  let m0 : CryptoMemV2 :=
    ⟨.word spB 4 sw, .word dst 9 dstW, .word src 9 srcW, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.t6, .ptr 1 dst (BitVec.ofNat 32 (4 * k))), (.a2, .ptr 2 src (BitVec.ofNat 32 (4 * k)))]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, hT6, rfl⟩
    · exact ⟨by simp, hA2, rfl⟩
  have hRun :
      (cryptoSymTraceV2 tr_mc36_wl ⟨0x6001_3eb4#32, r0, m0⟩).map
        (fun s => (s.pc, (s.regs.get .t6).eval, (s.regs.get .a2).eval, (s.regs.get .a3).eval,
                   (s.regs.get .a4).eval, (s.regs.get .a7).eval, (s.regs.get .ra).eval,
                   getCal8 s.regs, s.mem)) =
        some (0x6001_3ebe#32, dst + (BitVec.ofNat 32 (4 * k) + 4#32),
              src + (BitVec.ofNat 32 (4 * k) + 4#32), st.mach.data.regs.X13,
              st.mach.data.regs.X14, st.mach.data.regs.X17, st.mach.data.regs.X1,
              rfCal8 st.mach.data.regs,
              CryptoMemV2.mk (.word spB 4 sw) (.word dst 9 dstW')
                (.word src 9 srcW) .empty .empty .empty) := by
    dsimp only [r0, m0, dstW']; match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr_mc36_wl chk_mc36_wl ⟨0x6001_3eb4#32, r0, m0⟩ frame st _ _
      ⟨hPc, hAg0, cryptoMemV2_mk3_matches hV0 hV1 hV2 hMem⟩ hRun
  have h4k1 : BitVec.ofNat 32 (4 * k) + 4#32 = BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hT6_1 : st1.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (k + 1)) := by
    rw [(hAg1 .t6).1.trans (congrArg (fun x => x.2.1) hCk), h4k1]
  have hA2_1 : st1.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * (k + 1)) := by
    rw [(hAg1 .a2).1.trans (congrArg (fun x => x.2.2.1) hCk), h4k1]
  have hA3_1 : st1.mach.data.regs.get .a3 = dst + 36#32 :=
    ((hAg1 .a3).1.trans (congrArg (fun x => x.2.2.2.1) hCk)).trans hA3
  have hPc1Eq : st1.mach.pc = pc64 0x6001_3ebe#32 :=
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk))
  obtain ⟨st2, hBr, hL2, hPc2, hR2, hD2⟩ := boot0Step_bltu env hPc1Eq dec_mc36_5 (by decide)
  have hPc2Eq : st2.mach.pc = pc64 nextPc := by
    rw [hPc2, hT6_1, hA3_1]; dsimp only [nextPc]
    by_cases hlt : k + 1 < 9
    · rw [ite_eq_left hlt, bv32_ult_add4 hlt hFit]; rfl
    · have hk8 : k + 1 = 9 := by omega
      rw [ite_eq_right hlt, hk8, show BitVec.ofNat 32 (4 * 9) = 36#32 from rfl,
          bv32_ult_self_false]; rfl
  have hCal1 := cal8_eq_regs hAg1 (congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk)
  have hMemEq : cs1.mem = CryptoMemV2.mk (.word spB 4 sw) (.word dst 9 dstW')
      (.word src 9 srcW) .empty .empty .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2) hCk
  rw [hMemEq] at hMem1
  refine ⟨st2, hB1.trans (step1 hBr), hL2.trans hL1, hPc2Eq,
    by rw [hR2]; exact (hCal1 .sp (by simp)).trans hSp,
    by rw [hR2]; exact ((hAg1 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk)).trans hRa,
    by rw [hR2]; exact (hCal1 .s0 (by simp)).trans hS0,
    by rw [hR2]; exact hA2_1, by rw [hR2]; exact hA3_1,
    by rw [hR2]; exact ((hAg1 .a4).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk)).trans hA4,
    by rw [hR2]; exact ((hAg1 .a7).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk)).trans hA7,
    by rw [hR2]; exact hT6_1,
    fun r hr => by rw [hR2]; exact hCal1 r hr,
    by rw [hD2]; exact (cryptoMemV2_mk3_unmatch hMem1).2.2.2⟩

private theorem memcpy36_aligned (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spB dst src ra : BitVec 32) (sw dstW srcW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 0x6001_3df4#32)
    (hSp : st.mach.data.regs.get .sp = spB + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = src)
    (hA2 : st.mach.data.regs.get .a2 = 36#32) (hRa : st.mach.data.regs.get .ra = ra)
    (hRaAl : ra.toNat % 2 = 0)
    (hV0 : (CryptoRegionV2.word spB 4 sw).Valid) (hV1 : (CryptoRegionV2.word dst 9 dstW).Valid)
    (hV2 : (CryptoRegionV2.word src 9 srcW).Valid) (hFit : dst.toNat + 36 < 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spB 4 sw).asSep ⋆ (CryptoRegionV2.word dst 9 dstW).asSep ⋆
      (CryptoRegionV2.word src 9 srcW).asSep ⋆ frame) :
    ∃ k st' sw', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      (∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spB 4 sw').asSep ⋆ (CryptoRegionV2.word dst 9 srcW).asSep ⋆
        (CryptoRegionV2.word src 9 srcW).asSep ⋆ frame) := by
  let m0 : CryptoMemV2 :=
    ⟨.word spB 4 sw, .word dst 9 dstW, .word src 9 srcW, .empty, .empty, .empty⟩
  let sw1 : Nat → BitVec 32 := fun j => if j == 3 then st.mach.data.regs.X8 else sw j
  let m1 : CryptoMemV2 :=
    ⟨.word spB 4 sw1, .word dst 9 dstW, .word src 9 srcW, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 spB 16#32), (.a0, .val dst), (.a1, .val src), (.a2, .val 36#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, trivial⟩
    · exact ⟨by simp, hA2, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
  -- p1 ++ p2 -> 0x60013e6e
  have hChk12 : boot0CheckTrace (tr_mc36_p1 ++ tr_mc36_p2) := by decide
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hM1⟩, hCk1⟩ :=
    cryptoSymTraceV2_checkpoint env (tr_mc36_p1 ++ tr_mc36_p2) hChk12
      ⟨0x6001_3df4#32, r0, m0⟩ frame st
      (fun s => (s.pc, (s.regs.get .sp).eval, (s.regs.get .a0).eval, (s.regs.get .a1).eval,
                 (s.regs.get .a2).eval, (s.regs.get .a3).eval, (s.regs.get .ra).eval,
                 getCal8 s.regs, s.mem))
      (0x6001_3e6e#32, spB + 0#32, dst, src, 36#32, 16#32, ra,
       { rfCal8 st.mach.data.regs with sp := spB + 0#32 }, m1)
      ⟨hPc, hAg0, cryptoMemV2_mk3_matches hV0 hV1 hV2 hMem⟩ rfl
  have hPc1Eq : st1.mach.pc = pc64 0x6001_3e6e#32 :=
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk1))
  obtain ⟨st2, hBr1, hL2, hPc2, hR2, hD2⟩ := boot0Step_bltu env hPc1Eq dec_mc36_1 (by decide)
  have hPc2Eq : st2.mach.pc = pc64 0x6001_3e72#32 := by
    rw [hPc2, (hAg1 .a2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk1),
        (hAg1 .a3).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk1)]; rfl
  have hM1Eq : cs1.mem = m1 := congrArg (fun x => x.2.2.2.2.2.2.2.2) hCk1
  have hM2 : m1.Matches frame st2.mach.data.dmem := by rw [hD2, ← hM1Eq]; exact hM1
  -- p3 -> 0x60013e7e + BGEU taken -> 0x60013e98
  let r2 := mkCryptoRegsV2 st2.mach.data.regs [(.a0, .val dst)]
  have hAg2 : r2.agrees m1 st2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp
    exact ⟨by simp,
      by rw [hR2]; exact (hAg1 .a0).1.trans (congrArg (fun x => x.2.2.1) hCk1), trivial⟩
  obtain ⟨cs2, st3, hB3, hL3, ⟨hPc3, hAg3, hM3⟩, hCk2⟩ :=
    cryptoSymTraceV2_checkpoint env tr_mc36_p3 chk_mc36_p3 ⟨0x6001_3e72#32, r2, m1⟩ frame st2
      (fun s => (s.pc, (s.regs.get .a0).eval, (s.regs.get .t6).eval, (s.regs.get .a6).eval,
                 (s.regs.get .a1).eval, (s.regs.get .a2).eval, (s.regs.get .ra).eval,
                 getCal8 s.regs, s.mem))
      (0x6001_3e7e#32, dst, dst + ((0#32 - dst) &&& 3#32), (0#32 - dst) &&& 3#32,
       st2.mach.data.regs.X11, st2.mach.data.regs.X12, st2.mach.data.regs.X1,
       rfCal8 st2.mach.data.regs, m1) ⟨hPc2Eq, hAg2, hM2⟩ rfl
  have hA6_3 : st3.mach.data.regs.get .a6 = 0#32 :=
    ((hAg3 .a6).1.trans (congrArg (fun x => x.2.2.2.1) hCk2)).trans (neg_and3_eq_zero hV1.1)
  have hT6_3 : st3.mach.data.regs.get .t6 = dst := by
    rw [(hAg3 .t6).1.trans (congrArg (fun x => x.2.2.1) hCk2),
        neg_and3_eq_zero hV1.1, BitVec.add_zero]
  have hPc3Eq : st3.mach.pc = pc64 0x6001_3e7e#32 :=
    hPc3.trans (congrArg pc64 (congrArg Prod.fst hCk2))
  obtain ⟨st4, hBr2, hL4, hPc4, hR4, hD4⟩ := boot0Step_bgeu env hPc3Eq dec_mc36_2 (by decide)
  have hPc4Eq : st4.mach.pc = pc64 0x6001_3e98#32 := by
    rw [hPc4, (hAg3 .a0).1.trans (congrArg (fun x => x.2.1) hCk2), hT6_3, bv32_ult_self_false]; rfl
  have hM3Eq : cs2.mem = m1 := congrArg (fun x => x.2.2.2.2.2.2.2.2) hCk2
  have hM4 : m1.Matches frame st4.mach.data.dmem := by rw [hD4, ← hM3Eq]; exact hM3
  -- p4 -> 0x60013eac + BNE(not taken) + BGEU(not taken) + p5 -> 0x60013eb4
  let r4 := mkCryptoRegsV2 st4.mach.data.regs
    [(.a1, .val src), (.a2, .val 36#32), (.a6, .val 0#32), (.t6, .val dst)]
  have hAg4 : r4.agrees m1 st4.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, (by
        rw [hR4]
        refine ((hAg3 .a1).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk2)).trans ?_
        change st2.mach.data.regs.get .a1 = src
        rw [hR2]; exact (hAg1 .a1).1.trans (congrArg (fun x => x.2.2.2.1) hCk1)), trivial⟩
    · exact ⟨by simp, (by
        rw [hR4]
        refine ((hAg3 .a2).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk2)).trans ?_
        change st2.mach.data.regs.get .a2 = 36#32
        rw [hR2]; exact (hAg1 .a2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk1)), trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact hA6_3, trivial⟩
    · exact ⟨by simp, by rw [hR4]; exact hT6_3, trivial⟩
  obtain ⟨cs3, st5, hB5, hL5, ⟨hPc5, hAg5, hM5⟩, hCk3⟩ :=
    cryptoSymTraceV2_checkpoint env tr_mc36_p4 chk_mc36_p4 ⟨0x6001_3e98#32, r4, m1⟩ frame st4
      (fun s => (s.pc, (s.regs.get .s0).eval, (s.regs.get .a7).eval, (s.regs.get .a4).eval,
                 (s.regs.get .a2).eval, (s.regs.get .a3).eval, (s.regs.get .t6).eval,
                 (s.regs.get .ra).eval, getCal8 s.regs, s.mem))
      (0x6001_3eac#32, src + 0#32, 36#32, 36#32, (src + 0#32) &&& 3#32, dst + 36#32, dst,
       st4.mach.data.regs.X1, { rfCal8 st4.mach.data.regs with s0 := src + 0#32 }, m1)
      ⟨hPc4Eq, hAg4, hM4⟩ rfl
  have hPc5Eq : st5.mach.pc = pc64 0x6001_3eac#32 :=
    hPc5.trans (congrArg pc64 (congrArg Prod.fst hCk3))
  obtain ⟨st6, hBr3, hL6, hPc6, hR6, hD6⟩ := boot0Step_bne env hPc5Eq dec_mc36_3 (by decide)
  have hPc6Eq : st6.mach.pc = pc64 0x6001_3eae#32 := by
    have ha2 : st5.mach.data.regs.get .a2 = 0#32 := by
      rw [(hAg5 .a2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk3),
          BitVec.add_zero, and3_eq_zero hV2.1]
    have hx0 : st5.mach.data.regs.get .x0 = 0#32 := rfl
    rw [hPc6, ha2, hx0]; rfl
  obtain ⟨st7, hBr4, hL7, hPc7, hR7, hD7⟩ := boot0Step_bgeu env hPc6Eq dec_mc36_4 (by decide)
  have hPc7Eq : st7.mach.pc = pc64 0x6001_3eb2#32 := by
    rw [hPc7, hR6, (hAg5 .t6).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk3),
        (hAg5 .a3).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk3)]
    have hu := bv32_ult_add4 (base := dst) (k := 0) (by decide) hFit
    simp only [Nat.mul_zero, BitVec.add_zero] at hu
    rw [hu]; rfl
  have hM5Eq : cs3.mem = m1 := congrArg (fun x => x.2.2.2.2.2.2.2.2.2) hCk3
  have hM7 : m1.Matches frame st7.mach.data.dmem := by rw [hD7, hD6, ← hM5Eq]; exact hM5
  have hS0_7 : st7.mach.data.regs.get .s0 = src := by
    rw [hR7, hR6, (hAg5 .s0).1.trans (congrArg (fun x => x.2.1) hCk3), BitVec.add_zero]
  let r7 := mkCryptoRegsV2 st7.mach.data.regs [(.s0, .val src)]
  have hAg7 : r7.agrees m1 st7.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp; exact ⟨by simp, hS0_7, trivial⟩
  obtain ⟨cs4, st8, hB8, hL8, ⟨hPc8, hAg8, hM8⟩, hCk4⟩ :=
    cryptoSymTraceV2_checkpoint env tr_mc36_p5 chk_mc36_p5 ⟨0x6001_3eb2#32, r7, m1⟩ frame st7
      (fun s => (s.pc, (s.regs.get .a2).eval, (s.regs.get .a3).eval, (s.regs.get .a4).eval,
                 (s.regs.get .a7).eval, (s.regs.get .t6).eval, (s.regs.get .ra).eval,
                 getCal8 s.regs, s.mem))
      (0x6001_3eb4#32, 0#32 + src, st7.mach.data.regs.X13, st7.mach.data.regs.X14,
       st7.mach.data.regs.X17, st7.mach.data.regs.X31, st7.mach.data.regs.X1,
       { rfCal8 st7.mach.data.regs with s0 := src }, m1) ⟨hPc7Eq, hAg7, hM7⟩ rfl
  have hC1_1 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk1
  have hC2_1 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk2
  have hC3_1 := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk3
  have hC4_1 := congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk4
  have hSp8 : st8.mach.data.regs.get .sp = spB := by
    have e4 : st8.mach.data.regs.get .sp = st7.mach.data.regs.get .sp :=
      (hAg8 .sp).1.trans (congrArg SubLCal8.sp hC4_1)
    have e3 : st5.mach.data.regs.get .sp = st4.mach.data.regs.get .sp :=
      (hAg5 .sp).1.trans (congrArg SubLCal8.sp hC3_1)
    have e2 : st3.mach.data.regs.get .sp = st2.mach.data.regs.get .sp :=
      (hAg3 .sp).1.trans (congrArg SubLCal8.sp hC2_1)
    have e1 : st1.mach.data.regs.get .sp = spB + 0#32 :=
      (hAg1 .sp).1.trans (congrArg SubLCal8.sp hC1_1)
    rw [e4, hR7, hR6, e3, hR4, e2, hR2, e1, BitVec.add_zero]
  have hRa8 : st8.mach.data.regs.get .ra = ra := by
    have e4 : st8.mach.data.regs.get .ra = st7.mach.data.regs.get .ra :=
      (hAg8 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk4)
    have e3 : st5.mach.data.regs.get .ra = st4.mach.data.regs.get .ra :=
      (hAg5 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk3)
    have e2 : st3.mach.data.regs.get .ra = st2.mach.data.regs.get .ra :=
      (hAg3 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk2)
    have e1 : st1.mach.data.regs.get .ra = ra :=
      (hAg1 .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk1)
    rw [e4, hR7, hR6, e3, hR4, e2, hR2, e1]
  have hS0_8 : st8.mach.data.regs.get .s0 = src :=
    (hAg8 .s0).1.trans (congrArg SubLCal8.s0 hC4_1)
  have hA2_8 : st8.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * 0) := by
    rw [(hAg8 .a2).1.trans (congrArg (fun x => x.2.1) hCk4), BitVec.zero_add,
        Nat.mul_zero, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero]
  have hA3_8 : st8.mach.data.regs.get .a3 = dst + 36#32 :=
    ((hAg8 .a3).1.trans (congrArg (fun x => x.2.2.1) hCk4)).trans
      (by show st7.mach.data.regs.get .a3 = _; rw [hR7, hR6]
          exact (hAg5 .a3).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk3))
  have hA4_8 : st8.mach.data.regs.get .a4 = 36#32 :=
    ((hAg8 .a4).1.trans (congrArg (fun x => x.2.2.2.1) hCk4)).trans
      (by show st7.mach.data.regs.get .a4 = _; rw [hR7, hR6]
          exact (hAg5 .a4).1.trans (congrArg (fun x => x.2.2.2.1) hCk3))
  have hA7_8 : st8.mach.data.regs.get .a7 = 36#32 :=
    ((hAg8 .a7).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk4)).trans
      (by show st7.mach.data.regs.get .a7 = _; rw [hR7, hR6]
          exact (hAg5 .a7).1.trans (congrArg (fun x => x.2.2.1) hCk3))
  have hT6_8 : st8.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * 0) :=
    ((hAg8 .t6).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk4)).trans
      (by show st7.mach.data.regs.get .t6 = _; rw [hR7, hR6]
          rw [(hAg5 .t6).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk3)]
          simp [BitVec.add_zero])
  have hPc8Eq : st8.mach.pc = pc64 0x6001_3eb4#32 :=
    hPc8.trans (congrArg pc64 (congrArg Prod.fst hCk4))
  have hMem8 : st8.mach.data.dmem =⋆
      (CryptoRegionV2.word spB 4 sw1).asSep ⋆ (CryptoRegionV2.word dst 9 dstW).asSep ⋆
      (CryptoRegionV2.word src 9 srcW).asSep ⋆ frame := by
    have he : cs4.mem = m1 := congrArg (fun x => x.2.2.2.2.2.2.2.2) hCk4
    rw [he] at hM8; exact (cryptoMemV2_mk3_unmatch hM8).2.2.2
  have hS16_8 : ∀ r ∈ [Reg.s1, .s2, .s3, .s4, .s5, .s6, .s7],
      st8.mach.data.regs.get r = st.mach.data.regs.get r := by
    have hP : ∀ (p : SubLCal8 → BitVec 32) (r : Reg),
        (∀ cr, p (getCal8 cr) = (cr.get r).eval) → (∀ rf, p (rfCal8 rf) = rf.get r) →
        p { rfCal8 st7.mach.data.regs with s0 := src } = st7.mach.data.regs.get r →
        p { rfCal8 st4.mach.data.regs with s0 := src + 0#32 } = st4.mach.data.regs.get r →
        p { rfCal8 st.mach.data.regs with sp := spB + 0#32 } = st.mach.data.regs.get r →
        st8.mach.data.regs.get r = st.mach.data.regs.get r := by
      intro p r hg hf hp7 hp4 hp0
      have e4 := (hAg8 r).1.trans ((hg _).symm.trans ((congrArg p hC4_1).trans hp7))
      have e3 := (hAg5 r).1.trans ((hg _).symm.trans ((congrArg p hC3_1).trans hp4))
      have e2 := (hAg3 r).1.trans ((hg _).symm.trans ((congrArg p hC2_1).trans (hf _)))
      have e1 := (hAg1 r).1.trans ((hg _).symm.trans ((congrArg p hC1_1).trans hp0))
      rw [e4, hR7, hR6, e3, hR4, e2, hR2, e1]
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hP SubLCal8.s1 .s1 (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    · exact hP SubLCal8.s2 .s2 (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    · exact hP SubLCal8.s3 .s3 (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    · exact hP SubLCal8.s4 .s4 (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    · exact hP SubLCal8.s5 .s5 (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    · exact hP SubLCal8.s6 .s6 (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
    · exact hP SubLCal8.s7 .s7 (fun _ => rfl) (fun _ => rfl) rfl rfl rfl
  have hLoop : ∀ (n : Nat), n ≤ 9 →
      ∃ u, Boot0Steps env (5 * n) st8 u ∧ u.mmioLog = st8.mmioLog ∧
        u.mach.pc = pc64 (if n < 9 then 0x6001_3eb4#32 else 0x6001_3ec2#32) ∧
        u.mach.data.regs.get .sp = spB ∧ u.mach.data.regs.get .ra = ra ∧
        u.mach.data.regs.get .s0 = src ∧
        u.mach.data.regs.get .a2 = src + BitVec.ofNat 32 (4 * n) ∧
        u.mach.data.regs.get .a3 = dst + 36#32 ∧ u.mach.data.regs.get .a4 = 36#32 ∧
        u.mach.data.regs.get .a7 = 36#32 ∧
        u.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * n) ∧
        (∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
          u.mach.data.regs.get r = st8.mach.data.regs.get r) ∧
        (u.mach.data.dmem =⋆
          (CryptoRegionV2.word spB 4 sw1).asSep ⋆
          (CryptoRegionV2.word dst 9 (fun j => if j < n then srcW j else dstW j)).asSep ⋆
          (CryptoRegionV2.word src 9 srcW).asSep ⋆ frame) := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨st8, .refl (cfg := bao1xCfg) st8, rfl, hPc8Eq, hSp8, hRa8, hS0_8,
        hA2_8, hA3_8, hA4_8, hA7_8, hT6_8, fun _ _ => rfl, ?_⟩
      simpa only [Nat.not_lt_zero, ↓reduceIte] using hMem8
    | succ k ih =>
      intro hk
      obtain ⟨uk, hbk, hlk, hpk, hsp, hra, hs0, ha2, ha3, ha4, ha7, ht6, hcal, hmk⟩ :=
        ih (by omega)
      have hlt : k < 9 := by omega
      rw [ite_eq_left hlt] at hpk
      obtain ⟨uk1, hst, hls, hp1, hsp', hra', hs0', ha2', ha3', ha4', ha7', ht6', hcal', hmk'⟩ :=
        memcpy36_step env uk frame spB dst src ra sw1 (fun j => if j < k then srcW j else dstW j)
          srcW k hlt hFit hV0 hV1 hV2 hpk hsp hra hs0 ha2 ha3 ha4 ha7 ht6 hmk
      rw [wordRegionV2_update_lt dst 9 k srcW dstW] at hmk'
      exact ⟨uk1, hbk.trans hst, hls.trans hlk, hp1, hsp', hra', hs0', ha2', ha3', ha4', ha7',
        ht6', fun r hr => (hcal' r hr).trans (hcal r hr), hmk'⟩
  obtain ⟨u9, huAll, luAll, p9, sp9, ra9, s0_9, _, a3_9, a4_9, a7_9, _, calAll, mm9⟩ :=
    hLoop 9 (by decide)
  rw [ite_eq_right (by decide : ¬(9 < 9))] at p9
  have hCopiedMem : u9.mach.data.dmem =⋆
      (CryptoRegionV2.word spB 4 sw1).asSep ⋆ (CryptoRegionV2.word dst 9 srcW).asSep ⋆
      (CryptoRegionV2.word src 9 srcW).asSep ⋆ frame := by
    rw [wordRegionV2_congr_s1 dst 9 _ srcW] at mm9
    · exact mm9
    · intro i hi; simp [hi]
  let mF : CryptoMemV2 :=
    ⟨.word spB 4 sw1, .word dst 9 srcW, .word src 9 srcW, .empty, .empty, .empty⟩
  let rE := mkCryptoRegsV2 u9.mach.data.regs
    [(.sp, .ptr 0 spB 0#32), (.s0, .val src), (.a3, .val (dst + 36#32)),
     (.a4, .val 36#32), (.a7, .val 36#32), (.ra, .val ra)]
  have hAgE : rE.agrees mF u9.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact sp9, rfl⟩
    · exact ⟨by simp, s0_9, trivial⟩
    · exact ⟨by simp, a3_9, trivial⟩
    · exact ⟨by simp, a4_9, trivial⟩
    · exact ⟨by simp, a7_9, trivial⟩
    · exact ⟨by simp, ra9, trivial⟩
  obtain ⟨csE1, stE1, hBE1, hLE1, ⟨hPcE1, hAgE1, hME1⟩, hCkE1⟩ :=
    cryptoSymTraceV2_checkpoint env tr_mc36_e1 chk_mc36_e1 ⟨0x6001_3ec2#32, rE, mF⟩ frame u9
      (fun s => (s.pc, (s.regs.get .a3).eval, (s.regs.get .a4).eval, (s.regs.get .ra).eval,
                 getCal8 s.regs, s.mem))
      (0x6001_3ece#32, dst + 36#32, (dst + 36#32) + 0#32, ra,
       { rfCal8 u9.mach.data.regs with sp := spB + 0#32, s0 := src }, mF)
      ⟨p9, hAgE, cryptoMemV2_mk3_matches hV0 hV1 hV2 hCopiedMem⟩ rfl
  have hPcE1Eq : stE1.mach.pc = pc64 0x6001_3ece#32 :=
    hPcE1.trans (congrArg pc64 (congrArg Prod.fst hCkE1))
  obtain ⟨stE2, hBrE, hLE2, hPcE2, hRE2, hDE2⟩ := boot0Step_bltu env hPcE1Eq dec_mc36_6 (by decide)
  have hPcE2Eq : stE2.mach.pc = pc64 0x6001_3ed2#32 := by
    rw [hPcE2, (hAgE1 .a3).1.trans (congrArg (fun x => x.2.1) hCkE1),
        (hAgE1 .a4).1.trans (congrArg (fun x => x.2.2.1) hCkE1), BitVec.add_zero,
        bv32_ult_self_false]; rfl
  have hME1Eq : csE1.mem = mF := congrArg (fun x => x.2.2.2.2.2) hCkE1
  have hME2 : mF.Matches frame stE2.mach.data.dmem := by rw [hDE2, ← hME1Eq]; exact hME1
  let rE2 := mkCryptoRegsV2 stE2.mach.data.regs [(.sp, .ptr 0 spB 0#32), (.ra, .val ra)]
  have hAgE2 : rE2.agrees mF stE2.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp,
        by rw [hRE2]; exact (hAgE1 .sp).1.trans (congrArg (fun x => x.2.2.2.2.1.sp) hCkE1), rfl⟩
    · exact ⟨by simp,
        by rw [hRE2]; exact (hAgE1 .ra).1.trans (congrArg (fun x => x.2.2.2.1) hCkE1), trivial⟩
  have hChkE23 : boot0CheckTrace (tr_mc36_e2 ++ tr_mc36_e3) := by decide
  obtain ⟨csE3, stE3, hBE3, hLE3, ⟨hPcE3, hAgE3, hME3⟩, hCkE3⟩ :=
    cryptoSymTraceV2_checkpoint env (tr_mc36_e2 ++ tr_mc36_e3) hChkE23
      ⟨0x6001_3ed2#32, rE2, mF⟩ frame stE2
      (fun s => (s.pc, (s.regs.get .ra).eval, getCal8 s.regs, s.mem))
      (0x6001_3ef2#32, ra,
       { rfCal8 stE2.mach.data.regs with
           sp := spB + (0#32 + 16#32), s0 := st.mach.data.regs.X8 }, mF)
      ⟨hPcE2Eq, hAgE2, hME2⟩ rfl
  obtain ⟨stG, hRetG, hLG, hPcG, hRG, hDG⟩ := boot0Step_ret env
    (hPcE3.trans (congrArg pc64 (congrArg Prod.fst hCkE3)))
    ((hAgE3 .ra).1.trans (congrArg (fun x => x.2.1) hCkE3)) hRaAl dec_mc36_r
  have hMemG : stG.mach.data.dmem =⋆
      (CryptoRegionV2.word spB 4 sw1).asSep ⋆ (CryptoRegionV2.word dst 9 srcW).asSep ⋆
      (CryptoRegionV2.word src 9 srcW).asSep ⋆ frame := by
    rw [hDG]; have he : csE3.mem = mF := congrArg (fun x => x.2.2.2) hCkE3
    rw [he] at hME3; exact (cryptoMemV2_mk3_unmatch hME3).2.2.2
  refine ⟨_, stG, sw1,
    ((((((((hB1.trans (step1 hBr1)).trans hB3).trans (step1 hBr2)).trans hB5).trans
      (step1 hBr3)).trans (step1 hBr4)).trans hB8).trans huAll).trans
      (hBE1.trans ((step1 hBrE).trans (hBE3.trans (step1 hRetG)))),
    by rw [hLG, hLE3, hLE2, hLE1, luAll, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL1],
    hPcG, ?_, hMemG⟩
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hC3 := congrArg (fun x => x.2.2.1) hCkE3
  have hC1 := congrArg (fun x => x.2.2.2.2.1) hCkE1
  have hTail : ∀ (p : SubLCal8 → BitVec 32) (r : Reg),
      r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7] →
      r ∈ [Reg.s1, .s2, .s3, .s4, .s5, .s6, .s7] →
      (∀ cr, p (getCal8 cr) = (cr.get r).eval) →
      p { rfCal8 stE2.mach.data.regs with sp := spB + (0#32 + 16#32), s0 := st.mach.data.regs.X8 } =
        stE2.mach.data.regs.get r →
      p { rfCal8 u9.mach.data.regs with sp := spB + 0#32, s0 := src } =
        u9.mach.data.regs.get r →
      stG.mach.data.regs.get r = st.mach.data.regs.get r := by
    intro p r hr8 hr6 hg hpE hpU
    rw [hRG, (hAgE3 r).1.trans ((hg _).symm.trans ((congrArg p hC3).trans hpE)), hRE2,
        (hAgE1 r).1.trans ((hg _).symm.trans ((congrArg p hC1).trans hpU)),
        calAll r hr8]
    exact hS16_8 r hr6
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hRG, (hAgE3 .sp).1.trans (congrArg SubLCal8.sp hC3), BitVec.zero_add, hSp]
  · rw [hRG]; exact (hAgE3 .s0).1.trans (congrArg SubLCal8.s0 hC3)
  · exact hTail SubLCal8.s1 .s1 (by simp) (by simp) (fun _ => rfl) rfl rfl
  · exact hTail SubLCal8.s2 .s2 (by simp) (by simp) (fun _ => rfl) rfl rfl
  · exact hTail SubLCal8.s3 .s3 (by simp) (by simp) (fun _ => rfl) rfl rfl
  · exact hTail SubLCal8.s4 .s4 (by simp) (by simp) (fun _ => rfl) rfl rfl
  · exact hTail SubLCal8.s5 .s5 (by simp) (by simp) (fun _ => rfl) rfl rfl
  · exact hTail SubLCal8.s6 .s6 (by simp) (by simp) (fun _ => rfl) rfl rfl
  · exact hTail SubLCal8.s7 .s7 (by simp) (by simp) (fun _ => rfl) rfl rfl

private theorem bv32_add_ne_36 {base : BitVec 32} {k : Nat} (hk : k < 8) :
    (base + BitVec.ofNat 32 (4 * (k + 1)) != base + 36#32) = true := by
  apply bne_iff_ne.mpr
  intro h
  have h1 : BitVec.ofNat 32 (4 * (k + 1)) = 36#32 := by
    have hsub := congrArg (fun x => x - base) h
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using hsub
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
  have h36 : (36#32 : BitVec 32).toNat = 36 := rfl
  omega

private theorem subl_l1_step (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (buf pIn : BitVec 32) (diffW inW : Nat → BitVec 32)
    (borrow : BitVec 32) (k : Nat) (hk : k < 9)
    (hV0 : (CryptoRegionV2.word buf 9 diffW).Valid) (hV1 : (CryptoRegionV2.word pIn 9 inW).Valid)
    (hPc : st.mach.pc = pc64 0x6000_df72#32)
    (hA0 : st.mach.data.regs.get .a0 = borrow)
    (hA1 : st.mach.data.regs.get .a1 =
      (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * k))
    (hS0 : st.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * k))
    (hS1 : st.mach.data.regs.get .s1 = pIn + BitVec.ofNat 32 (4 * k))
    (hS3 : st.mach.data.regs.get .s3 = buf + 36#32)
    (hS5 : st.mach.data.regs.get .s5 = SCALAR_M29)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word buf 9 diffW).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let bNext := borrow.sshiftRight 31 + inW k - edL29 ⟨k, hk⟩
    let diffW' : Nat → BitVec 32 := fun j => if j == k then bNext &&& SCALAR_M29 else diffW j
    let nextPc : BitVec 32 := if k + 1 < 9 then 0x6000_df72#32 else 0x6000_df8c#32
    ∃ st', Boot0Steps env 11 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs.get .a0 = bNext ∧
      st'.mach.data.regs.get .a1 =
        (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * (k + 1)) ∧
      st'.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * (k + 1)) ∧
      st'.mach.data.regs.get .s1 = pIn + BitVec.ofNat 32 (4 * (k + 1)) ∧
      st'.mach.data.regs.get .s2 = st.mach.data.regs.get .s2 ∧
      st'.mach.data.regs.get .s3 = buf + 36#32 ∧ st'.mach.data.regs.get .s5 = SCALAR_M29 ∧
      st'.mach.data.regs.get .s7 = st.mach.data.regs.get .s7 ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word buf 9 diffW').asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
  intro bNext diffW' nextPc
  let roBase := BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF
  let m0 : CryptoMemV2 :=
    ⟨.word buf 9 diffW, .word pIn 9 inW, .rodata RODATA_BASEPOINT_L_OFF 36, .empty, .empty, .empty⟩
  let r0 := mkCryptoRegsV2 st.mach.data.regs
    [(.a0, .val borrow), (.a1, .ptr 2 roBase (BitVec.ofNat 32 (4 * k))),
     (.s0, .ptr 0 buf (BitVec.ofNat 32 (4 * k))), (.s1, .ptr 1 pIn (BitVec.ofNat 32 (4 * k))),
     (.s3, .val (buf + 36#32)), (.s5, .val SCALAR_M29)]
  have hAg0 : r0.agrees m0 st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, rfl⟩
    · exact ⟨by simp, hS0, rfl⟩
    · exact ⟨by simp, hS1, rfl⟩
    · exact ⟨by simp, hS3, trivial⟩
    · exact ⟨by simp, hS5, trivial⟩
  have hV2 : (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).Valid := by
    unfold CryptoRegionV2.Valid RODATA_BASEPOINT_L_OFF bao1xBoot0Size; decide
  have hRun :
      (cryptoSymTraceV2 tr_subl_l1bod ⟨0x6000_df72#32, r0, m0⟩).map
        (fun s => (s.pc, (s.regs.get .a0).eval, (s.regs.get .a1).eval, (s.regs.get .s0).eval,
                   (s.regs.get .s1).eval, (s.regs.get .s2).eval, (s.regs.get .s3).eval,
                   (s.regs.get .s5).eval, (s.regs.get .s7).eval, (s.regs.get .sp).eval, s.mem)) =
        some (0x6000_df88#32, bNext, roBase + (BitVec.ofNat 32 (4 * k) + 4#32),
              buf + (BitVec.ofNat 32 (4 * k) + 4#32), pIn + (BitVec.ofNat 32 (4 * k) + 4#32),
              st.mach.data.regs.X18, buf + 36#32, SCALAR_M29, st.mach.data.regs.X23,
              st.mach.data.regs.X2,
              CryptoMemV2.mk (.word buf 9 diffW') (.word pIn 9 inW)
                (.rodata RODATA_BASEPOINT_L_OFF 36) .empty .empty .empty) := by
    dsimp only [r0, m0, diffW', bNext]; match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  obtain ⟨cs1, st1, hB1, hL1, ⟨hPc1, hAg1, hMem1⟩, hCk⟩ :=
    cryptoSymTraceV2_checkpoint env tr_subl_l1bod chk_subl_l1bod ⟨0x6000_df72#32, r0, m0⟩ frame st
      _ _ ⟨hPc, hAg0, cryptoMemV2_mk3_matches hV0 hV1 hV2 hMem⟩ hRun
  have h4k1 : BitVec.ofNat 32 (4 * k) + 4#32 = BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hS0_1 : st1.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * (k + 1)) := by
    rw [(hAg1 .s0).1.trans (congrArg (fun x => x.2.2.2.1) hCk), h4k1]
  have hS3_1 : st1.mach.data.regs.get .s3 = buf + 36#32 :=
    (hAg1 .s3).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCk)
  have hPc1Eq : st1.mach.pc = pc64 0x6000_df88#32 :=
    hPc1.trans (congrArg pc64 (congrArg Prod.fst hCk))
  obtain ⟨st2, hBr, hL2, hPc2, hR2, hD2⟩ := boot0Step_bne env hPc1Eq dec_subl_bne1 (by decide)
  have hPc2Eq : st2.mach.pc = pc64 nextPc := by
    rw [hPc2, hS0_1, hS3_1]; dsimp only [nextPc]
    by_cases hlt : k + 1 < 9
    · rw [ite_eq_left hlt, bv32_add_ne_36 (by omega)]; rfl
    · have hk8 : k + 1 = 9 := by omega
      rw [ite_eq_right hlt, hk8,
          show BitVec.ofNat 32 (4 * 9) = 36#32 from rfl, bne_self_eq_false]; rfl
  have hMemEq : cs1.mem = CryptoMemV2.mk (.word buf 9 diffW') (.word pIn 9 inW)
      (.rodata RODATA_BASEPOINT_L_OFF 36) .empty .empty .empty :=
    congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hCk
  rw [hMemEq] at hMem1
  refine ⟨st2, hB1.trans (step1 hBr), hL2.trans hL1, hPc2Eq,
    by rw [hR2]; exact (hAg1 .a0).1.trans (congrArg (fun x => x.2.1) hCk),
    by rw [hR2, (hAg1 .a1).1.trans (congrArg (fun x => x.2.2.1) hCk), h4k1],
    by rw [hR2]; exact hS0_1,
    by rw [hR2, (hAg1 .s1).1.trans (congrArg (fun x => x.2.2.2.2.1) hCk), h4k1],
    by rw [hR2]; exact (hAg1 .s2).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCk),
    by rw [hR2]; exact hS3_1,
    by rw [hR2]; exact (hAg1 .s5).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) hCk),
    by rw [hR2]; exact (hAg1 .s7).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCk),
    by rw [hR2]; exact (hAg1 .sp).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCk),
    by rw [hD2]; exact (cryptoMemV2_mk3_unmatch hMem1).2.2.2⟩

private theorem subl_l2_step (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase buf s2v : BitVec 32)
    (bs : Nat → UInt8) (diffW : Nat → BitVec 32)
    (carry underflow : BitVec 32) (k : Nat) (hk : k < 9) (hULt : underflow.toNat < 256)
    (hVb : (CryptoRegionV2.byte spBase 16 bs).Valid) (hVd : (CryptoRegionV2.word buf 9 diffW).Valid)
    (hPc : st.mach.pc = pc64 0x6000_df9c#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hS0 : st.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * k))
    (hS1 : st.mach.data.regs.get .s1 =
      (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * k))
    (hS2 : st.mach.data.regs.get .s2 = s2v)
    (hS3 : st.mach.data.regs.get .s3 = buf + 36#32)
    (hS4 : st.mach.data.regs.get .s4 = underflow)
    (hS5 : st.mach.data.regs.get .s5 = SCALAR_M29)
    (hS6 : st.mach.data.regs.get .s6 = carry)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.byte spBase 16 bs).asSep ⋆ (CryptoRegionV2.word buf 9 diffW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let cNext := carry.ushiftRight 29 + diffW k +
      ((0#32 - (underflow &&& 255#32)) &&& edL29 ⟨k, hk⟩)
    let diffW' : Nat → BitVec 32 := fun j => if j == k then cNext &&& SCALAR_M29 else diffW j
    let nextPc : BitVec 32 := if k + 1 < 9 then 0x6000_df9c#32 else 0x6000_dfcc#32
    ∃ (st' : MmioState 32) (bs' : Nat → UInt8),
      Boot0Steps env 21 st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      st'.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * (k + 1)) ∧
      st'.mach.data.regs.get .s1 =
        (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * (k + 1)) ∧
      st'.mach.data.regs.get .s2 = s2v ∧
      st'.mach.data.regs.get .s3 = buf + 36#32 ∧ st'.mach.data.regs.get .s4 = underflow ∧
      st'.mach.data.regs.get .s5 = SCALAR_M29 ∧ st'.mach.data.regs.get .s6 = cNext ∧
      st'.mach.data.regs.get .s7 = st.mach.data.regs.get .s7 ∧
      (CryptoRegionV2.byte spBase 16 bs').Valid ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.byte spBase 16 bs').asSep ⋆ (CryptoRegionV2.word buf 9 diffW').asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
  intro cNext diffW' nextPc
  let roBase := BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF
  let mEmp : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  let rA := mkCryptoRegsV2 st.mach.data.regs [(.s4, .val underflow)]
  have hAgA : rA.agrees mEmp st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp; exact ⟨by simp, hS4, trivial⟩
  have hMEmp2 : mEmp.Matches (Eq st.mach.data.dmem) st.mach.data.dmem :=
    cryptoMemV2_mk0_matches st.mach.data.dmem
  obtain ⟨csA, stA, hBA, hLA, ⟨hPcA, hAgA', hMemA⟩, hCkA⟩ :=
    cryptoSymTraceV2_checkpoint env tr_subl_l2a chk_subl_l2a ⟨0x6000_df9c#32, rA, mEmp⟩
      (Eq st.mach.data.dmem) st
      (fun s => (s.pc, (s.regs.get .a0).eval, (s.regs.get .ra).eval, getCal8 s.regs, s.mem))
      (0x6000_df28#32, 0#32 + underflow, 0x6000_dfa6#32,
       { rfCal8 st.mach.data.regs with s4 := underflow }, mEmp) ⟨hPc, hAgA, hMEmp2⟩ rfl
  have hDmemA : stA.mach.data.dmem = st.mach.data.dmem := by
    have he : csA.mem = mEmp := congrArg (fun x => x.2.2.2.2) hCkA
    rw [he] at hMemA; exact cryptoMemV2_mk0_unmatch hMemA
  have hCalA : ∀ r ∈ [Reg.sp, .s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
      stA.mach.data.regs.get r = st.mach.data.regs.get r := by
    have hE : getCal8 csA.regs = { rfCal8 st.mach.data.regs with s4 := underflow } :=
      congrArg (fun x => x.2.2.2.1) hCkA
    have hE' : getCal8 csA.regs = rfCal8 st.mach.data.regs := by
      rw [hE]; dsimp only [rfCal8]; congr 1; exact hS4.symm
    exact cal8_eq_regs hAgA' hE'
  obtain ⟨stB, bs', hBB, hLB, hPcB, hSpB, hA0B, hCalB, hVb', hMemB⟩ :=
    subtle_black_box_v2 env stA
      ((CryptoRegionV2.word buf 9 diffW).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame)
      spBase underflow 0x6000_dfa6#32 bs
      (hPcA.trans (congrArg pc64 (congrArg Prod.fst hCkA)))
      ((hCalA .sp (by simp)).trans hSp)
      (((hAgA' .a0).1.trans (congrArg (fun x => x.2.1) hCkA)).trans (BitVec.zero_add underflow))
      hULt ((hAgA' .ra).1.trans (congrArg (fun x => x.2.2.1) hCkA)) (by decide) hVb
      (by rw [hDmemA]; simpa only [Std.ExtHashMap.sep_assoc] using hMem)
  -- Run tr_subl_l2b (12 insns) on r0 = buf, r1 = rodata, frame = byte spBase 16 bs' ⋆ frame
  have hVro : (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).Valid := by
    unfold CryptoRegionV2.Valid RODATA_BASEPOINT_L_OFF bao1xBoot0Size; decide
  have hCalBAll : ∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
      stB.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr =>
    (hCalB r hr).trans (hCalA r (by simp at hr ⊢; right; exact hr))

  let m1 : CryptoMemV2 :=
    ⟨.word buf 9 diffW, .rodata RODATA_BASEPOINT_L_OFF 36, .empty, .empty, .empty, .empty⟩
  let r1B := mkCryptoRegsV2 stB.mach.data.regs
    [(.sp, .val (spBase + 16#32)), (.a0, .val underflow),
     (.s0, .ptr 0 buf (BitVec.ofNat 32 (4 * k))), (.s1, .ptr 1 roBase (BitVec.ofNat 32 (4 * k))),
     (.s2, .val s2v), (.s3, .val (buf + 36#32)), (.s4, .val underflow),
     (.s5, .val SCALAR_M29), (.s6, .val carry)]
  have hAgB : r1B.agrees m1 stB.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSpB, trivial⟩
    · exact ⟨by simp, hA0B, trivial⟩
    · exact ⟨by simp, (hCalBAll .s0 (by simp)).trans hS0, rfl⟩
    · exact ⟨by simp, (hCalBAll .s1 (by simp)).trans hS1, rfl⟩
    · exact ⟨by simp, (hCalBAll .s2 (by simp)).trans hS2, trivial⟩
    · exact ⟨by simp, (hCalBAll .s3 (by simp)).trans hS3, trivial⟩
    · exact ⟨by simp, (hCalBAll .s4 (by simp)).trans hS4, trivial⟩
    · exact ⟨by simp, (hCalBAll .s5 (by simp)).trans hS5, trivial⟩
    · exact ⟨by simp, (hCalBAll .s6 (by simp)).trans hS6, trivial⟩
  have hMemB' : stB.mach.data.dmem =⋆
      (CryptoRegionV2.word buf 9 diffW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
      ((CryptoRegionV2.byte spBase 16 bs').asSep ⋆ frame) :=
    sep_ac_s1 (by ac_rfl) hMemB
  have hRunB :
      (cryptoSymTraceV2 tr_subl_l2b ⟨0x6000_dfa6#32, r1B, m1⟩).map
        (fun s => (s.pc, (s.regs.get .sp).eval, (s.regs.get .s0).eval, (s.regs.get .s1).eval,
                   (s.regs.get .s2).eval, (s.regs.get .s3).eval, (s.regs.get .s4).eval,
                   (s.regs.get .s5).eval, (s.regs.get .s6).eval, (s.regs.get .s7).eval, s.mem)) =
        some (0x6000_dfc8#32, spBase + 16#32, buf + (BitVec.ofNat 32 (4 * k) + 4#32),
              roBase + (BitVec.ofNat 32 (4 * k) + 4#32), s2v,
              buf + 36#32, underflow, SCALAR_M29, cNext, stB.mach.data.regs.X23,
              CryptoMemV2.mk (.word buf 9 diffW')
                (.rodata RODATA_BASEPOINT_L_OFF 36) .empty .empty .empty .empty) := by
    dsimp only [r1B, m1, diffW', cNext]; match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  obtain ⟨csC, stC, hBC, hLC, ⟨hPcC, hAgC, hMemC⟩, hCkC⟩ :=
    cryptoSymTraceV2_checkpoint env tr_subl_l2b chk_subl_l2b ⟨0x6000_dfa6#32, r1B, m1⟩
      ((CryptoRegionV2.byte spBase 16 bs').asSep ⋆ frame) stB _ _
      ⟨hPcB, hAgB, cryptoMemV2_mk2_matches hVd hVro hMemB'⟩ hRunB
  have h4k1 : BitVec.ofNat 32 (4 * k) + 4#32 = BitVec.ofNat 32 (4 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hS0_C : stC.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * (k + 1)) := by
    rw [(hAgC .s0).1.trans (congrArg (fun x => x.2.2.1) hCkC), h4k1]
  have hS3_C : stC.mach.data.regs.get .s3 = buf + 36#32 :=
    (hAgC .s3).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCkC)
  have hPcCEq : stC.mach.pc = pc64 0x6000_dfc8#32 :=
    hPcC.trans (congrArg pc64 (congrArg Prod.fst hCkC))
  obtain ⟨stD, hBr, hLD, hPcD, hRD, hDD⟩ := boot0Step_bne env hPcCEq dec_subl_bne2 (by decide)
  have hPcDEq : stD.mach.pc = pc64 nextPc := by
    rw [hPcD, hS0_C, hS3_C]; dsimp only [nextPc]
    by_cases hlt : k + 1 < 9
    · rw [ite_eq_left hlt, bv32_add_ne_36 (by omega)]; rfl
    · have hk8 : k + 1 = 9 := by omega
      rw [ite_eq_right hlt, hk8, show BitVec.ofNat 32 (4 * 9) = 36#32 from rfl,
          bne_self_eq_false]; rfl
  have hMemEq : csC.mem = CryptoMemV2.mk (.word buf 9 diffW')
      (.rodata RODATA_BASEPOINT_L_OFF 36) .empty .empty .empty .empty :=
    congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hCkC
  rw [hMemEq] at hMemC
  have hSepD : stD.mach.data.dmem =⋆
      (CryptoRegionV2.byte spBase 16 bs').asSep ⋆ (CryptoRegionV2.word buf 9 diffW').asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame := by
    rw [hDD]; exact sep_ac_s1 (by ac_rfl) (cryptoMemV2_mk2_unmatch hMemC).2.2
  refine ⟨stD, bs', ((hBA.trans hBB).trans hBC).trans (step1 hBr),
    by rw [hLD, hLC, hLB, hLA], hPcDEq,
    by rw [hRD]; exact (hAgC .sp).1.trans (congrArg (fun x => x.2.1) hCkC),
    by rw [hRD]; exact hS0_C,
    by rw [hRD, (hAgC .s1).1.trans (congrArg (fun x => x.2.2.2.1) hCkC), h4k1],
    by rw [hRD]; exact (hAgC .s2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCkC),
    by rw [hRD]; exact hS3_C,
    by rw [hRD]; exact (hAgC .s4).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCkC),
    by rw [hRD]; exact (hAgC .s5).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) hCkC),
    by rw [hRD]; exact (hAgC .s6).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCkC),
    by rw [hRD]
       exact ((hAgC .s7).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCkC)).trans
         (hCalBAll .s7 (by simp)),
    hVb', hSepD⟩


private theorem sublBorrow_congr {f g : Nat → BitVec 32} (h : ∀ j < 9, f j = g j) :
    ∀ k ≤ 9, sublBorrow f k = sublBorrow g k
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [sublBorrow]; rw [sublBorrow_congr h k (by omega), h k (by omega)]

private theorem sublCarry_congr {d1 d2 : Nat → BitVec 32} {u1 u2 : BitVec 32}
    (hd : ∀ j < 9, d1 j = d2 j) (hu : u1 = u2) :
    ∀ k ≤ 9, sublCarry d1 u1 k = sublCarry d2 u2 k
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [sublCarry]; rw [sublCarry_congr hd hu k (by omega), hd k (by omega), hu]

private theorem subl_iter_eq_spec (inW : Nat → BitVec 32) (i : Fin 9) :
    let diffArr : Nat → BitVec 32 := fun j => sublBorrow inW (j + 1) &&& SCALAR_M29
    sublCarry diffArr ((sublBorrow inW 9).ushiftRight 31) (i.val + 1) &&& SCALAR_M29 =
      dalekScalarSubLSpec (fun j => inW j.val) i := by
  intro diffArr
  let inW' : Nat → BitVec 32 := fun k => if hk : k < 9 then inW k else 0#32
  have hB : ∀ k ≤ 9, sublBorrow inW k = sublBorrow inW' k :=
    sublBorrow_congr (fun j hj => by dsimp only [inW']; rw [dite_eq_left hj])
  have hC := sublCarry_congr
    (d1 := diffArr) (d2 := fun k => sublBorrow inW' (k + 1) &&& SCALAR_M29)
    (u1 := (sublBorrow inW 9).ushiftRight 31) (u2 := (sublBorrow inW' 9).ushiftRight 31)
    (fun j hj => by dsimp only [diffArr]; rw [hB (j + 1) (by omega)])
    (congrArg (·.ushiftRight 31) (hB 9 (by decide))) (i.val + 1) (by omega)
  exact congrArg (· &&& SCALAR_M29) hC

private theorem subl_loop1_all (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (buf pIn pOut subSp : BitVec 32) (inW : Nat → BitVec 32)
    (hVb : (CryptoRegionV2.word buf 9 (fun _ => 0#32)).Valid)
    (hVi : (CryptoRegionV2.word pIn 9 inW).Valid)
    (hPc : st0.mach.pc = pc64 0x6000_df72#32)
    (hA0 : st0.mach.data.regs.get .a0 = 0#32)
    (hA1 : st0.mach.data.regs.get .a1 =
      (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * 0))
    (hS0 : st0.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * 0))
    (hS1 : st0.mach.data.regs.get .s1 = pIn + BitVec.ofNat 32 (4 * 0))
    (hS2 : st0.mach.data.regs.get .s2 = pOut) (hS3 : st0.mach.data.regs.get .s3 = buf + 36#32)
    (hS5 : st0.mach.data.regs.get .s5 = SCALAR_M29) (hSp : st0.mach.data.regs.get .sp = subSp)
    (hMem : st0.mach.data.dmem =⋆
      (CryptoRegionV2.word buf 9 (fun _ => 0#32)).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let diffArr : Nat → BitVec 32 := fun i => sublBorrow inW (i + 1) &&& SCALAR_M29
    ∃ st9, Boot0Steps env 99 st0 st9 ∧ st9.mmioLog = st0.mmioLog ∧
      st9.mach.pc = pc64 0x6000_df8c#32 ∧ st9.mach.data.regs.get .a0 = sublBorrow inW 9 ∧
      st9.mach.data.regs.get .s2 = pOut ∧ st9.mach.data.regs.get .s3 = buf + 36#32 ∧
      st9.mach.data.regs.get .s5 = SCALAR_M29 ∧
      st9.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      st9.mach.data.regs.get .sp = subSp ∧
      (st9.mach.data.dmem =⋆
        (CryptoRegionV2.word buf 9 diffArr).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
  intro diffArr
  have hGo : ∀ (n : Nat), n ≤ 9 →
      ∃ st, Boot0Steps env (11 * n) st0 st ∧ st.mmioLog = st0.mmioLog ∧
        st.mach.pc = pc64 (if n < 9 then 0x6000_df72#32 else 0x6000_df8c#32) ∧
        st.mach.data.regs.get .a0 = sublBorrow inW n ∧
        st.mach.data.regs.get .a1 =
          (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * n) ∧
        st.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * n) ∧
        st.mach.data.regs.get .s1 = pIn + BitVec.ofNat 32 (4 * n) ∧
        st.mach.data.regs.get .s2 = pOut ∧ st.mach.data.regs.get .s3 = buf + 36#32 ∧
        st.mach.data.regs.get .s5 = SCALAR_M29 ∧
        st.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
        st.mach.data.regs.get .sp = subSp ∧
        (st.mach.data.dmem =⋆
          (CryptoRegionV2.word buf 9 (fun j => if j < n then diffArr j else 0#32)).asSep ⋆
          (CryptoRegionV2.word pIn 9 inW).asSep ⋆
          (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨st0, .refl (cfg := bao1xCfg) st0, rfl, hPc, hA0, hA1, hS0, hS1, hS2,
        hS3, hS5, rfl, hSp, ?_⟩
      simpa only [Nat.not_lt_zero, ↓reduceIte] using hMem
    | succ k ih =>
      intro hk
      obtain ⟨uk, hbk, hlk, hpk, ha0, ha1, hs0, hs1, hs2, hs3, hs5, hs7, hsp, hmk⟩ := ih (by omega)
      have hlt : k < 9 := by omega
      rw [ite_eq_left hlt] at hpk
      obtain ⟨uk1, hst, hls, hp1, ha0', ha1', hs0', hs1', hs2', hs3', hs5', hs7', hsp', hmk'⟩ :=
        subl_l1_step env uk frame buf pIn (fun j => if j < k then diffArr j else 0#32) inW
          (sublBorrow inW k) k hlt hVb hVi hpk ha0 ha1 hs0 hs1 hs3 hs5 hmk
      have hBk1 : (sublBorrow inW k).sshiftRight 31 + inW k - edL29 ⟨k, hlt⟩ =
          sublBorrow inW (k + 1) := by dsimp only [sublBorrow]; rw [dite_eq_left hlt]
      rw [hBk1] at ha0' hmk'
      rw [wordRegionV2_update_lt buf 9 k diffArr (fun _ => 0#32)] at hmk'
      exact ⟨uk1, hbk.trans hst, hls.trans hlk, hp1, ha0', ha1', hs0', hs1', hs2'.trans hs2,
        hs3', hs5', hs7'.trans hs7, hsp'.trans hsp, hmk'⟩
  obtain ⟨v9, hb, hl, hp, ha0, _, _, _, hs2, hs3, hs5, hs7, hsp, hm⟩ := hGo 9 (by decide)
  rw [ite_eq_right (by decide : ¬(9 < 9))] at hp
  rw [wordRegionV2_congr_s1 buf 9 _ diffArr (fun i hi => by simp [hi])] at hm
  exact ⟨v9, hb, hl, hp, ha0, hs2, hs3, hs5, hs7, hsp, hm⟩

private theorem subl_loop2_all (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (spBase buf pOut uf : BitVec 32)
    (bs0 : Nat → UInt8) (diffArr : Nat → BitVec 32) (hULt : uf.toNat < 256)
    (hVbs0 : (CryptoRegionV2.byte spBase 16 bs0).Valid)
    (hVb : (CryptoRegionV2.word buf 9 diffArr).Valid)
    (hPc : st0.mach.pc = pc64 0x6000_df9c#32)
    (hSp : st0.mach.data.regs.get .sp = spBase + 16#32)
    (hS0 : st0.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * 0))
    (hS1 : st0.mach.data.regs.get .s1 =
      (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * 0))
    (hS2 : st0.mach.data.regs.get .s2 = pOut) (hS3 : st0.mach.data.regs.get .s3 = buf + 36#32)
    (hS4 : st0.mach.data.regs.get .s4 = uf) (hS5 : st0.mach.data.regs.get .s5 = SCALAR_M29)
    (hS6 : st0.mach.data.regs.get .s6 = 0#32)
    (hMem : st0.mach.data.dmem =⋆
      (CryptoRegionV2.byte spBase 16 bs0).asSep ⋆ (CryptoRegionV2.word buf 9 diffArr).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let outArr : Nat → BitVec 32 := fun i => sublCarry diffArr uf (i + 1) &&& SCALAR_M29
    ∃ (st9 : MmioState 32) (bs9 : Nat → UInt8),
      Boot0Steps env 189 st0 st9 ∧ st9.mmioLog = st0.mmioLog ∧
      st9.mach.pc = pc64 0x6000_dfcc#32 ∧ st9.mach.data.regs.get .sp = spBase + 16#32 ∧
      st9.mach.data.regs.get .s2 = pOut ∧
      st9.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
      (CryptoRegionV2.byte spBase 16 bs9).Valid ∧
      (st9.mach.data.dmem =⋆
        (CryptoRegionV2.byte spBase 16 bs9).asSep ⋆ (CryptoRegionV2.word buf 9 outArr).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
  intro outArr
  have hGo : ∀ (n : Nat), n ≤ 9 →
      ∃ (st : MmioState 32) (bs : Nat → UInt8),
        Boot0Steps env (21 * n) st0 st ∧ st.mmioLog = st0.mmioLog ∧
        st.mach.pc = pc64 (if n < 9 then 0x6000_df9c#32 else 0x6000_dfcc#32) ∧
        st.mach.data.regs.get .sp = spBase + 16#32 ∧
        st.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * n) ∧
        st.mach.data.regs.get .s1 =
          (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * n) ∧
        st.mach.data.regs.get .s2 = pOut ∧ st.mach.data.regs.get .s3 = buf + 36#32 ∧
        st.mach.data.regs.get .s4 = uf ∧ st.mach.data.regs.get .s5 = SCALAR_M29 ∧
        st.mach.data.regs.get .s6 = sublCarry diffArr uf n ∧
        st.mach.data.regs.get .s7 = st0.mach.data.regs.get .s7 ∧
        (CryptoRegionV2.byte spBase 16 bs).Valid ∧
        (st.mach.data.dmem =⋆
          (CryptoRegionV2.byte spBase 16 bs).asSep ⋆
          (CryptoRegionV2.word buf 9 (fun j => if j < n then outArr j else diffArr j)).asSep ⋆
          (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
    intro n; induction n with
    | zero =>
      intro _; refine ⟨st0, bs0, .refl (cfg := bao1xCfg) st0, rfl, hPc, hSp, hS0, hS1, hS2,
        hS3, hS4, hS5, hS6, rfl, hVbs0, ?_⟩
      simpa only [Nat.not_lt_zero, ↓reduceIte] using hMem
    | succ k ih =>
      intro hk
      obtain ⟨uk, bsk, hbk, hlk, hpk, hsp, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hvbk, hmk⟩ :=
        ih (by omega)
      have hlt : k < 9 := by omega
      rw [ite_eq_left hlt] at hpk
      obtain ⟨uk1, bsk1, hst, hls, hp1, hsp', hs0', hs1', hs2', hs3', hs4', hs5', hs6', hs7',
              hvbk1, hmk'⟩ :=
        subl_l2_step env uk frame spBase buf pOut bsk
          (fun j => if j < k then outArr j else diffArr j) (sublCarry diffArr uf k) uf k hlt
          hULt hvbk hVb hpk hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hmk
      have hDk : (if k < k then outArr k else diffArr k) = diffArr k :=
        ite_eq_right (Nat.lt_irrefl k)
      have hCk1 : (sublCarry diffArr uf k).ushiftRight 29 +
          (if k < k then outArr k else diffArr k) +
          ((0#32 - (uf &&& 255#32)) &&& edL29 ⟨k, hlt⟩) =
          sublCarry diffArr uf (k + 1) := by
        rw [hDk]; dsimp only [sublCarry]; rw [dite_eq_left hlt]
      rw [hCk1] at hs6' hmk'
      rw [wordRegionV2_update_lt buf 9 k outArr diffArr] at hmk'
      exact ⟨uk1, bsk1, hbk.trans hst, hls.trans hlk, hp1, hsp', hs0', hs1', hs2', hs3', hs4',
        hs5', hs6', hs7'.trans hs7, hvbk1, hmk'⟩
  obtain ⟨w9, bs9, hb, hl, hp, hsp, _, _, hs2, _, _, _, _, hs7, hvb, hm⟩ := hGo 9 (by decide)
  rw [ite_eq_right (by decide : ¬(9 < 9))] at hp
  rw [wordRegionV2_congr_s1 buf 9 _ outArr (fun i hi => by simp [hi])] at hm
  exact ⟨w9, bs9, hb, hl, hp, hsp, hs2, hs7, hvb, hm⟩

private theorem wordRegionV2_valid_split_s1 {base : BitVec 32} {n1 n2 : Nat} {w : Nat → BitVec 32}
    (hN2 : 0 < n2) (hV : (CryptoRegionV2.word base (n1 + n2) w).Valid) :
    (CryptoRegionV2.word base n1 w).Valid ∧
    (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).Valid := by
  rcases hV with ⟨hAl, hFit⟩
  have h4n1 : (BitVec.ofNat 32 (4 * n1)).toNat = 4 * n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAdd : (base + BitVec.ofNat 32 (4 * n1)).toNat = base.toNat + 4 * n1 := by
    rw [BitVec.toNat_add, h4n1, Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨hAl, by omega⟩, by rw [hAdd]; omega, by rw [hAdd]; omega⟩

private theorem wordRegionV2_merge_s1 (base : BitVec 32) (n1 n2 : Nat)
    (w1 w2 : Nat → BitVec 32) (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    let w : Nat → BitVec 32 := fun i => if i < n1 then w1 i else w2 (i - n1)
    (CryptoRegionV2.word base n1 w1).asSep ⋆
      (CryptoRegionV2.word (base + BitVec.ofNat 32 (4 * n1)) n2 w2).asSep =
    (CryptoRegionV2.word base (n1 + n2) w).asSep := by
  intro w; rw [wordRegionV2_split_at base n1 n2 w hSz]; congr 1
  · unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
    congr 2; apply flatMap_congr_s1; intro i hi; rw [List.mem_range] at hi
    dsimp only [w]; rw [ite_eq_left hi]
  · unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; dsimp only
    congr 2; apply flatMap_congr_s1; intro i _
    dsimp only [w]; rw [ite_eq_right (by omega : ¬(n1 + i < n1)), Nat.add_sub_cancel_left]



private structure SubLPreCkpt where
  pc : BitVec 32
  sp : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  ra : BitVec 32
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s5 : BitVec 32
  saved : SubLCal8
  r0b : BitVec 32
  r0s : Nat
  r0w : Bool
  rest : CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2

/-- **Universal Machine-Code Correctness of `Scalar29::sub_l` (`0x6000_df36`, `<= std3`):**
Directly on `bao1x-boot0.img` under `Boot0Steps`, for ANY valid `96`-byte (`24`-word) stack,
non-wrapping `36`-byte output buffer, `36`-byte input buffer with `∀ i < 9, (inW i).toNat < 2 ^ 29`,
and `.rodata` `L` slice at `0x6001_6980`, executes `Scalar29::sub_l` (incl. `memset`, 2×9-iter
loops, `subtle::black_box`, `memcpy`) with ZERO MMIO, restores `sp` & `s0..s6`, writes
`outW i = dalekScalarSubLSpec (fun j => inW j.val) i`, and satisfies
`scalar29Val out = if scalar29Val a < edL then scalar29Val a else scalar29Val a - edL`! -/
theorem bao1xBoot0_scalar29_sub_l_correct (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase pOut pIn ra : BitVec 32)
    (stackW outInit inW : Nat → BitVec 32)
    (hPc : st.mach.pc = pc64 0x6000_df36#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 96#32)
    (hA0 : st.mach.data.regs.get .a0 = pOut) (hA1 : st.mach.data.regs.get .a1 = pIn)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hStV : (CryptoRegionV2.word spBase 24 stackW).Valid)
    (hOutV : (CryptoRegionV2.word pOut 9 outInit).Valid) (hOutFit : pOut.toNat + 36 < 2 ^ 32)
    (hInV : (CryptoRegionV2.word pIn 9 inW).Valid)
    (hInBnd : ∀ i < 9, (inW i).toNat < 2 ^ 29)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 24 stackW).asSep ⋆
      (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
      (CryptoRegionV2.word pIn 9 inW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) :
    let a : Fin 9 → BitVec 32 := fun i => inW i.val
    ∃ (k : Nat) (st' : MmioState 32) (stackW' outW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 96#32 ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 24 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 9 outW).asSep ⋆
        (CryptoRegionV2.word pIn 9 inW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) ∧
      (∀ i : Fin 9, outW i.val = dalekScalarSubLSpec a i) ∧
      (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧
      scalar29Val (fun i => outW i.val) =
        if scalar29Val a < edL then scalar29Val a else scalar29Val a - edL := by
  intro a
  let subSp : BitVec 32 := spBase + 16#32
  let buf : BitVec 32 := subSp + 12#32
  have hSpEq : spBase + 96#32 = subSp + 80#32 := by dsimp only [subSp]; rw [BitVec.add_assoc]; rfl
  have hBuf36 : buf + 36#32 = subSp + 48#32 := by dsimp only [buf]; rw [BitVec.add_assoc]; rfl
  have hSt1 := wordRegionV2_valid_split_s1 (n1 := 4) (n2 := 20) (by decide) hStV
  have hV4 : (CryptoRegionV2.word spBase 4 stackW).Valid := hSt1.1
  have hV20 : (CryptoRegionV2.word subSp 20 (fun i => stackW (4 + i))).Valid := hSt1.2
  have hMem1 : st.mach.data.dmem =⋆
      (CryptoRegionV2.word subSp 20 (fun i => stackW (4 + i))).asSep ⋆
      ((CryptoRegionV2.word spBase 4 stackW).asSep ⋆ (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
       (CryptoRegionV2.word pIn 9 inW).asSep ⋆
       (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
    rw [wordRegionV2_split_at spBase 4 20 stackW (by decide)] at hMem
    exact sep_ac_s1 (by ac_rfl) hMem
  let sw0 : Nat → BitVec 32 := fun i => stackW (4 + i)
  let mPre : CryptoMemV2 := ⟨.word subSp 20 sw0, .empty, .empty, .empty, .empty, .empty⟩
  let rPre := mkCryptoRegsV2 st.mach.data.regs
    [(.sp, .ptr 0 subSp 80#32), (.a0, .val pOut), (.a1, .val pIn), (.ra, .val ra)]
  have hAgPre : rPre.agrees mPre st.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans hSpEq, rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, hA1, trivial⟩
    · exact ⟨by simp, hRa, trivial⟩
  let sumPre (s : CryptoSymStateV2) : SubLPreCkpt :=
    let w := match s.mem.r0 with | .word _ _ f => f | _ => sw0
    { pc := s.pc, sp := (s.regs.get .sp).eval, a0 := (s.regs.get .a0).eval,
      a1 := (s.regs.get .a1).eval, a2 := (s.regs.get .a2).eval, ra := (s.regs.get .ra).eval,
      s0 := (s.regs.get .s0).eval, s1 := (s.regs.get .s1).eval, s2 := (s.regs.get .s2).eval,
      s5 := (s.regs.get .s5).eval,
      saved := { sp := w 19, s0 := w 18, s1 := w 17, s2 := w 16,
                 s3 := w 15, s4 := w 14, s5 := w 13, s6 := w 12, s7 := (s.regs.get .s7).eval },
      r0b := s.mem.r0.base, r0s := s.mem.r0.size,
      r0w := match s.mem.r0 with | .word _ _ _ => true | _ => false,
      rest := (s.mem.r1, s.mem.r2, s.mem.r3, s.mem.r4, s.mem.r5) }
  let expPre : SubLPreCkpt :=
    { pc := 0x6001_3dfc#32, sp := subSp + 0#32, a0 := subSp + (0#32 + 12#32), a1 := 0#32,
      a2 := 36#32, ra := 0x6000_df64#32, s0 := subSp + (0#32 + 12#32), s1 := 0#32 + pIn,
      s2 := 0#32 + pOut, s5 := SCALAR_M29,
      saved := { sp := ra, s0 := st.mach.data.regs.X8, s1 := st.mach.data.regs.X9,
                 s2 := st.mach.data.regs.X18, s3 := st.mach.data.regs.X19,
                 s4 := st.mach.data.regs.X20, s5 := st.mach.data.regs.X21,
                 s6 := st.mach.data.regs.X22, s7 := st.mach.data.regs.X23 },
      r0b := subSp, r0s := 80, r0w := true,
      rest := (.empty, .empty, .empty, .empty, .empty) }
  have hRunPre : (cryptoSymTraceV2 tr_subl_pre ⟨0x6000_df36#32, rPre, mPre⟩).map sumPre =
      some expPre := rfl
  obtain ⟨csP, stP, hBP, hLP, ⟨hPcP, hAgP, hMemP⟩, hCkP⟩ :=
    cryptoSymTraceV2_checkpoint env tr_subl_pre chk_subl_pre ⟨0x6000_df36#32, rPre, mPre⟩ _ st
      sumPre expPre ⟨hPc, hAgPre, cryptoMemV2_mk1_matches hV20 hMem1⟩ hRunPre
  have hPR0W : (match csP.mem.r0 with | .word _ _ _ => true | _ => false) = true :=
    congrArg SubLPreCkpt.r0w hCkP
  have hPR0B : csP.mem.r0.base = subSp := congrArg SubLPreCkpt.r0b hCkP
  have hPR0S : csP.mem.r0.size = 80 := congrArg SubLPreCkpt.r0s hCkP
  cases hr0 : csP.mem.r0 with
  | empty | wordTree _ _ _ _ | byte _ _ _ | rodata _ _ => rw [hr0] at hPR0W; cases hPR0W
  | word bp np swP =>
    rw [hr0] at hPR0B hPR0S; dsimp only [CryptoRegionV2.base, CryptoRegionV2.size] at hPR0B hPR0S
    subst bp; have hnp : np = 20 := by omega
    subst np
    have hMemPEq : csP.mem =
        CryptoMemV2.mk (.word subSp 20 swP) .empty .empty .empty .empty .empty := by
      have hRest := congrArg SubLPreCkpt.rest hCkP
      have h1 : csP.mem.r1 = .empty := congrArg Prod.fst hRest
      have h2 : csP.mem.r2 = .empty := congrArg (fun x => x.2.1) hRest
      have h3 : csP.mem.r3 = .empty := congrArg (fun x => x.2.2.1) hRest
      have h4 : csP.mem.r4 = .empty := congrArg (fun x => x.2.2.2.1) hRest
      have h5 : csP.mem.r5 = .empty := congrArg (fun x => x.2.2.2.2) hRest
      cases h : csP.mem; rw [h] at hr0 h1 h2 h3 h4 h5
      dsimp only at hr0 h1 h2 h3 h4 h5; rw [hr0, h1, h2, h3, h4, h5]
    rw [hMemPEq] at hMemP
    obtain ⟨hV20P, hSepP⟩ := cryptoMemV2_mk1_unmatch hMemP
    have hW0 : (match csP.mem.r0 with | .word _ _ f => f | _ => sw0) = swP := by rw [hr0]
    have hSwP : ∀ j, (match csP.mem.r0 with | .word _ _ f => f | _ => sw0) j = swP j :=
      fun j => congrFun hW0 j
    have hSv := congrArg SubLPreCkpt.saved hCkP
    have hS12 := (hSwP 12).symm.trans (congrArg SubLCal8.s6 hSv)
    have hS13 := (hSwP 13).symm.trans (congrArg SubLCal8.s5 hSv)
    have hS14 := (hSwP 14).symm.trans (congrArg SubLCal8.s4 hSv)
    have hS15 := (hSwP 15).symm.trans (congrArg SubLCal8.s3 hSv)
    have hS16 := (hSwP 16).symm.trans (congrArg SubLCal8.s2 hSv)
    have hS17 := (hSwP 17).symm.trans (congrArg SubLCal8.s1 hSv)
    have hS18 := (hSwP 18).symm.trans (congrArg SubLCal8.s0 hSv)
    have hS19 := (hSwP 19).symm.trans (congrArg SubLCal8.sp hSv)
    have hSpA := wordRegionV2_valid_split_s1 (n1 := 3) (n2 := 17) (by decide) hV20P
    have hSpB := wordRegionV2_valid_split_s1 (n1 := 9) (n2 := 8) (by decide) hSpA.2
    have hVBuf : (CryptoRegionV2.word buf 9 (fun i => swP (3 + i))).Valid := hSpB.1
    have hBufFit : buf.toNat + 36 < 2 ^ 32 := by
      have h1 := hSpA.2.2; change buf.toNat + 4 * 17 ≤ 2 ^ 32 at h1; omega
    have hSplit20 : (CryptoRegionV2.word subSp 20 swP).asSep =
        (CryptoRegionV2.word subSp 3 swP).asSep ⋆
        ((CryptoRegionV2.word buf 9 (fun i => swP (3 + i))).asSep ⋆
         (CryptoRegionV2.word (buf + 36#32) 8 (fun i => swP (3 + (9 + i)))).asSep) := by
      rw [wordRegionV2_split_at subSp 3 17 swP (by decide)]
      rw [wordRegionV2_split_at buf 9 8 (fun i => swP (3 + i)) (by decide)]
    have hMemMs : stP.mach.data.dmem =⋆
        (CryptoRegionV2.word buf 9 (fun i => swP (3 + i))).asSep ⋆
        ((CryptoRegionV2.word subSp 3 swP).asSep ⋆
         (CryptoRegionV2.word (buf + 36#32) 8 (fun i => swP (3 + (9 + i)))).asSep ⋆
         (CryptoRegionV2.word spBase 4 stackW).asSep ⋆ (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
         (CryptoRegionV2.word pIn 9 inW).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
      rw [hSplit20] at hSepP; exact sep_ac_s1 (by ac_rfl) hSepP
    obtain ⟨kMs, stM, hBMs, hLMs, hPcM, hCalM, hMemM⟩ := memset36_zero env stP _ buf 0x6000_df64#32
      (fun i => swP (3 + i))
      (hPcP.trans (congrArg pc64 (congrArg SubLPreCkpt.pc hCkP)))
      (((hAgP .a0).1.trans (congrArg SubLPreCkpt.a0 hCkP)).trans
        (by dsimp only [expPre, buf]; rw [BitVec.zero_add]))
      ((hAgP .a1).1.trans (congrArg SubLPreCkpt.a1 hCkP))
      ((hAgP .a2).1.trans (congrArg SubLPreCkpt.a2 hCkP))
      ((hAgP .ra).1.trans (congrArg SubLPreCkpt.ra hCkP))
      (by decide) hVBuf hBufFit hMemMs
    let mEmp : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
    let rL1i := mkCryptoRegsV2 stM.mach.data.regs [(.sp, .val subSp)]
    have hSpM : stM.mach.data.regs.get .sp = subSp :=
      (hCalM .sp (by simp)).trans
        (((hAgP .sp).1.trans (congrArg SubLPreCkpt.sp hCkP)).trans
          (by dsimp only [expPre]; rw [BitVec.add_zero]))
    have hS0M : stM.mach.data.regs.get .s0 = buf :=
      (hCalM .s0 (by simp)).trans
        (((hAgP .s0).1.trans (congrArg SubLPreCkpt.s0 hCkP)).trans
          (by dsimp only [expPre, buf]; rw [BitVec.zero_add]))
    have hS1M : stM.mach.data.regs.get .s1 = pIn :=
      (hCalM .s1 (by simp)).trans
        (((hAgP .s1).1.trans (congrArg SubLPreCkpt.s1 hCkP)).trans
          (by dsimp only [expPre]; rw [BitVec.zero_add]))
    have hS2M : stM.mach.data.regs.get .s2 = pOut :=
      (hCalM .s2 (by simp)).trans
        (((hAgP .s2).1.trans (congrArg SubLPreCkpt.s2 hCkP)).trans
          (by dsimp only [expPre]; rw [BitVec.zero_add]))
    have hS5M : stM.mach.data.regs.get .s5 = SCALAR_M29 :=
      (hCalM .s5 (by simp)).trans ((hAgP .s5).1.trans (congrArg SubLPreCkpt.s5 hCkP))
    have hS7M : stM.mach.data.regs.get .s7 = st.mach.data.regs.get .s7 :=
      (hCalM .s7 (by simp)).trans ((hAgP .s7).1.trans (congrArg SubLCal8.s7 hSv))
    have hAgL1i : rL1i.agrees mEmp stM.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp; exact ⟨by simp, hSpM, trivial⟩
    have hMEmpM : mEmp.Matches (Eq stM.mach.data.dmem) stM.mach.data.dmem :=
      cryptoMemV2_mk0_matches stM.mach.data.dmem
    obtain ⟨csI1, stI1, hBI1, hLI1, ⟨hPcI1, hAgI1, hMemI1⟩, hCkI1⟩ :=
      cryptoSymTraceV2_checkpoint env tr_subl_l1ini chk_subl_l1ini ⟨0x6000_df64#32, rL1i, mEmp⟩
        (Eq stM.mach.data.dmem) stM
        (fun s => (s.pc, (s.regs.get .a0).eval, (s.regs.get .a1).eval, (s.regs.get .s3).eval,
                   getCal8 s.regs, s.mem))
        (0x6000_df72#32, 0#32, BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF, subSp + 48#32,
         { rfCal8 stM.mach.data.regs with sp := subSp, s3 := subSp + 48#32 }, mEmp)
        ⟨hPcM, hAgL1i, hMEmpM⟩ rfl
    have hDmemI1 : stI1.mach.data.dmem = stM.mach.data.dmem := by
      have hMI1 : csI1.mem = mEmp := congrArg (fun x => x.2.2.2.2.2) hCkI1
      rw [hMI1] at hMemI1; exact cryptoMemV2_mk0_unmatch hMemI1
    have hMemL1 : stI1.mach.data.dmem =⋆
        (CryptoRegionV2.word buf 9 (fun _ => 0#32)).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆
        ((CryptoRegionV2.word subSp 3 swP).asSep ⋆
         (CryptoRegionV2.word (buf + 36#32) 8 (fun i => swP (3 + (9 + i)))).asSep ⋆
         (CryptoRegionV2.word spBase 4 stackW).asSep ⋆ (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
         frame) := by
      rw [hDmemI1]; exact sep_ac_s1 (by ac_rfl) hMemM
    have hC_I1 := congrArg (fun x => x.2.2.2.2.1) hCkI1
    have hPcL1_0 : stI1.mach.pc = pc64 0x6000_df72#32 :=
      hPcI1.trans (congrArg pc64 (congrArg Prod.fst hCkI1))
    have hA0_0 : stI1.mach.data.regs.get .a0 = 0#32 :=
      (hAgI1 .a0).1.trans (congrArg (fun x => x.2.1) hCkI1)
    have hA1_0 : stI1.mach.data.regs.get .a1 =
        (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * 0) := by
      rw [(hAgI1 .a1).1.trans (congrArg (fun x => x.2.2.1) hCkI1), Nat.mul_zero,
          show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero]
    have hS0_0 : stI1.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * 0) := by
      have h1 : stI1.mach.data.regs.get .s0 = buf :=
        ((hAgI1 .s0).1.trans (congrArg SubLCal8.s0 hC_I1)).trans hS0M
      rw [h1]; simp [BitVec.add_zero]
    have hS1_0 : stI1.mach.data.regs.get .s1 = pIn + BitVec.ofNat 32 (4 * 0) := by
      have h1 : stI1.mach.data.regs.get .s1 = pIn :=
        ((hAgI1 .s1).1.trans (congrArg SubLCal8.s1 hC_I1)).trans hS1M
      rw [h1]; simp [BitVec.add_zero]
    have hS2_0 : stI1.mach.data.regs.get .s2 = pOut :=
      ((hAgI1 .s2).1.trans (congrArg SubLCal8.s2 hC_I1)).trans hS2M
    have hS3_0 : stI1.mach.data.regs.get .s3 = buf + 36#32 :=
      ((hAgI1 .s3).1.trans (congrArg (fun x => x.2.2.2.1) hCkI1)).trans hBuf36.symm
    have hS5_0 : stI1.mach.data.regs.get .s5 = SCALAR_M29 :=
      ((hAgI1 .s5).1.trans (congrArg SubLCal8.s5 hC_I1)).trans hS5M
    have hSp_0 : stI1.mach.data.regs.get .sp = subSp :=
      (hAgI1 .sp).1.trans (congrArg SubLCal8.sp hC_I1)
    have hS7_0 : stI1.mach.data.regs.get .s7 = st.mach.data.regs.get .s7 :=
      ((hAgI1 .s7).1.trans (congrArg SubLCal8.s7 hC_I1)).trans hS7M
    obtain ⟨v9, hvAll, lvAll, vp9, va0_9, hS2V9, vs3_9, vs5_9, vs7_9, hSpV9, vm9⟩ :=
      subl_loop1_all env stI1 _ buf pIn pOut subSp inW hVBuf hInV
        hPcL1_0 hA0_0 hA1_0 hS0_0 hS1_0 hS2_0 hS3_0 hS5_0 hSp_0 hMemL1
    let b9v := sublBorrow inW 9
    let diffArr : Nat → BitVec 32 := fun i => sublBorrow inW (i + 1) &&& SCALAR_M29
    let rL2i := mkCryptoRegsV2 v9.mach.data.regs [(.sp, .val subSp), (.a0, .val b9v)]
    have hAgL2i : rL2i.agrees mEmp v9.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, hSpV9, trivial⟩
      · exact ⟨by simp, va0_9, trivial⟩
    have hMEmpV9 : mEmp.Matches (Eq v9.mach.data.dmem) v9.mach.data.dmem :=
      cryptoMemV2_mk0_matches v9.mach.data.dmem
    obtain ⟨csI2, stI2, hBI2, hLI2, ⟨hPcI2, hAgI2, hMemI2⟩, hCkI2⟩ :=
      cryptoSymTraceV2_checkpoint env tr_subl_l2ini chk_subl_l2ini ⟨0x6000_df8c#32, rL2i, mEmp⟩
        (Eq v9.mach.data.dmem) v9
        (fun s => (s.pc, (s.regs.get .sp).eval, (s.regs.get .s0).eval, (s.regs.get .s1).eval,
                   (s.regs.get .s2).eval, (s.regs.get .s3).eval, (s.regs.get .s4).eval,
                   (s.regs.get .s5).eval, (s.regs.get .s6).eval, (s.regs.get .s7).eval, s.mem))
        (0x6000_df9c#32, subSp, subSp + 12#32, BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF,
         v9.mach.data.regs.X18, v9.mach.data.regs.X19, b9v.ushiftRight 31, v9.mach.data.regs.X21,
         0#32, v9.mach.data.regs.X23, mEmp) ⟨vp9, hAgL2i, hMEmpV9⟩ rfl
    have hDmemI2 : stI2.mach.data.dmem = v9.mach.data.dmem := by
      have hMI2 : csI2.mem = mEmp := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hCkI2
      rw [hMI2] at hMemI2; exact cryptoMemV2_mk0_unmatch hMemI2
    obtain ⟨bs0, hVbs0, hW4B16⟩ := word4_to_byte16 spBase stackW hV4
    let frameL2 : Mem 32 → Prop :=
      (CryptoRegionV2.word subSp 3 swP).asSep ⋆
      (CryptoRegionV2.word (buf + 36#32) 8 (fun i => swP (3 + (9 + i)))).asSep ⋆
      (CryptoRegionV2.word pOut 9 outInit).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆ frame
    have hMemL2 : stI2.mach.data.dmem =⋆
        (CryptoRegionV2.byte spBase 16 bs0).asSep ⋆
        (CryptoRegionV2.word buf 9 diffArr).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frameL2 := by
      rw [hDmemI2]; rw [hW4B16] at vm9; dsimp only [frameL2, diffArr]
      exact sep_ac_s1 (by ac_rfl) vm9
    have hULt : (b9v.ushiftRight 31).toNat < 256 := by
      rw [bv32_ushr_toNat]; have := b9v.isLt; omega
    have hPcL2_0 : stI2.mach.pc = pc64 0x6000_df9c#32 :=
      hPcI2.trans (congrArg pc64 (congrArg Prod.fst hCkI2))
    have hSpL2_0 : stI2.mach.data.regs.get .sp = spBase + 16#32 :=
      (hAgI2 .sp).1.trans (congrArg (fun x => x.2.1) hCkI2)
    have hS0L2_0 : stI2.mach.data.regs.get .s0 = buf + BitVec.ofNat 32 (4 * 0) := by
      rw [(hAgI2 .s0).1.trans (congrArg (fun x => x.2.2.1) hCkI2)]; simp [buf, BitVec.add_zero]
    have hS1L2_0 : stI2.mach.data.regs.get .s1 =
        (BOOT0_START + BitVec.ofNat 32 RODATA_BASEPOINT_L_OFF) + BitVec.ofNat 32 (4 * 0) := by
      rw [(hAgI2 .s1).1.trans (congrArg (fun x => x.2.2.2.1) hCkI2)]; simp [BitVec.add_zero]
    have hS2L2_0 : stI2.mach.data.regs.get .s2 = pOut :=
      ((hAgI2 .s2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCkI2)).trans hS2V9
    have hS3L2_0 : stI2.mach.data.regs.get .s3 = buf + 36#32 :=
      ((hAgI2 .s3).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCkI2)).trans vs3_9
    have hS4L2_0 : stI2.mach.data.regs.get .s4 = b9v.ushiftRight 31 :=
      (hAgI2 .s4).1.trans (congrArg (fun x => x.2.2.2.2.2.2.1) hCkI2)
    have hS5L2_0 : stI2.mach.data.regs.get .s5 = SCALAR_M29 :=
      ((hAgI2 .s5).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.1) hCkI2)).trans vs5_9
    have hS6L2_0 : stI2.mach.data.regs.get .s6 = 0#32 :=
      (hAgI2 .s6).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hCkI2)
    obtain ⟨w9, bs9, hwAll, lwAll, wp9, wsp9, ws2_9, ws7_9, vb9, wm9⟩ :=
      subl_loop2_all env stI2 frameL2 spBase buf pOut (b9v.ushiftRight 31) bs0 diffArr hULt
        hVbs0 hVBuf hPcL2_0 hSpL2_0 hS0L2_0 hS1L2_0 hS2L2_0 hS3L2_0 hS4L2_0 hS5L2_0 hS6L2_0 hMemL2
    let rPost := mkCryptoRegsV2 w9.mach.data.regs [(.sp, .val subSp), (.s2, .val pOut)]
    have hAgPost : rPost.agrees mEmp w9.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp, wsp9, trivial⟩
      · exact ⟨by simp, ws2_9, trivial⟩
    have hMEmpW9 : mEmp.Matches (Eq w9.mach.data.dmem) w9.mach.data.dmem :=
      cryptoMemV2_mk0_matches w9.mach.data.dmem
    obtain ⟨csPo, stPo, hBPo, hLPo, ⟨hPcPo, hAgPo, hMemPo⟩, hCkPo⟩ :=
      cryptoSymTraceV2_checkpoint env tr_subl_post1 chk_subl_post1 ⟨0x6000_dfcc#32, rPost, mEmp⟩
        (Eq w9.mach.data.dmem) w9
        (fun s => (s.pc, (s.regs.get .sp).eval, (s.regs.get .a0).eval, (s.regs.get .a1).eval,
                   (s.regs.get .a2).eval, (s.regs.get .ra).eval, (s.regs.get .s7).eval, s.mem))
        (0x6001_3df4#32, subSp, 0#32 + pOut, subSp + 12#32, 36#32, 0x6000_dfdc#32,
         w9.mach.data.regs.X23, mEmp)
        ⟨wp9, hAgPost, hMEmpW9⟩ rfl
    have hDmemPo : stPo.mach.data.dmem = w9.mach.data.dmem := by
      have hMPo : csPo.mem = mEmp := congrArg (fun x => x.2.2.2.2.2.2.2) hCkPo
      rw [hMPo] at hMemPo; exact cryptoMemV2_mk0_unmatch hMemPo
    obtain ⟨sw4, hVsw4, hB16W4⟩ := byte16_to_word4 spBase bs9 hV4.1 vb9
    let outW : Nat → BitVec 32 :=
      fun i => if hi : i < 9 then dalekScalarSubLSpec a ⟨i, hi⟩ else 0#32
    have hOutEqBuf : (CryptoRegionV2.word buf 9
        (fun i => sublCarry diffArr (b9v.ushiftRight 31) (i + 1) &&& SCALAR_M29)).asSep =
        (CryptoRegionV2.word buf 9 outW).asSep := by
      apply wordRegionV2_congr_s1; intro i hi
      dsimp only [outW]; rw [dite_eq_left hi]; exact subl_iter_eq_spec inW ⟨i, hi⟩
    have hMemMc : stPo.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 sw4).asSep ⋆ (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
        (CryptoRegionV2.word buf 9 outW).asSep ⋆
        ((CryptoRegionV2.word subSp 3 swP).asSep ⋆
         (CryptoRegionV2.word (buf + 36#32) 8 (fun i => swP (3 + (9 + i)))).asSep ⋆
         (CryptoRegionV2.word pIn 9 inW).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
      rw [hDmemPo]; rw [hB16W4, hOutEqBuf] at wm9; dsimp only [frameL2] at wm9
      exact sep_ac_s1 (by ac_rfl) wm9
    obtain ⟨kMc, stMc, sw4', hBMc, hLMc, hPcMc, hCalMc, hMemMc'⟩ :=
      memcpy36_aligned env stPo _ spBase pOut buf 0x6000_dfdc#32 sw4 outInit outW
        (hPcPo.trans (congrArg pc64 (congrArg Prod.fst hCkPo)))
        ((hAgPo .sp).1.trans (congrArg (fun x => x.2.1) hCkPo))
        (((hAgPo .a0).1.trans (congrArg (fun x => x.2.2.1) hCkPo)).trans (BitVec.zero_add pOut))
        ((hAgPo .a1).1.trans (congrArg (fun x => x.2.2.2.1) hCkPo))
        ((hAgPo .a2).1.trans (congrArg (fun x => x.2.2.2.2.1) hCkPo))
        ((hAgPo .ra).1.trans (congrArg (fun x => x.2.2.2.2.2.1) hCkPo))
        (by decide) hVsw4 hOutV hVBuf hOutFit hMemMc
    let sw17' : Nat → BitVec 32 := fun i => if i < 9 then outW i else swP (3 + (9 + (i - 9)))
    let sw20' : Nat → BitVec 32 := fun i => if i < 3 then swP i else sw17' (i - 3)
    have hMrg20 : (CryptoRegionV2.word subSp 3 swP).asSep ⋆
        ((CryptoRegionV2.word buf 9 outW).asSep ⋆
         (CryptoRegionV2.word (buf + 36#32) 8 (fun i => swP (3 + (9 + i)))).asSep) =
        (CryptoRegionV2.word subSp 20 sw20').asSep := by
      rw [wordRegionV2_merge_s1 buf 9 8 outW (fun i => swP (3 + (9 + i))) (by decide)]
      exact wordRegionV2_merge_s1 subSp 3 17 swP sw17' (by decide)
    have hMemEp : stMc.mach.data.dmem =⋆
        (CryptoRegionV2.word subSp 20 sw20').asSep ⋆
        ((CryptoRegionV2.word spBase 4 sw4').asSep ⋆ (CryptoRegionV2.word pOut 9 outW).asSep ⋆
         (CryptoRegionV2.word pIn 9 inW).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame) := by
      rw [← hMrg20]; exact sep_ac_s1 (by ac_rfl) hMemMc'
    let mEp : CryptoMemV2 := ⟨.word subSp 20 sw20', .empty, .empty, .empty, .empty, .empty⟩
    let rEp := mkCryptoRegsV2 stMc.mach.data.regs [(.sp, .ptr 0 subSp 0#32)]
    have hAgEp : rEp.agrees mEp stMc.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp; simp at hp; subst hp
      exact ⟨by simp, (by
        dsimp only [RVal.eval]; rw [BitVec.add_zero]
        exact (hCalMc .sp (by simp)).trans
          ((hAgPo .sp).1.trans (congrArg (fun x => x.2.1) hCkPo))), rfl⟩
    obtain ⟨csEp, stEp, hBEp, hLEp, ⟨hPcEp, hAgEp', hMemEp'⟩, hCkEp⟩ :=
      cryptoSymTraceV2_checkpoint env tr_subl_epil chk_subl_epil ⟨0x6000_dfdc#32, rEp, mEp⟩ _ stMc
        (fun s => (s.pc, (s.regs.get .ra).eval, getCal8 s.regs, s.mem))
        (0x6000_dfee#32, sw20' 19,
         { sp := subSp + (0#32 + 80#32), s0 := sw20' 18, s1 := sw20' 17, s2 := sw20' 16,
           s3 := sw20' 15, s4 := sw20' 14, s5 := sw20' 13, s6 := sw20' 12,
           s7 := stMc.mach.data.regs.X23 }, mEp)
        ⟨hPcMc, hAgEp, cryptoMemV2_mk1_matches hV20P hMemEp⟩ rfl
    obtain ⟨stRet, hRet, hLRet, hPcRet, hRRet, hDRet⟩ := boot0Step_ret env
      (hPcEp.trans (congrArg pc64 (congrArg Prod.fst hCkEp)))
      (((hAgEp' .ra).1.trans (congrArg (fun x => x.2.1) hCkEp)).trans hS19) hRaAl dec_subl_ret
    let stackW' : Nat → BitVec 32 := fun i => if i < 4 then sw4' i else sw20' (i - 4)
    have hMemFin : stRet.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 24 stackW').asSep ⋆
        (CryptoRegionV2.word pOut 9 outW).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
        (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep ⋆ frame := by
      rw [hDRet]; have he : csEp.mem = mEp := congrArg (fun x => x.2.2.2) hCkEp; rw [he] at hMemEp'
      have hU := (cryptoMemV2_mk1_unmatch hMemEp').2
      rw [← wordRegionV2_merge_s1 spBase 4 20 sw4' sw20' (by decide)]
      exact sep_ac_s1 (by ac_rfl) hU
    have hAlg := dalekScalarSubLSpec_sound a (fun i => hInBnd i.val i.isLt)
    have hOutSpec : ∀ i : Fin 9, outW i.val = dalekScalarSubLSpec a i := fun i => by
      dsimp only [outW]; rw [dite_eq_left i.isLt]
    have hCEp := congrArg (fun x => x.2.2.1) hCkEp
    refine ⟨_, stRet, stackW', outW,
      (((((hBP.trans hBMs).trans hBI1).trans hvAll).trans hBI2).trans hwAll).trans
        ((hBPo.trans hBMc).trans (hBEp.trans (step1 hRet))),
      by rw [hLRet, hLEp, hLMc, hLPo, lwAll, hLI2, lvAll, hLI1, hLMs, hLP],
      hPcRet,
      by rw [hRRet, (hAgEp' .sp).1.trans (congrArg SubLCal8.sp hCEp), BitVec.zero_add, ← hSpEq],
      ?_, hMemFin, hOutSpec,
      fun i hi => by rw [hOutSpec ⟨i, hi⟩]; exact hAlg.1 ⟨i, hi⟩,
      by rw [show (fun i : Fin 9 => outW i.val) = dalekScalarSubLSpec a from funext hOutSpec]
         exact hAlg.2⟩
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hRRet]; exact ((hAgEp' .s0).1.trans (congrArg SubLCal8.s0 hCEp)).trans hS18
    · rw [hRRet]; exact ((hAgEp' .s1).1.trans (congrArg SubLCal8.s1 hCEp)).trans hS17
    · rw [hRRet]; exact ((hAgEp' .s2).1.trans (congrArg SubLCal8.s2 hCEp)).trans hS16
    · rw [hRRet]; exact ((hAgEp' .s3).1.trans (congrArg SubLCal8.s3 hCEp)).trans hS15
    · rw [hRRet]; exact ((hAgEp' .s4).1.trans (congrArg SubLCal8.s4 hCEp)).trans hS14
    · rw [hRRet]; exact ((hAgEp' .s5).1.trans (congrArg SubLCal8.s5 hCEp)).trans hS13
    · rw [hRRet]; exact ((hAgEp' .s6).1.trans (congrArg SubLCal8.s6 hCEp)).trans hS12
    · rw [hRRet, (hAgEp' .s7).1.trans (congrArg SubLCal8.s7 hCEp)]
      exact (hCalMc .s7 (by simp)).trans (((hAgPo .s7).1.trans
        (congrArg (fun x => x.2.2.2.2.2.2.1) hCkPo)).trans (ws7_9.trans
          (((hAgI2 .s7).1.trans (congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hCkI2)).trans
            (vs7_9.trans hS7_0))))

/-- **Compositional `CryptoCallSpec` for `Scalar29::sub_l` (`0x6000_df36`, `24` stack words):** -/
@[expose] def scalar29SubLCallSpec (env : MmioEnv 32) : CryptoCallSpec env 0x6000_df36#32 where
  Pre rf P := ∃ (spBase pOut pIn : BitVec 32) (stackW outInit inW : Nat → BitVec 32),
    rf.get .sp = spBase + 96#32 ∧ rf.get .a0 = pOut ∧ rf.get .a1 = pIn ∧
    (CryptoRegionV2.word spBase 24 stackW).Valid ∧
    (CryptoRegionV2.word pOut 9 outInit).Valid ∧ pOut.toNat + 36 < 2 ^ 32 ∧
    (CryptoRegionV2.word pIn 9 inW).Valid ∧ (∀ i < 9, (inW i).toNat < 2 ^ 29) ∧
    P = ((CryptoRegionV2.word spBase 24 stackW).asSep ⋆
         (CryptoRegionV2.word pOut 9 outInit).asSep ⋆
         (CryptoRegionV2.word pIn 9 inW).asSep ⋆
         (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep)
  Post rf rf' Q :=
    rf'.get .sp = rf.get .sp ∧
    (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7], rf'.get r = rf.get r) ∧
    ∃ (spBase : BitVec 32) (stackW' outW inW : Nat → BitVec 32),
      rf.get .sp = spBase + 96#32 ∧
      Q = ((CryptoRegionV2.word spBase 24 stackW').asSep ⋆
           (CryptoRegionV2.word (rf.get .a0) 9 outW).asSep ⋆
           (CryptoRegionV2.word (rf.get .a1) 9 inW).asSep ⋆
           (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep) ∧
      (∀ i < 9, (outW i).toNat < 2 ^ 29) ∧
      scalar29Val (fun i => outW i.val) =
        if scalar29Val (fun i => inW i.val) < edL then scalar29Val (fun i => inW i.val)
        else scalar29Val (fun i => inW i.val) - edL
  sound st P frame ra hPc hRa hAl hMem hPre := by
    rcases hPre with ⟨spBase, pOut, pIn, stackW, outInit, inW,
      hSp, hA0, hA1, hStV, hOutV, hOutFit, hInV, hInBnd, hPEq⟩
    rw [hPEq] at hMem
    obtain ⟨k, st', stackW', outW, hB, hL, hPc', hSp', hCal, hMem', _, hOutLt, hVal⟩ :=
      bao1xBoot0_scalar29_sub_l_correct env st frame spBase pOut pIn ra stackW outInit inW
        hPc hSp hA0 hA1 hRa hAl hStV hOutV hOutFit hInV hInBnd
        (by simpa only [Std.ExtHashMap.sep_assoc] using hMem)
    refine ⟨k, st',
      (CryptoRegionV2.word spBase 24 stackW').asSep ⋆
      (CryptoRegionV2.word pOut 9 outW).asSep ⋆ (CryptoRegionV2.word pIn 9 inW).asSep ⋆
      (CryptoRegionV2.rodata RODATA_BASEPOINT_L_OFF 36).asSep,
      hB, hL, hPc', by simpa only [Std.ExtHashMap.sep_assoc] using hMem',
      hSp'.trans hSp.symm, hCal, spBase, stackW', outW, inW, hSp,
      by rw [hA0, hA1], hOutLt, hVal⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.dalekScalarSubLSpec_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dalekScalarSubLSpec_sound

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_scalar29_sub_l_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_scalar29_sub_l_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
