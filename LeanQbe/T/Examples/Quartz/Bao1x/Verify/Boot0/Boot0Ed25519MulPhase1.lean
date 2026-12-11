/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CodeProof

/-!
# Phase-2B Tier 2B (Part 1): `FieldElement2625::mul` Algebra & Phase-1 Product Spill Proof
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519MulPhase1`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-`omega`-on-255-bit-sums:
1. Pure algebraic specification (`fe2625MulProd`, `dalekMulRawSpec`), limb bound `< 2^63`
   (`dalekMulRawSpec_lt_2_63`), exact mod-`p25519` congruence (`dalekMulRawSpec_mod_p25519` via
   `Boot0CryptoSymV2.fe2625_shift_mul`), and `2^63` generalization of `dalekReduceSpec`
   (`dalekReduceSpec63`, `dalekReduceSpec63_mod_p25519`).
2. Phase 1 of `FieldElement2625::mul` (`0x6000_f630..0x6000_fc78`, `437` branchless RV32IMAC
   insns chained in 5 `<= 90`-insn sub-traces, zero `maxRecDepth` bumps): saves `ra, s0..s11, a0`,
   loads `a_0..a_9` & `b_0..b_9`, computes all `100` 64-bit `(mul, mulhu)` products into the
   depth-4 `WordTree4` stack + `19` live registers, and re-abstracts all `200` product halves
   cleanly into `u64Lo (fe2625MulProd a b i j)` and `u64Hi (fe2625MulProd a b i j)`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Pure Algebraic Spec, `< 2^63` Limb Bounds, & Mod-`p25519` Congruence -/

/-- Left 32-bit multiplier for product `(i, j)` in `FieldElement2625::mul` (`2 * a_i` odd×odd). -/
@[expose] def mulFactorA (a : Fin 10 → BitVec 32) (i j : Fin 10) : BitVec 32 :=
  if i.val % 2 = 1 ∧ j.val % 2 = 1 then a i <<< 1 else a i

/-- Right 32-bit multiplier for product `(i, j)` in `FieldElement2625::mul` (`19 * b_j` on wrap). -/
@[expose] def mulFactorB (b : Fin 10 → BitVec 32) (i j : Fin 10) : BitVec 32 :=
  if i.val + j.val < 10 then b j else b j * 19#32

/-- Exact 64-bit partial product `P(i, j)` computed in Phase 1 of `FieldElement2625::mul`. -/
@[expose] def fe2625MulProd (a b : Fin 10 → BitVec 32) (i j : Fin 10) : BitVec 64 :=
  (mulFactorA a i j).zeroExtend 64 * (mulFactorB b i j).zeroExtend 64

/-- Helper: `Fin 10` literal constructor without proof clutter. -/
abbrev f10 (n : Nat) (h : n < 10 := by decide) : Fin 10 := ⟨n, h⟩

/-- Exact unreduced 10-limb 64-bit product computed by `FieldElement2625::mul` before calling
`fe2625_reduce`: limb `k` sums all `10` `fe2625MulProd a b i j` with `(i + j) % 10 = k`. -/
@[expose] def dalekMulRawSpec (a b : Fin 10 → BitVec 32) (k : Fin 10) : BitVec 64 :=
  let P := fe2625MulProd a b
  match k.val with
  | 0 => P (f10 0) (f10 0) + P (f10 1) (f10 9) + P (f10 2) (f10 8) + P (f10 3) (f10 7) +
         P (f10 4) (f10 6) + P (f10 5) (f10 5) + P (f10 6) (f10 4) + P (f10 7) (f10 3) +
         P (f10 8) (f10 2) + P (f10 9) (f10 1)
  | 1 => P (f10 0) (f10 1) + P (f10 1) (f10 0) + P (f10 2) (f10 9) + P (f10 3) (f10 8) +
         P (f10 4) (f10 7) + P (f10 5) (f10 6) + P (f10 6) (f10 5) + P (f10 7) (f10 4) +
         P (f10 8) (f10 3) + P (f10 9) (f10 2)
  | 2 => P (f10 0) (f10 2) + P (f10 1) (f10 1) + P (f10 2) (f10 0) + P (f10 3) (f10 9) +
         P (f10 4) (f10 8) + P (f10 5) (f10 7) + P (f10 6) (f10 6) + P (f10 7) (f10 5) +
         P (f10 8) (f10 4) + P (f10 9) (f10 3)
  | 3 => P (f10 0) (f10 3) + P (f10 1) (f10 2) + P (f10 2) (f10 1) + P (f10 3) (f10 0) +
         P (f10 4) (f10 9) + P (f10 5) (f10 8) + P (f10 6) (f10 7) + P (f10 7) (f10 6) +
         P (f10 8) (f10 5) + P (f10 9) (f10 4)
  | 4 => P (f10 0) (f10 4) + P (f10 1) (f10 3) + P (f10 2) (f10 2) + P (f10 3) (f10 1) +
         P (f10 4) (f10 0) + P (f10 5) (f10 9) + P (f10 6) (f10 8) + P (f10 7) (f10 7) +
         P (f10 8) (f10 6) + P (f10 9) (f10 5)
  | 5 => P (f10 0) (f10 5) + P (f10 1) (f10 4) + P (f10 2) (f10 3) + P (f10 3) (f10 2) +
         P (f10 4) (f10 1) + P (f10 5) (f10 0) + P (f10 6) (f10 9) + P (f10 7) (f10 8) +
         P (f10 8) (f10 7) + P (f10 9) (f10 6)
  | 6 => P (f10 0) (f10 6) + P (f10 1) (f10 5) + P (f10 2) (f10 4) + P (f10 3) (f10 3) +
         P (f10 4) (f10 2) + P (f10 5) (f10 1) + P (f10 6) (f10 0) + P (f10 7) (f10 9) +
         P (f10 8) (f10 8) + P (f10 9) (f10 7)
  | 7 => P (f10 0) (f10 7) + P (f10 1) (f10 6) + P (f10 2) (f10 5) + P (f10 3) (f10 4) +
         P (f10 4) (f10 3) + P (f10 5) (f10 2) + P (f10 6) (f10 1) + P (f10 7) (f10 0) +
         P (f10 8) (f10 9) + P (f10 9) (f10 8)
  | 8 => P (f10 0) (f10 8) + P (f10 1) (f10 7) + P (f10 2) (f10 6) + P (f10 3) (f10 5) +
         P (f10 4) (f10 4) + P (f10 5) (f10 3) + P (f10 6) (f10 2) + P (f10 7) (f10 1) +
         P (f10 8) (f10 0) + P (f10 9) (f10 9)
  | _ => P (f10 0) (f10 9) + P (f10 1) (f10 8) + P (f10 2) (f10 7) + P (f10 3) (f10 6) +
         P (f10 4) (f10 5) + P (f10 5) (f10 4) + P (f10 6) (f10 3) + P (f10 7) (f10 2) +
         P (f10 8) (f10 1) + P (f10 9) (f10 0)

/-- Exposed copy of `dalekReduceSpec` (`FieldElement2625::reduce`) for `< 2 ^ 63` limb bounds. -/
@[expose] def dalekReduceSpec63 (L : Fin 10 → BitVec 64) : Fin 10 → BitVec 32 :=
  let m26 : BitVec 64 := 0x03ffffff#64
  let m25 : BitVec 64 := 0x01ffffff#64
  let l0_0 := L (f10 0); let l1_0 := L (f10 1); let l2_0 := L (f10 2); let l3_0 := L (f10 3)
  let l4_0 := L (f10 4); let l5_0 := L (f10 5); let l6_0 := L (f10 6); let l7_0 := L (f10 7)
  let l8_0 := L (f10 8); let l9_0 := L (f10 9)
  let l0_1 := l0_0 &&& m26; let l1_1 := l1_0 + l0_0.ushiftRight 26
  let l4_1 := l4_0 &&& m26; let l5_1 := l5_0 + l4_0.ushiftRight 26
  let l1_2 := l1_1 &&& m25; let l2_1 := l2_0 + l1_1.ushiftRight 25
  let l5_2 := l5_1 &&& m25; let l6_1 := l6_0 + l5_1.ushiftRight 25
  let l2_2 := l2_1 &&& m26; let l3_1 := l3_0 + l2_1.ushiftRight 26
  let l6_2 := l6_1 &&& m26; let l7_1 := l7_0 + l6_1.ushiftRight 26
  let l3_2 := l3_1 &&& m25; let l4_2 := l4_1 + l3_1.ushiftRight 25
  let l7_2 := l7_1 &&& m25; let l8_1 := l8_0 + l7_1.ushiftRight 25
  let l4_3 := l4_2 &&& m26; let l5_3 := l5_2 + l4_2.ushiftRight 26
  let l8_2 := l8_1 &&& m26; let l9_1 := l9_0 + l8_1.ushiftRight 26
  let l9_2 := l9_1 &&& m25; let l0_2 := l0_1 + l9_1.ushiftRight 25 * 19#64
  let l0_3 := l0_2 &&& m26; let l1_3 := l1_2 + l0_2.ushiftRight 26
  fun i => match i.val with
  | 0 => u64Lo l0_3 | 1 => u64Lo l1_3 | 2 => u64Lo l2_2 | 3 => u64Lo l3_2 | 4 => u64Lo l4_3
  | 5 => u64Lo l5_3 | 6 => u64Lo l6_2 | 7 => u64Lo l7_2 | 8 => u64Lo l8_2 | _ => u64Lo l9_2

private theorem bv32_zext64_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (x.setWidth 64).toNat = x.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem u64Lo_toNat_p1 (x : BitVec 64) : (u64Lo x).toNat = x.toNat % 2 ^ 32 := by
  unfold u64Lo; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- Exact limb-bound admissibility predicate for `FieldElement2625::mul`:
`2 * Ba ≤ 2^32` (no 32-bit `2*a_i` overflow), `19 * Bb ≤ 2^32` (no 32-bit `19*b_j` overflow),
and `267 * (Ba * Bb) ≤ 2^63` (exact max per-limb coeff sum `267` fits strictly `< 2^63`,
covering `(2^27, 2^27)`, `(2^27, 3 * 2^26)`, `(3 * 2^26, 2^27)`, etc.). -/
@[expose] def Fe2625MulBoundsOk (Ba Bb : Nat) : Prop :=
  2 * Ba ≤ 2 ^ 32 ∧ 19 * Bb ≤ 2 ^ 32 ∧ 267 * (Ba * Bb) ≤ 2 ^ 63

/-- Exact scalar coefficient (`1, 2, 19,` or `38`) of partial product `(i, j)` in `mul`. -/
@[expose] def mulCoeff (i j : Fin 10) : Nat :=
  (if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1) * (if i.val + j.val < 10 then 1 else 19)

private theorem fe2625MulProd_toNat_gen (a b : Fin 10 → BitVec 32) {Ba Bb : Nat}
    (hOk : Fe2625MulBoundsOk Ba Bb)
    (hA : ∀ i : Fin 10, (a i).toNat < Ba) (hB : ∀ i : Fin 10, (b i).toNat < Bb)
    (i j : Fin 10) :
    (fe2625MulProd a b i j).toNat = mulCoeff i j * ((a i).toNat * (b j).toNat) ∧
    (fe2625MulProd a b i j).toNat < mulCoeff i j * (Ba * Bb) := by
  let odd2 : Nat := if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1
  let wrap : Nat := if i.val + j.val < 10 then 1 else 19
  have hai := hA i; have hbj := hB j
  rcases hOk with ⟨hBa32, hBb32, hProd63⟩
  have hFA : (mulFactorA a i j).toNat = odd2 * (a i).toNat := by
    unfold mulFactorA; dsimp only [odd2]
    by_cases h : i.val % 2 = 1 ∧ j.val % 2 = 1
    · rw [ite_eq_left h, ite_eq_left h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul]
  have hFB : (mulFactorB b i j).toNat = wrap * (b j).toNat := by
    unfold mulFactorB; dsimp only [wrap]
    by_cases h : i.val + j.val < 10
    · rw [ite_eq_left h, ite_eq_left h, Nat.one_mul]
    · rw [ite_eq_right h, ite_eq_right h, BitVec.toNat_mul]
      have h19 : (19#32 : BitVec 32).toNat = 19 := rfl
      rw [h19, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hOddPos : 0 < odd2 := by dsimp only [odd2]; split <;> omega
  have hWrapPos : 0 < wrap := by dsimp only [wrap]; split <;> omega
  have hCoeffLe : odd2 * wrap ≤ 267 := by
    have h1 : odd2 ≤ 2 := by dsimp only [odd2]; split <;> omega
    have h2 : wrap ≤ 19 := by dsimp only [wrap]; split <;> omega
    have := Nat.mul_le_mul h1 h2; omega
  have hProdLt : (odd2 * (a i).toNat) * (wrap * (b j).toNat) < (odd2 * wrap) * (Ba * Bb) := by
    have h1 : odd2 * (a i).toNat < odd2 * Ba := Nat.mul_lt_mul_of_pos_left hai hOddPos
    have h2 : wrap * (b j).toNat < wrap * Bb := Nat.mul_lt_mul_of_pos_left hbj hWrapPos
    have h3 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have h4 : (odd2 * Ba) * (wrap * Bb) = (odd2 * wrap) * (Ba * Bb) := by ac_rfl
    omega
  have hProdLt64 : (odd2 * (a i).toNat) * (wrap * (b j).toNat) < 2 ^ 64 := by
    have h1 := Nat.mul_le_mul_right (Ba * Bb) hCoeffLe
    have h2 : (odd2 * wrap) * (Ba * Bb) ≤ 2 ^ 63 := Nat.le_trans h1 hProd63
    omega
  have hEq : (fe2625MulProd a b i j).toNat = mulCoeff i j * ((a i).toNat * (b j).toNat) := by
    unfold fe2625MulProd mulCoeff; dsimp only [odd2, wrap] at hFA hFB hProdLt64 ⊢
    rw [BitVec.toNat_mul, bv32_zext64_toNat, bv32_zext64_toNat, hFA, hFB,
        Nat.mod_eq_of_lt hProdLt64]
    ac_rfl
  refine ⟨hEq, ?_⟩
  rw [hEq]; unfold mulCoeff
  have hRe : (odd2 * wrap) * ((a i).toNat * (b j).toNat) =
      (odd2 * (a i).toNat) * (wrap * (b j).toNat) := by ac_rfl
  change (odd2 * wrap) * ((a i).toNat * (b j).toNat) < (odd2 * wrap) * (Ba * Bb)
  rw [hRe]; exact hProdLt

private theorem bv64_add_step (u v : BitVec 64) {B : Nat} (hB : u.toNat + v.toNat < B)
    (hB64 : B ≤ 2 ^ 64) : (u + v).toNat = u.toNat + v.toNat ∧ (u + v).toNat < B := by
  have h : (u + v).toNat = u.toNat + v.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hB hB64)]
  exact ⟨h, h ▸ hB⟩

private theorem bv64_sum10_weighted (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 M : Nat)
    (h0 : x0.toNat < c0 * M) (h1 : x1.toNat < c1 * M) (h2 : x2.toNat < c2 * M)
    (h3 : x3.toNat < c3 * M) (h4 : x4.toNat < c4 * M) (h5 : x5.toNat < c5 * M)
    (h6 : x6.toNat < c6 * M) (h7 : x7.toNat < c7 * M) (h8 : x8.toNat < c8 * M)
    (h9 : x9.toNat < c9 * M)
    (hSum : (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9) * M ≤ 2 ^ 63) :
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9).toNat =
      x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat +
      x5.toNat + x6.toNat + x7.toNat + x8.toNat + x9.toNat ∧
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9).toNat < 2 ^ 63 := by
  have step : ∀ {u v : BitVec 64} {cu cv : Nat}, u.toNat < cu * M → v.toNat < cv * M →
      (cu + cv) * M ≤ 2 ^ 63 →
      (u + v).toNat = u.toNat + v.toNat ∧ (u + v).toNat < (cu + cv) * M := by
    intro u v cu cv hu hv hle
    have hlt : u.toNat + v.toNat < (cu + cv) * M := by
      rw [Nat.add_mul]; exact Nat.add_lt_add hu hv
    exact bv64_add_step u v hlt (Nat.le_trans hle (by decide))
  obtain ⟨e1, b1⟩ := step h0 h1 (Nat.le_trans (Nat.mul_le_mul_right M (by omega)) hSum)
  obtain ⟨e2, b2⟩ := step b1 h2 (Nat.le_trans (Nat.mul_le_mul_right M (by omega)) hSum)
  obtain ⟨e3, b3⟩ := step b2 h3 (Nat.le_trans (Nat.mul_le_mul_right M (by omega)) hSum)
  obtain ⟨e4, b4⟩ := step b3 h4 (Nat.le_trans (Nat.mul_le_mul_right M (by omega)) hSum)
  obtain ⟨e5, b5⟩ := step b4 h5 (Nat.le_trans (Nat.mul_le_mul_right M (by omega)) hSum)
  obtain ⟨e6, b6⟩ := step b5 h6 (Nat.le_trans (Nat.mul_le_mul_right M (by omega)) hSum)
  obtain ⟨e7, b7⟩ := step b6 h7 (Nat.le_trans (Nat.mul_le_mul_right M (by omega)) hSum)
  obtain ⟨e8, b8⟩ := step b7 h8 (Nat.le_trans (Nat.mul_le_mul_right M (by omega)) hSum)
  obtain ⟨e9, b9⟩ := step b8 h9 hSum
  refine ⟨?_, Nat.lt_of_lt_of_le b9 hSum⟩
  rw [e9, e8, e7, e6, e5, e4, e3, e2, e1]

/-- Generalized `< 2 ^ 63` bound for `dalekMulRawSpec a b` under `Fe2625MulBoundsOk Ba Bb`
(exact max limb coefficient sum `267`). -/
theorem dalekMulRawSpec_lt_2_63_gen (a b : Fin 10 → BitVec 32) {Ba Bb : Nat}
    (hOk : Fe2625MulBoundsOk Ba Bb)
    (hA : ∀ i : Fin 10, (a i).toNat < Ba) (hB : ∀ i : Fin 10, (b i).toNat < Bb)
    (k : Fin 10) : (dalekMulRawSpec a b k).toNat < 2 ^ 63 := by
  have hb := fun i j => (fe2625MulProd_toNat_gen a b hOk hA hB i j).2
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    exact (bv64_sum10_weighted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ba * Bb)
      (hb _ _) (hb _ _) (hb _ _) (hb _ _) (hb _ _)
      (hb _ _) (hb _ _) (hb _ _) (hb _ _) (hb _ _)
      (Nat.le_trans (Nat.mul_le_mul_right (Ba * Bb) (by decide)) hOk.2.2)).2

/-- Every unreduced output limb of `dalekMulRawSpec a b` fits strictly below `2 ^ 63` (zero 64-bit
overflow) for ALL inputs with `< 2 ^ 27` per limb! -/
theorem dalekMulRawSpec_lt_2_63 (a b : Fin 10 → BitVec 32)
    (hA : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) (hB : ∀ i : Fin 10, (b i).toNat < 2 ^ 27)
    (k : Fin 10) : (dalekMulRawSpec a b k).toNat < 2 ^ 63 :=
  dalekMulRawSpec_lt_2_63_gen a b ⟨by decide, by decide, by decide⟩ hA hB k

private theorem mod_add_congr {a1 a2 b1 b2 m : Nat}
    (ha : a1 % m = a2 % m) (hb : b1 % m = b2 % m) : (a1 + b1) % m = (a2 + b2) % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem prod_term_mod_p25519_gen (a b : Fin 10 → BitVec 32) {Ba Bb : Nat}
    (hOk : Fe2625MulBoundsOk Ba Bb)
    (hA : ∀ i : Fin 10, (a i).toNat < Ba) (hB : ∀ i : Fin 10, (b i).toNat < Bb)
    (i j : Fin 10) :
    let idx : Fin 10 := ⟨(i.val + j.val) % 10, Nat.mod_lt _ (by decide)⟩
    ((fe2625MulProd a b i j).toNat * 2 ^ feShift idx) % p25519 =
      (((a i).toNat * 2 ^ feShift i) * ((b j).toNat * 2 ^ feShift j)) % p25519 := by
  intro idx
  have hP := (fe2625MulProd_toNat_gen a b hOk hA hB i j).1
  have hS := fe2625_shift_mul i j
  rw [hP]; unfold mulCoeff
  have hL :
      ((if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1) *
       (if i.val + j.val < 10 then 1 else 19) * ((a i).toNat * (b j).toNat) * 2 ^ feShift idx) =
      ((a i).toNat * (b j).toNat) *
      (((if i.val % 2 = 1 ∧ j.val % 2 = 1 then 2 else 1) *
        (if i.val + j.val < 10 then 1 else 19)) * 2 ^ feShift idx) := by ac_rfl
  have hR :
      ((a i).toNat * 2 ^ feShift i) * ((b j).toNat * 2 ^ feShift j) =
      ((a i).toNat * (b j).toNat) * (2 ^ feShift i * 2 ^ feShift j) := by ac_rfl
  rw [hL, hR, Nat.mul_mod, ← hS, ← Nat.mul_mod]

private theorem sum10_mul_distrib (c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Nat) :
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) * c =
      x0 * c + x1 * c + x2 * c + x3 * c + x4 * c +
      x5 * c + x6 * c + x7 * c + x8 * c + x9 * c := by
  simp only [Nat.add_mul]

private theorem add10_reorder (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Nat) :
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) +
    (a5 + b5) + (a6 + b6) + (a7 + b7) + (a8 + b8) + (a9 + b9) =
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) +
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9) := by ac_rfl

/-- **Generalized Algebraic Congruence (`dalekMulRawSpec_mod_p25519_gen`, `<= std3`):**
For ALL 10-limb inputs satisfying `Fe2625MulBoundsOk Ba Bb`, `fe2625Val64 (dalekMulRawSpec a b)`
equals `fe2625Val a * fe2625Val b` modulo `p25519 = 2 ^ 255 - 19`! -/
theorem dalekMulRawSpec_mod_p25519_gen (a b : Fin 10 → BitVec 32) {Ba Bb : Nat}
    (hOk : Fe2625MulBoundsOk Ba Bb)
    (hA : ∀ i : Fin 10, (a i).toNat < Ba) (hB : ∀ i : Fin 10, (b i).toNat < Bb) :
    fe2625Val64 (dalekMulRawSpec a b) % p25519 =
      (fe2625Val a * fe2625Val b) % p25519 := by
  have hb := fun i j => (fe2625MulProd_toNat_gen a b hOk hA hB i j).2
  have hT := fun i j => prod_term_mod_p25519_gen a b hOk hA hB i j
  let A (i : Fin 10) : Nat := (a i).toNat * 2 ^ feShift i
  let B (j : Fin 10) : Nat := (b j).toNat * 2 ^ feShift j
  have hK : ∀ (k : Fin 10) (i0 j0 i1 j1 i2 j2 i3 j3 i4 j4 i5 j5 i6 j6 i7 j7 i8 j8 i9 j9 : Fin 10),
      (i0.val + j0.val) % 10 = k.val → (i1.val + j1.val) % 10 = k.val →
      (i2.val + j2.val) % 10 = k.val → (i3.val + j3.val) % 10 = k.val →
      (i4.val + j4.val) % 10 = k.val → (i5.val + j5.val) % 10 = k.val →
      (i6.val + j6.val) % 10 = k.val → (i7.val + j7.val) % 10 = k.val →
      (i8.val + j8.val) % 10 = k.val → (i9.val + j9.val) % 10 = k.val →
      mulCoeff i0 j0 + mulCoeff i1 j1 + mulCoeff i2 j2 + mulCoeff i3 j3 + mulCoeff i4 j4 +
        mulCoeff i5 j5 + mulCoeff i6 j6 + mulCoeff i7 j7 + mulCoeff i8 j8 + mulCoeff i9 j9 ≤ 267 →
      ((fe2625MulProd a b i0 j0 + fe2625MulProd a b i1 j1 + fe2625MulProd a b i2 j2 +
        fe2625MulProd a b i3 j3 + fe2625MulProd a b i4 j4 + fe2625MulProd a b i5 j5 +
        fe2625MulProd a b i6 j6 + fe2625MulProd a b i7 j7 + fe2625MulProd a b i8 j8 +
        fe2625MulProd a b i9 j9).toNat * 2 ^ feShift k) % p25519 =
      (A i0 * B j0 + A i1 * B j1 + A i2 * B j2 + A i3 * B j3 + A i4 * B j4 +
       A i5 * B j5 + A i6 * B j6 + A i7 * B j7 + A i8 * B j8 + A i9 * B j9) % p25519 := by
    intro k i0 j0 i1 j1 i2 j2 i3 j3 i4 j4 i5 j5 i6 j6 i7 j7 i8 j8 i9 j9
      e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 hCSum
    rw [(bv64_sum10_weighted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ba * Bb)
      (hb _ _) (hb _ _) (hb _ _) (hb _ _) (hb _ _)
      (hb _ _) (hb _ _) (hb _ _) (hb _ _) (hb _ _)
      (Nat.le_trans (Nat.mul_le_mul_right (Ba * Bb) hCSum) hOk.2.2)).1, sum10_mul_distrib]
    have ht : ∀ i j, (i.val + j.val) % 10 = k.val →
        ((fe2625MulProd a b i j).toNat * 2 ^ feShift k) % p25519 = (A i * B j) % p25519 := by
      intro i j he
      have hidx : (⟨(i.val + j.val) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = k := Fin.ext he
      simpa only [hidx] using hT i j
    exact mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr
      (mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr
        (ht i0 j0 e0) (ht i1 j1 e1)) (ht i2 j2 e2)) (ht i3 j3 e3)) (ht i4 j4 e4))
        (ht i5 j5 e5)) (ht i6 j6 e6)) (ht i7 j7 e7)) (ht i8 j8 e8)) (ht i9 j9 e9)
  have h0 := hK (f10 0) (f10 0) (f10 0) (f10 1) (f10 9) (f10 2) (f10 8) (f10 3) (f10 7)
    (f10 4) (f10 6) (f10 5) (f10 5) (f10 6) (f10 4) (f10 7) (f10 3) (f10 8) (f10 2) (f10 9) (f10 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h1 := hK (f10 1) (f10 0) (f10 1) (f10 1) (f10 0) (f10 2) (f10 9) (f10 3) (f10 8)
    (f10 4) (f10 7) (f10 5) (f10 6) (f10 6) (f10 5) (f10 7) (f10 4) (f10 8) (f10 3) (f10 9) (f10 2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h2 := hK (f10 2) (f10 0) (f10 2) (f10 1) (f10 1) (f10 2) (f10 0) (f10 3) (f10 9)
    (f10 4) (f10 8) (f10 5) (f10 7) (f10 6) (f10 6) (f10 7) (f10 5) (f10 8) (f10 4) (f10 9) (f10 3)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h3 := hK (f10 3) (f10 0) (f10 3) (f10 1) (f10 2) (f10 2) (f10 1) (f10 3) (f10 0)
    (f10 4) (f10 9) (f10 5) (f10 8) (f10 6) (f10 7) (f10 7) (f10 6) (f10 8) (f10 5) (f10 9) (f10 4)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h4 := hK (f10 4) (f10 0) (f10 4) (f10 1) (f10 3) (f10 2) (f10 2) (f10 3) (f10 1)
    (f10 4) (f10 0) (f10 5) (f10 9) (f10 6) (f10 8) (f10 7) (f10 7) (f10 8) (f10 6) (f10 9) (f10 5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h5 := hK (f10 5) (f10 0) (f10 5) (f10 1) (f10 4) (f10 2) (f10 3) (f10 3) (f10 2)
    (f10 4) (f10 1) (f10 5) (f10 0) (f10 6) (f10 9) (f10 7) (f10 8) (f10 8) (f10 7) (f10 9) (f10 6)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h6 := hK (f10 6) (f10 0) (f10 6) (f10 1) (f10 5) (f10 2) (f10 4) (f10 3) (f10 3)
    (f10 4) (f10 2) (f10 5) (f10 1) (f10 6) (f10 0) (f10 7) (f10 9) (f10 8) (f10 8) (f10 9) (f10 7)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h7 := hK (f10 7) (f10 0) (f10 7) (f10 1) (f10 6) (f10 2) (f10 5) (f10 3) (f10 4)
    (f10 4) (f10 3) (f10 5) (f10 2) (f10 6) (f10 1) (f10 7) (f10 0) (f10 8) (f10 9) (f10 9) (f10 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h8 := hK (f10 8) (f10 0) (f10 8) (f10 1) (f10 7) (f10 2) (f10 6) (f10 3) (f10 5)
    (f10 4) (f10 4) (f10 5) (f10 3) (f10 6) (f10 2) (f10 7) (f10 1) (f10 8) (f10 0) (f10 9) (f10 9)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have h9 := hK (f10 9) (f10 0) (f10 9) (f10 1) (f10 8) (f10 2) (f10 7) (f10 3) (f10 6)
    (f10 4) (f10 5) (f10 5) (f10 4) (f10 6) (f10 3) (f10 7) (f10 2) (f10 8) (f10 1) (f10 9) (f10 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hAll := mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr
    (mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr h0 h1) h2) h3) h4)
    h5) h6) h7) h8) h9
  have hLhs : fe2625Val64 (dalekMulRawSpec a b) =
      (dalekMulRawSpec a b (f10 0)).toNat * 2 ^ feShift (f10 0) +
      (dalekMulRawSpec a b (f10 1)).toNat * 2 ^ feShift (f10 1) +
      (dalekMulRawSpec a b (f10 2)).toNat * 2 ^ feShift (f10 2) +
      (dalekMulRawSpec a b (f10 3)).toNat * 2 ^ feShift (f10 3) +
      (dalekMulRawSpec a b (f10 4)).toNat * 2 ^ feShift (f10 4) +
      (dalekMulRawSpec a b (f10 5)).toNat * 2 ^ feShift (f10 5) +
      (dalekMulRawSpec a b (f10 6)).toNat * 2 ^ feShift (f10 6) +
      (dalekMulRawSpec a b (f10 7)).toNat * 2 ^ feShift (f10 7) +
      (dalekMulRawSpec a b (f10 8)).toNat * 2 ^ feShift (f10 8) +
      (dalekMulRawSpec a b (f10 9)).toNat * 2 ^ feShift (f10 9) := by
    unfold fe2625Val64; dsimp only [feShift]; simp only [Nat.pow_zero, Nat.mul_one]
  have hRhs : fe2625Val a * fe2625Val b =
      (A (f10 0) * B (f10 0) + A (f10 1) * B (f10 9) + A (f10 2) * B (f10 8) +
       A (f10 3) * B (f10 7) + A (f10 4) * B (f10 6) + A (f10 5) * B (f10 5) +
       A (f10 6) * B (f10 4) + A (f10 7) * B (f10 3) + A (f10 8) * B (f10 2) +
       A (f10 9) * B (f10 1)) +
      (A (f10 0) * B (f10 1) + A (f10 1) * B (f10 0) + A (f10 2) * B (f10 9) +
       A (f10 3) * B (f10 8) + A (f10 4) * B (f10 7) + A (f10 5) * B (f10 6) +
       A (f10 6) * B (f10 5) + A (f10 7) * B (f10 4) + A (f10 8) * B (f10 3) +
       A (f10 9) * B (f10 2)) +
      (A (f10 0) * B (f10 2) + A (f10 1) * B (f10 1) + A (f10 2) * B (f10 0) +
       A (f10 3) * B (f10 9) + A (f10 4) * B (f10 8) + A (f10 5) * B (f10 7) +
       A (f10 6) * B (f10 6) + A (f10 7) * B (f10 5) + A (f10 8) * B (f10 4) +
       A (f10 9) * B (f10 3)) +
      (A (f10 0) * B (f10 3) + A (f10 1) * B (f10 2) + A (f10 2) * B (f10 1) +
       A (f10 3) * B (f10 0) + A (f10 4) * B (f10 9) + A (f10 5) * B (f10 8) +
       A (f10 6) * B (f10 7) + A (f10 7) * B (f10 6) + A (f10 8) * B (f10 5) +
       A (f10 9) * B (f10 4)) +
      (A (f10 0) * B (f10 4) + A (f10 1) * B (f10 3) + A (f10 2) * B (f10 2) +
       A (f10 3) * B (f10 1) + A (f10 4) * B (f10 0) + A (f10 5) * B (f10 9) +
       A (f10 6) * B (f10 8) + A (f10 7) * B (f10 7) + A (f10 8) * B (f10 6) +
       A (f10 9) * B (f10 5)) +
      (A (f10 0) * B (f10 5) + A (f10 1) * B (f10 4) + A (f10 2) * B (f10 3) +
       A (f10 3) * B (f10 2) + A (f10 4) * B (f10 1) + A (f10 5) * B (f10 0) +
       A (f10 6) * B (f10 9) + A (f10 7) * B (f10 8) + A (f10 8) * B (f10 7) +
       A (f10 9) * B (f10 6)) +
      (A (f10 0) * B (f10 6) + A (f10 1) * B (f10 5) + A (f10 2) * B (f10 4) +
       A (f10 3) * B (f10 3) + A (f10 4) * B (f10 2) + A (f10 5) * B (f10 1) +
       A (f10 6) * B (f10 0) + A (f10 7) * B (f10 9) + A (f10 8) * B (f10 8) +
       A (f10 9) * B (f10 7)) +
      (A (f10 0) * B (f10 7) + A (f10 1) * B (f10 6) + A (f10 2) * B (f10 5) +
       A (f10 3) * B (f10 4) + A (f10 4) * B (f10 3) + A (f10 5) * B (f10 2) +
       A (f10 6) * B (f10 1) + A (f10 7) * B (f10 0) + A (f10 8) * B (f10 9) +
       A (f10 9) * B (f10 8)) +
      (A (f10 0) * B (f10 8) + A (f10 1) * B (f10 7) + A (f10 2) * B (f10 6) +
       A (f10 3) * B (f10 5) + A (f10 4) * B (f10 4) + A (f10 5) * B (f10 3) +
       A (f10 6) * B (f10 2) + A (f10 7) * B (f10 1) + A (f10 8) * B (f10 0) +
       A (f10 9) * B (f10 9)) +
      (A (f10 0) * B (f10 9) + A (f10 1) * B (f10 8) + A (f10 2) * B (f10 7) +
       A (f10 3) * B (f10 6) + A (f10 4) * B (f10 5) + A (f10 5) * B (f10 4) +
       A (f10 6) * B (f10 3) + A (f10 7) * B (f10 2) + A (f10 8) * B (f10 1) +
       A (f10 9) * B (f10 0)) := by
    have hAeq : fe2625Val a =
        A (f10 0) + A (f10 1) + A (f10 2) + A (f10 3) + A (f10 4) +
        A (f10 5) + A (f10 6) + A (f10 7) + A (f10 8) + A (f10 9) := by
      unfold fe2625Val; dsimp only [A, feShift]; simp only [Nat.pow_zero, Nat.mul_one]
    have hBeq : fe2625Val b =
        B (f10 0) + B (f10 1) + B (f10 2) + B (f10 3) + B (f10 4) +
        B (f10 5) + B (f10 6) + B (f10 7) + B (f10 8) + B (f10 9) := by
      unfold fe2625Val; dsimp only [B, feShift]; simp only [Nat.pow_zero, Nat.mul_one]
    rw [hAeq, hBeq]
    simp only [Nat.add_mul]; simp only [Nat.mul_add]
    have peel : ∀ (x y r1 r2 : Nat), x = y → r1 = r2 → x + r1 = y + r2 := fun _ _ _ _ h1 h2 => by
      rw [h1, h2]
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ ?_ (by ac_rfl)
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ ?_ (by ac_rfl)
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ ?_ (by ac_rfl)
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ ?_ (by ac_rfl)
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ ?_ (by ac_rfl)
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ ?_ (by ac_rfl)
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ ?_ (by ac_rfl)
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ ?_ (by ac_rfl)
    conv => rhs; rw [add10_reorder]
    apply peel _ _ _ _ (by ac_rfl) (by ac_rfl)
  rw [hLhs, hRhs]
  exact hAll

/-- **Pure Algebraic Congruence (`dalekMulRawSpec_mod_p25519`, `<= std3`):**
For ALL 10-limb inputs with `< 2 ^ 27` per limb, `fe2625Val64 (dalekMulRawSpec a b)` equals
`fe2625Val a * fe2625Val b` modulo `p25519 = 2 ^ 255 - 19`! -/
theorem dalekMulRawSpec_mod_p25519 (a b : Fin 10 → BitVec 32)
    (hA : ∀ i : Fin 10, (a i).toNat < 2 ^ 27) (hB : ∀ i : Fin 10, (b i).toNat < 2 ^ 27) :
    fe2625Val64 (dalekMulRawSpec a b) % p25519 =
      (fe2625Val a * fe2625Val b) % p25519 :=
  dalekMulRawSpec_mod_p25519_gen a b ⟨by decide, by decide, by decide⟩ hA hB

private theorem bv64_and_m26_toNat_p1 (x : BitVec 64) :
    (x &&& 0x03ffffff#64).toNat = x.toNat % 2 ^ 26 := by
  have hm : (0x03ffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 26 - 1) := rfl
  rw [hm, BitVec.toNat_and]
  have h1 : (BitVec.ofNat 64 (2 ^ 26 - 1)).toNat = 2 ^ 26 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_and_m25_toNat_p1 (x : BitVec 64) :
    (x &&& 0x01ffffff#64).toNat = x.toNat % 2 ^ 25 := by
  have hm : (0x01ffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 25 - 1) := rfl
  rw [hm, BitVec.toNat_and]
  have h1 : (BitVec.ofNat 64 (2 ^ 25 - 1)).toNat = 2 ^ 25 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shr_toNat_p1 (x : BitVec 64) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = x.toNat / 2 ^ k
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem carry_preserves_p1 (x y k : Nat) :
    x % 2 ^ k + (y + x / 2 ^ k) * 2 ^ k = x + y * 2 ^ k := by
  have h := Nat.div_add_mod x (2 ^ k)
  rw [Nat.add_mul, Nat.mul_comm (x / 2 ^ k) (2 ^ k)]; omega

private theorem carry_preserves_sh (x y k s : Nat) :
    x % 2 ^ k * 2 ^ s + (y + x / 2 ^ k) * 2 ^ (k + s) = x * 2 ^ s + y * 2 ^ (k + s) := by
  have h := congrArg (· * 2 ^ s) (carry_preserves_p1 x y k)
  rw [Nat.pow_add, ← Nat.mul_assoc (y + x / 2 ^ k), ← Nat.mul_assoc y, ← Nat.add_mul, ← Nat.add_mul]
  exact h

private theorem red_add_div26 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63 + 2 ^ 40) :
    a + b / 2 ^ 26 < 2 ^ 63 + 2 ^ 40 := by omega

private theorem red_add_div25 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63 + 2 ^ 40) :
    a + b / 2 ^ 25 < 2 ^ 63 + 2 ^ 40 := by omega

private theorem red_lt64 {x : Nat} (h : x < 2 ^ 63 + 2 ^ 40) : x < 2 ^ 64 := by omega

private theorem red_m4_2_lt {a b : Nat} (hb : b < 2 ^ 63 + 2 ^ 40) :
    a % 2 ^ 26 + b / 2 ^ 25 < 2 ^ 40 := by omega

private theorem red_m5_3_lt {a b : Nat} (hb : b < 2 ^ 40) :
    a % 2 ^ 25 + b / 2 ^ 26 < 2 ^ 26 := by omega

private theorem red_m0_2_lt {a b : Nat} (hb : b < 2 ^ 63 + 2 ^ 40) :
    a % 2 ^ 26 + b / 2 ^ 25 * 19 < 2 ^ 44 := by omega

private theorem red_m1_3_lt {a b : Nat} (hb : b < 2 ^ 44) :
    a % 2 ^ 25 + b / 2 ^ 26 < 2 ^ 26 := by omega

/-- **Generalized `dalekReduceSpec63` Soundness for ALL `< 2 ^ 63` Inputs (`<= std3`):**
Covers all outputs of `dalekMulRawSpec a b` for `a_i, b_i < 2 ^ 27` (max `< 2 ^ 63`)! -/
theorem dalekReduceSpec63_mod_p25519 (L : Fin 10 → BitVec 64)
    (hBnd : ∀ i : Fin 10, (L i).toNat < 2 ^ 63) :
    fe2625Val (dalekReduceSpec63 L) % p25519 = fe2625Val64 L % p25519 ∧
    ∀ i : Fin 10, (dalekReduceSpec63 L i).toNat < 2 ^ 26 := by
  let l0 := L (f10 0); let l1 := L (f10 1); let l2 := L (f10 2); let l3 := L (f10 3)
  let l4 := L (f10 4); let l5 := L (f10 5); let l6 := L (f10 6); let l7 := L (f10 7)
  let l8 := L (f10 8); let l9 := L (f10 9)
  let b1_1 := l1 + l0.ushiftRight 26; let b5_1 := l5 + l4.ushiftRight 26
  let b2_1 := l2 + b1_1.ushiftRight 25; let b6_1 := l6 + b5_1.ushiftRight 25
  let b3_1 := l3 + b2_1.ushiftRight 26; let b7_1 := l7 + b6_1.ushiftRight 26
  let b4_2 := (l4 &&& 0x03ffffff#64) + b3_1.ushiftRight 25
  let b8_1 := l8 + b7_1.ushiftRight 25
  let b5_3 := (b5_1 &&& 0x01ffffff#64) + b4_2.ushiftRight 26
  let b9_1 := l9 + b8_1.ushiftRight 26
  let b0_2 := (l0 &&& 0x03ffffff#64) + b9_1.ushiftRight 25 * 19#64
  let b1_3 := (b1_1 &&& 0x01ffffff#64) + b0_2.ushiftRight 26
  let n0 := l0.toNat; let n1 := l1.toNat; let n2 := l2.toNat; let n3 := l3.toNat
  let n4 := l4.toNat; let n5 := l5.toNat; let n6 := l6.toNat; let n7 := l7.toNat
  let n8 := l8.toNat; let n9 := l9.toNat
  have b0 : n0 < 2 ^ 63 := hBnd (f10 0); have b1 : n1 < 2 ^ 63 := hBnd (f10 1)
  have b2 : n2 < 2 ^ 63 := hBnd (f10 2); have b3 : n3 < 2 ^ 63 := hBnd (f10 3)
  have b4 : n4 < 2 ^ 63 := hBnd (f10 4); have b5 : n5 < 2 ^ 63 := hBnd (f10 5)
  have b6 : n6 < 2 ^ 63 := hBnd (f10 6); have b7 : n7 < 2 ^ 63 := hBnd (f10 7)
  have b8 : n8 < 2 ^ 63 := hBnd (f10 8); have b9 : n9 < 2 ^ 63 := hBnd (f10 9)
  let m1_1 := n1 + n0 / 2 ^ 26; let m5_1 := n5 + n4 / 2 ^ 26
  let m2_1 := n2 + m1_1 / 2 ^ 25; let m6_1 := n6 + m5_1 / 2 ^ 25
  let m3_1 := n3 + m2_1 / 2 ^ 26; let m7_1 := n7 + m6_1 / 2 ^ 26
  let m4_2 := n4 % 2 ^ 26 + m3_1 / 2 ^ 25; let m8_1 := n8 + m7_1 / 2 ^ 25
  let m5_3 := m5_1 % 2 ^ 25 + m4_2 / 2 ^ 26; let m9_1 := n9 + m8_1 / 2 ^ 26
  let m0_2 := n0 % 2 ^ 26 + m9_1 / 2 ^ 25 * 19; let m1_3 := m1_1 % 2 ^ 25 + m0_2 / 2 ^ 26
  have u1_1 : m1_1 < 2 ^ 63 + 2 ^ 40 := red_add_div26 b1 (Nat.lt_trans b0 (by decide))
  have u5_1 : m5_1 < 2 ^ 63 + 2 ^ 40 := red_add_div26 b5 (Nat.lt_trans b4 (by decide))
  have u2_1 : m2_1 < 2 ^ 63 + 2 ^ 40 := red_add_div25 b2 u1_1
  have u6_1 : m6_1 < 2 ^ 63 + 2 ^ 40 := red_add_div25 b6 u5_1
  have u3_1 : m3_1 < 2 ^ 63 + 2 ^ 40 := red_add_div26 b3 u2_1
  have u7_1 : m7_1 < 2 ^ 63 + 2 ^ 40 := red_add_div26 b7 u6_1
  have u4_2 : m4_2 < 2 ^ 40 := red_m4_2_lt u3_1
  have u8_1 : m8_1 < 2 ^ 63 + 2 ^ 40 := red_add_div25 b8 u7_1
  have u5_3 : m5_3 < 2 ^ 26 := red_m5_3_lt u4_2
  have u9_1 : m9_1 < 2 ^ 63 + 2 ^ 40 := red_add_div26 b9 u8_1
  have u0_2 : m0_2 < 2 ^ 44 := red_m0_2_lt u9_1
  have u1_3 : m1_3 < 2 ^ 26 := red_m1_3_lt u0_2
  have h1_1 : b1_1.toNat = m1_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat_p1, Nat.mod_eq_of_lt (red_lt64 u1_1)]
  have h5_1 : b5_1.toNat = m5_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat_p1, Nat.mod_eq_of_lt (red_lt64 u5_1)]
  have h2_1 : b2_1.toNat = m2_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat_p1, h1_1, Nat.mod_eq_of_lt (red_lt64 u2_1)]
  have h6_1 : b6_1.toNat = m6_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat_p1, h5_1, Nat.mod_eq_of_lt (red_lt64 u6_1)]
  have h3_1 : b3_1.toNat = m3_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat_p1, h2_1, Nat.mod_eq_of_lt (red_lt64 u3_1)]
  have h7_1 : b7_1.toNat = m7_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat_p1, h6_1, Nat.mod_eq_of_lt (red_lt64 u7_1)]
  have h4_2 : b4_2.toNat = m4_2 := by
    rw [BitVec.toNat_add, bv64_and_m26_toNat_p1, bv64_shr_toNat_p1, h3_1,
        Nat.mod_eq_of_lt (Nat.lt_trans u4_2 (by decide))]
  have h8_1 : b8_1.toNat = m8_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat_p1, h7_1, Nat.mod_eq_of_lt (red_lt64 u8_1)]
  have h5_3 : b5_3.toNat = m5_3 := by
    rw [BitVec.toNat_add, bv64_and_m25_toNat_p1, h5_1, bv64_shr_toNat_p1, h4_2,
        Nat.mod_eq_of_lt (Nat.lt_trans u5_3 (by decide))]
  have h9_1 : b9_1.toNat = m9_1 := by
    rw [BitVec.toNat_add, bv64_shr_toNat_p1, h8_1, Nat.mod_eq_of_lt (red_lt64 u9_1)]
  have h0_2 : b0_2.toNat = m0_2 := by
    have h19 : (19#64 : BitVec 64).toNat = 19 := rfl
    have hmul : m9_1 / 2 ^ 25 * 19 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_trans u0_2 (by decide))
    rw [BitVec.toNat_add, bv64_and_m26_toNat_p1, BitVec.toNat_mul, bv64_shr_toNat_p1, h9_1, h19,
        Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt (Nat.lt_trans u0_2 (by decide))]
  have h1_3 : b1_3.toNat = m1_3 := by
    rw [BitVec.toNat_add, bv64_and_m25_toNat_p1, h1_1, bv64_shr_toNat_p1, h0_2,
        Nat.mod_eq_of_lt (Nat.lt_trans u1_3 (by decide))]
  have lt32_26 : ∀ x, x % 2 ^ 26 < 2 ^ 32 := fun x =>
    Nat.lt_trans (Nat.mod_lt x (by decide)) (by decide)
  have lt32_25 : ∀ x, x % 2 ^ 25 < 2 ^ 32 := fun x =>
    Nat.lt_trans (Nat.mod_lt x (by decide)) (by decide)
  have o0 : (dalekReduceSpec63 L (f10 0)).toNat = m0_2 % 2 ^ 26 := by
    change (u64Lo (b0_2 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat_p1, bv64_and_m26_toNat_p1, h0_2, Nat.mod_eq_of_lt (lt32_26 _)]
  have o1 : (dalekReduceSpec63 L (f10 1)).toNat = m1_3 := by
    change (u64Lo b1_3).toNat = _
    rw [u64Lo_toNat_p1, h1_3, Nat.mod_eq_of_lt (Nat.lt_trans u1_3 (by decide))]
  have o2 : (dalekReduceSpec63 L (f10 2)).toNat = m2_1 % 2 ^ 26 := by
    change (u64Lo (b2_1 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat_p1, bv64_and_m26_toNat_p1, h2_1, Nat.mod_eq_of_lt (lt32_26 _)]
  have o3 : (dalekReduceSpec63 L (f10 3)).toNat = m3_1 % 2 ^ 25 := by
    change (u64Lo (b3_1 &&& 0x01ffffff#64)).toNat = _
    rw [u64Lo_toNat_p1, bv64_and_m25_toNat_p1, h3_1, Nat.mod_eq_of_lt (lt32_25 _)]
  have o4 : (dalekReduceSpec63 L (f10 4)).toNat = m4_2 % 2 ^ 26 := by
    change (u64Lo (b4_2 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat_p1, bv64_and_m26_toNat_p1, h4_2, Nat.mod_eq_of_lt (lt32_26 _)]
  have o5 : (dalekReduceSpec63 L (f10 5)).toNat = m5_3 := by
    change (u64Lo b5_3).toNat = _
    rw [u64Lo_toNat_p1, h5_3, Nat.mod_eq_of_lt (Nat.lt_trans u5_3 (by decide))]
  have o6 : (dalekReduceSpec63 L (f10 6)).toNat = m6_1 % 2 ^ 26 := by
    change (u64Lo (b6_1 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat_p1, bv64_and_m26_toNat_p1, h6_1, Nat.mod_eq_of_lt (lt32_26 _)]
  have o7 : (dalekReduceSpec63 L (f10 7)).toNat = m7_1 % 2 ^ 25 := by
    change (u64Lo (b7_1 &&& 0x01ffffff#64)).toNat = _
    rw [u64Lo_toNat_p1, bv64_and_m25_toNat_p1, h7_1, Nat.mod_eq_of_lt (lt32_25 _)]
  have o8 : (dalekReduceSpec63 L (f10 8)).toNat = m8_1 % 2 ^ 26 := by
    change (u64Lo (b8_1 &&& 0x03ffffff#64)).toNat = _
    rw [u64Lo_toNat_p1, bv64_and_m26_toNat_p1, h8_1, Nat.mod_eq_of_lt (lt32_26 _)]
  have o9 : (dalekReduceSpec63 L (f10 9)).toNat = m9_1 % 2 ^ 25 := by
    change (u64Lo (b9_1 &&& 0x01ffffff#64)).toNat = _
    rw [u64Lo_toNat_p1, bv64_and_m25_toNat_p1, h9_1, Nat.mod_eq_of_lt (lt32_25 _)]
  refine ⟨?_, ?_⟩
  · have hValEq : fe2625Val (dalekReduceSpec63 L) + (m9_1 / 2 ^ 25) * p25519 = fe2625Val64 L := by
      unfold fe2625Val fe2625Val64
      rw [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9]
      have h01 : m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26 = m0_2 + m1_1 % 2 ^ 25 * 2 ^ 26 :=
        carry_preserves_p1 m0_2 (m1_1 % 2 ^ 25) 26
      have s45 : m4_2 % 2 ^ 26 * 2 ^ 102 + m5_3 * 2 ^ 128 =
          m4_2 * 2 ^ 102 + m5_1 % 2 ^ 25 * 2 ^ 128 :=
        carry_preserves_sh m4_2 (m5_1 % 2 ^ 25) 26 102
      have s12 : m1_1 % 2 ^ 25 * 2 ^ 26 + m2_1 * 2 ^ 51 = m1_1 * 2 ^ 26 + n2 * 2 ^ 51 :=
        carry_preserves_sh m1_1 n2 25 26
      have s23 : m2_1 % 2 ^ 26 * 2 ^ 51 + m3_1 * 2 ^ 77 = m2_1 * 2 ^ 51 + n3 * 2 ^ 77 :=
        carry_preserves_sh m2_1 n3 26 51
      have s34 : m3_1 % 2 ^ 25 * 2 ^ 77 + m4_2 * 2 ^ 102 =
          m3_1 * 2 ^ 77 + n4 % 2 ^ 26 * 2 ^ 102 :=
        carry_preserves_sh m3_1 (n4 % 2 ^ 26) 25 77
      have s56 : m5_1 % 2 ^ 25 * 2 ^ 128 + m6_1 * 2 ^ 153 = m5_1 * 2 ^ 128 + n6 * 2 ^ 153 :=
        carry_preserves_sh m5_1 n6 25 128
      have s67 : m6_1 % 2 ^ 26 * 2 ^ 153 + m7_1 * 2 ^ 179 = m6_1 * 2 ^ 153 + n7 * 2 ^ 179 :=
        carry_preserves_sh m6_1 n7 26 153
      have s78 : m7_1 % 2 ^ 25 * 2 ^ 179 + m8_1 * 2 ^ 204 = m7_1 * 2 ^ 179 + n8 * 2 ^ 204 :=
        carry_preserves_sh m7_1 n8 25 179
      have s89 : m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 * 2 ^ 230 = m8_1 * 2 ^ 204 + n9 * 2 ^ 230 :=
        carry_preserves_sh m8_1 n9 26 204
      have h0s : n0 % 2 ^ 26 + m1_1 * 2 ^ 26 = n0 + n1 * 2 ^ 26 := carry_preserves_p1 n0 n1 26
      have s4s : n4 % 2 ^ 26 * 2 ^ 102 + m5_1 * 2 ^ 128 = n4 * 2 ^ 102 + n5 * 2 ^ 128 :=
        carry_preserves_sh n4 n5 26 102
      have h9w : m9_1 % 2 ^ 25 * 2 ^ 230 + (m9_1 / 2 ^ 25) * 2 ^ 255 = m9_1 * 2 ^ 230 := by
        have hd := Nat.div_add_mod m9_1 (2 ^ 25)
        have h255 : 2 ^ 255 = 2 ^ 25 * 2 ^ 230 := rfl
        rw [h255, ← Nat.mul_assoc, Nat.mul_comm (m9_1 / 2 ^ 25), ← Nat.add_mul,
            Nat.add_comm (m9_1 % 2 ^ 25), hd]
      have hp : p25519 + 19 = 2 ^ 255 := by decide
      have hm0 : m0_2 = n0 % 2 ^ 26 + m9_1 / 2 ^ 25 * 19 := rfl
      have hmw : m9_1 / 2 ^ 25 * 19 + m9_1 / 2 ^ 25 * p25519 = m9_1 / 2 ^ 25 * 2 ^ 255 := by
        rw [← Nat.mul_add, Nat.add_comm 19 p25519, hp]
      have c89 : m8_1 % 2 ^ 26 * 2 ^ 204 + (m9_1 % 2 ^ 25 * 2 ^ 230 + m9_1 / 2 ^ 25 * 2 ^ 255) =
          m8_1 * 2 ^ 204 + n9 * 2 ^ 230 := by rw [h9w, s89]
      have c79 : m7_1 % 2 ^ 25 * 2 ^ 179 + (m8_1 * 2 ^ 204 + n9 * 2 ^ 230) =
          m7_1 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230 := by rw [← Nat.add_assoc, s78]
      have c69 : m6_1 % 2 ^ 26 * 2 ^ 153 + (m7_1 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230) =
          m6_1 * 2 ^ 153 + n7 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230 := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, s67]
      have c59 : m5_1 % 2 ^ 25 * 2 ^ 128 +
            (m6_1 * 2 ^ 153 + n7 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230) =
          m5_1 * 2 ^ 128 + n6 * 2 ^ 153 + n7 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230 := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, s56]
      have c49 : m4_2 * 2 ^ 102 +
            (m5_1 % 2 ^ 25 * 2 ^ 128 + m6_1 % 2 ^ 26 * 2 ^ 153 + m7_1 % 2 ^ 25 * 2 ^ 179 +
             m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 % 2 ^ 25 * 2 ^ 230 + m9_1 / 2 ^ 25 * 2 ^ 255) =
          m4_2 * 2 ^ 102 + m5_1 * 2 ^ 128 + n6 * 2 ^ 153 + n7 * 2 ^ 179 +
          n8 * 2 ^ 204 + n9 * 2 ^ 230 := by
        have hG :
            m5_1 % 2 ^ 25 * 2 ^ 128 + m6_1 % 2 ^ 26 * 2 ^ 153 + m7_1 % 2 ^ 25 * 2 ^ 179 +
            m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 % 2 ^ 25 * 2 ^ 230 + m9_1 / 2 ^ 25 * 2 ^ 255 =
            m5_1 % 2 ^ 25 * 2 ^ 128 + (m6_1 % 2 ^ 26 * 2 ^ 153 + (m7_1 % 2 ^ 25 * 2 ^ 179 +
            (m8_1 % 2 ^ 26 * 2 ^ 204 + (m9_1 % 2 ^ 25 * 2 ^ 230 + m9_1 / 2 ^ 25 * 2 ^ 255)))) := by
          ac_rfl
        rw [hG, c89, c79, c69, c59]; ac_rfl
      have c34 : m3_1 % 2 ^ 25 * 2 ^ 77 + (m4_2 * 2 ^ 102 + m5_1 * 2 ^ 128) =
          m3_1 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128 := by
        rw [← Nat.add_assoc, s34, Nat.add_assoc, s4s, ← Nat.add_assoc]
      have c24 : m2_1 % 2 ^ 26 * 2 ^ 51 + (m3_1 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128) =
          m2_1 * 2 ^ 51 + n3 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128 := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, s23]
      have c14 : m1_1 % 2 ^ 25 * 2 ^ 26 +
            (m2_1 * 2 ^ 51 + n3 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128) =
          m1_1 * 2 ^ 26 + n2 * 2 ^ 51 + n3 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128 := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, s12]
      have c04 : n0 % 2 ^ 26 +
            (m1_1 * 2 ^ 26 + n2 * 2 ^ 51 + n3 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128) =
          n0 + n1 * 2 ^ 26 + n2 * 2 ^ 51 + n3 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128 := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, h0s]
      calc
        m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26 + m2_1 % 2 ^ 26 * 2 ^ 51 + m3_1 % 2 ^ 25 * 2 ^ 77 +
          m4_2 % 2 ^ 26 * 2 ^ 102 + m5_3 * 2 ^ 128 + m6_1 % 2 ^ 26 * 2 ^ 153 +
          m7_1 % 2 ^ 25 * 2 ^ 179 + m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 % 2 ^ 25 * 2 ^ 230 +
          m9_1 / 2 ^ 25 * p25519
            = (m0_2 % 2 ^ 26 + m1_3 * 2 ^ 26) + m2_1 % 2 ^ 26 * 2 ^ 51 + m3_1 % 2 ^ 25 * 2 ^ 77 +
              (m4_2 % 2 ^ 26 * 2 ^ 102 + m5_3 * 2 ^ 128) + m6_1 % 2 ^ 26 * 2 ^ 153 +
              m7_1 % 2 ^ 25 * 2 ^ 179 + m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 % 2 ^ 25 * 2 ^ 230 +
              m9_1 / 2 ^ 25 * p25519 := by ac_rfl
        _ = (m0_2 + m1_1 % 2 ^ 25 * 2 ^ 26) + m2_1 % 2 ^ 26 * 2 ^ 51 + m3_1 % 2 ^ 25 * 2 ^ 77 +
              (m4_2 * 2 ^ 102 + m5_1 % 2 ^ 25 * 2 ^ 128) + m6_1 % 2 ^ 26 * 2 ^ 153 +
              m7_1 % 2 ^ 25 * 2 ^ 179 + m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 % 2 ^ 25 * 2 ^ 230 +
              m9_1 / 2 ^ 25 * p25519 := by rw [h01, s45]
        _ = n0 % 2 ^ 26 + m1_1 % 2 ^ 25 * 2 ^ 26 + m2_1 % 2 ^ 26 * 2 ^ 51 +
              m3_1 % 2 ^ 25 * 2 ^ 77 +
              (m4_2 * 2 ^ 102 + (m5_1 % 2 ^ 25 * 2 ^ 128 + m6_1 % 2 ^ 26 * 2 ^ 153 +
                m7_1 % 2 ^ 25 * 2 ^ 179 + m8_1 % 2 ^ 26 * 2 ^ 204 + m9_1 % 2 ^ 25 * 2 ^ 230 +
                (m9_1 / 2 ^ 25 * 19 + m9_1 / 2 ^ 25 * p25519))) := by rw [hm0]; ac_rfl
        _ = n0 % 2 ^ 26 + m1_1 % 2 ^ 25 * 2 ^ 26 + m2_1 % 2 ^ 26 * 2 ^ 51 +
              m3_1 % 2 ^ 25 * 2 ^ 77 +
              (m4_2 * 2 ^ 102 + m5_1 * 2 ^ 128 + n6 * 2 ^ 153 + n7 * 2 ^ 179 +
               n8 * 2 ^ 204 + n9 * 2 ^ 230) := by rw [hmw, c49]
        _ = (n0 % 2 ^ 26 + (m1_1 % 2 ^ 25 * 2 ^ 26 + (m2_1 % 2 ^ 26 * 2 ^ 51 +
              (m3_1 % 2 ^ 25 * 2 ^ 77 + (m4_2 * 2 ^ 102 + m5_1 * 2 ^ 128))))) +
              n6 * 2 ^ 153 + n7 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230 := by ac_rfl
        _ = n0 + n1 * 2 ^ 26 + n2 * 2 ^ 51 + n3 * 2 ^ 77 + n4 * 2 ^ 102 + n5 * 2 ^ 128 +
              n6 * 2 ^ 153 + n7 * 2 ^ 179 + n8 * 2 ^ 204 + n9 * 2 ^ 230 := by
              rw [c34, c24, c14, c04]
    rw [← hValEq, Nat.add_mul_mod_self_right]
  · intro i; rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => rw [o0]; exact Nat.mod_lt _ (by decide)
    | 1 => rw [o1]; exact u1_3
    | 2 => rw [o2]; exact Nat.mod_lt _ (by decide)
    | 3 => rw [o3]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    | 4 => rw [o4]; exact Nat.mod_lt _ (by decide)
    | 5 => rw [o5]; exact u5_3
    | 6 => rw [o6]; exact Nat.mod_lt _ (by decide)
    | 7 => rw [o7]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    | 8 => rw [o8]; exact Nat.mod_lt _ (by decide)
    | 9 => rw [o9]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

/-! ## 2. Phase-1 Machine-Code Traces (`0x6000_f630..0x6000_fc78`, 437 insns in 5 chunks) -/

private noncomputable def tr_mul_p1_1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f630#32, 4, .ADDI .sp .sp (.int64 (-864))),
  (0x6000f634#32, 4, .SW .ra ⟨.sp, (.int64 860)⟩), (0x6000f638#32, 4, .SW .s0 ⟨.sp, (.int64 856)⟩),
  (0x6000f63c#32, 4, .SW .s1 ⟨.sp, (.int64 852)⟩), (0x6000f640#32, 4, .SW .s2 ⟨.sp, (.int64 848)⟩),
  (0x6000f644#32, 4, .SW .s3 ⟨.sp, (.int64 844)⟩), (0x6000f648#32, 4, .SW .s4 ⟨.sp, (.int64 840)⟩),
  (0x6000f64c#32, 4, .SW .s5 ⟨.sp, (.int64 836)⟩), (0x6000f650#32, 4, .SW .s6 ⟨.sp, (.int64 832)⟩),
  (0x6000f654#32, 4, .SW .s7 ⟨.sp, (.int64 828)⟩), (0x6000f658#32, 4, .SW .s8 ⟨.sp, (.int64 824)⟩),
  (0x6000f65c#32, 4, .SW .s9 ⟨.sp, (.int64 820)⟩), (0x6000f660#32, 4, .SW .s10 ⟨.sp, (.int64 816)⟩),
  (0x6000f664#32, 4, .SW .s11 ⟨.sp, (.int64 812)⟩), (0x6000f668#32, 4, .SW .a0 ⟨.sp, (.int64 724)⟩),
  (0x6000f66c#32, 2, .ADDI .a5 .x0 (.int64 19)), (0x6000f66e#32, 4, .LW .ra ⟨.a2, (.int64 0)⟩),
  (0x6000f672#32, 4, .LW .s10 ⟨.a2, (.int64 4)⟩), (0x6000f676#32, 2, .LW .a0 ⟨.a2, (.int64 8)⟩),
  (0x6000f678#32, 4, .LW .t2 ⟨.a2, (.int64 12)⟩), (0x6000f67c#32, 4, .LW .t6 ⟨.a2, (.int64 16)⟩),
  (0x6000f680#32, 4, .LW .s11 ⟨.a2, (.int64 20)⟩), (0x6000f684#32, 4, .LW .s2 ⟨.a2, (.int64 24)⟩),
  (0x6000f688#32, 4, .LW .s7 ⟨.a2, (.int64 28)⟩), (0x6000f68c#32, 4, .LW .s5 ⟨.a2, (.int64 32)⟩),
  (0x6000f690#32, 4, .LW .s6 ⟨.a2, (.int64 36)⟩), (0x6000f694#32, 2, .LW .s0 ⟨.a1, (.int64 0)⟩),
  (0x6000f696#32, 4, .LW .s3 ⟨.a1, (.int64 4)⟩), (0x6000f69a#32, 4, .LW .a6 ⟨.a1, (.int64 8)⟩),
  (0x6000f69e#32, 4, .LW .s4 ⟨.a1, (.int64 12)⟩), (0x6000f6a2#32, 4, .LW .a7 ⟨.a1, (.int64 16)⟩),
  (0x6000f6a6#32, 4, .LW .t3 ⟨.a1, (.int64 20)⟩), (0x6000f6aa#32, 4, .LW .t0 ⟨.a1, (.int64 24)⟩),
  (0x6000f6ae#32, 4, .LW .t4 ⟨.a1, (.int64 28)⟩), (0x6000f6b2#32, 4, .LW .t5 ⟨.a1, (.int64 32)⟩),
  (0x6000f6b6#32, 2, .LW .a1 ⟨.a1, (.int64 36)⟩), (0x6000f6b8#32, 4, .SW .a1 ⟨.sp, (.int64 716)⟩),
  (0x6000f6bc#32, 4, .MUL .a1 .s10 .a5), (0x6000f6c0#32, 4, .SW .a1 ⟨.sp, (.int64 720)⟩),
  (0x6000f6c4#32, 4, .MUL .s9 .a0 .a5), (0x6000f6c8#32, 4, .MUL .s8 .t2 .a5),
  (0x6000f6cc#32, 4, .MULHU .a1 .s3 .t6), (0x6000f6d0#32, 4, .MULHU .a2 .s4 .a0),
  (0x6000f6d4#32, 4, .MULHU .a3 .s3 .s2), (0x6000f6d8#32, 2, .ADD .a1 .a1 .a2),
  (0x6000f6da#32, 4, .SW .a1 ⟨.sp, (.int64 448)⟩), (0x6000f6de#32, 4, .MULHU .a1 .s4 .t6),
  (0x6000f6e2#32, 2, .ADD .a1 .a1 .a3), (0x6000f6e4#32, 4, .SW .a1 ⟨.sp, (.int64 388)⟩),
  (0x6000f6e8#32, 4, .MUL .t1 .t6 .a5), (0x6000f6ec#32, 4, .MUL .a4 .s11 .a5),
  (0x6000f6f0#32, 4, .MUL .s1 .s2 .a5), (0x6000f6f4#32, 4, .MUL .a3 .s7 .a5),
  (0x6000f6f8#32, 4, .MUL .a2 .s5 .a5), (0x6000f6fc#32, 4, .MUL .a1 .s6 .a5),
  (0x6000f700#32, 4, .MUL .a5 .s0 .s6), (0x6000f704#32, 4, .SW .a5 ⟨.sp, (.int64 492)⟩),
  (0x6000f708#32, 4, .MULHU .a5 .s0 .s6), (0x6000f70c#32, 4, .SW .a5 ⟨.sp, (.int64 328)⟩),
  (0x6000f710#32, 4, .MUL .a5 .ra .s0), (0x6000f714#32, 4, .SW .a5 ⟨.sp, (.int64 624)⟩),
  (0x6000f718#32, 4, .MULHU .a5 .ra .s0), (0x6000f71c#32, 4, .SW .a5 ⟨.sp, (.int64 508)⟩),
  (0x6000f720#32, 4, .MUL .a5 .s0 .s10), (0x6000f724#32, 4, .SW .a5 ⟨.sp, (.int64 512)⟩),
  (0x6000f728#32, 4, .MULHU .a5 .s0 .s10), (0x6000f72c#32, 4, .SW .a5 ⟨.sp, (.int64 348)⟩),
  (0x6000f730#32, 4, .MUL .a5 .s0 .a0), (0x6000f734#32, 4, .SW .a5 ⟨.sp, (.int64 520)⟩),
  (0x6000f738#32, 4, .MULHU .a5 .s0 .a0), (0x6000f73c#32, 4, .SW .a5 ⟨.sp, (.int64 360)⟩),
  (0x6000f740#32, 4, .MUL .a5 .s0 .t2), (0x6000f744#32, 4, .SW .a5 ⟨.sp, (.int64 524)⟩),
  (0x6000f748#32, 4, .MULHU .a5 .s0 .t2), (0x6000f74c#32, 4, .SW .a5 ⟨.sp, (.int64 364)⟩),
  (0x6000f750#32, 4, .MUL .a5 .s0 .t6), (0x6000f754#32, 4, .SW .a5 ⟨.sp, (.int64 528)⟩),
  (0x6000f758#32, 4, .MULHU .a5 .s0 .t6), (0x6000f75c#32, 4, .SW .a5 ⟨.sp, (.int64 368)⟩),
  (0x6000f760#32, 4, .MUL .a5 .s0 .s11), (0x6000f764#32, 4, .SW .a5 ⟨.sp, (.int64 380)⟩),
  (0x6000f768#32, 4, .MULHU .a5 .s0 .s11), (0x6000f76c#32, 4, .SW .a5 ⟨.sp, (.int64 284)⟩),
  (0x6000f770#32, 4, .MUL .a5 .s0 .s2), (0x6000f774#32, 4, .SW .a5 ⟨.sp, (.int64 540)⟩),
  (0x6000f778#32, 4, .MULHU .a5 .s0 .s2), (0x6000f77c#32, 4, .SW .a5 ⟨.sp, (.int64 392)⟩),
  (0x6000f780#32, 4, .MUL .a5 .s0 .s7), (0x6000f784#32, 4, .SW .a5 ⟨.sp, (.int64 400)⟩),
  (0x6000f788#32, 4, .MULHU .a5 .s0 .s7)
] -- 90 insns

private noncomputable def tr_mul_p1_2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f78c#32, 4, .SW .a5 ⟨.sp, (.int64 288)⟩), (0x6000f790#32, 4, .MUL .a5 .s0 .s5),
  (0x6000f794#32, 4, .SW .a5 ⟨.sp, (.int64 564)⟩), (0x6000f798#32, 4, .MULHU .a5 .s0 .s5),
  (0x6000f79c#32, 4, .SW .a5 ⟨.sp, (.int64 412)⟩), (0x6000f7a0#32, 4, .MUL .a5 .s3 .s5),
  (0x6000f7a4#32, 2, .SW .a5 ⟨.sp, (.int64 232)⟩), (0x6000f7a6#32, 4, .MULHU .a5 .s3 .s5),
  (0x6000f7aa#32, 2, .SW .a5 ⟨.sp, (.int64 184)⟩), (0x6000f7ac#32, 4, .SLLI .s5 .s3 1),
  (0x6000f7b0#32, 4, .MUL .a5 .ra .s3), (0x6000f7b4#32, 4, .SW .a5 ⟨.sp, (.int64 584)⟩),
  (0x6000f7b8#32, 4, .MULHU .a5 .ra .s3), (0x6000f7bc#32, 4, .SW .a5 ⟨.sp, (.int64 432)⟩),
  (0x6000f7c0#32, 4, .MUL .a5 .s3 .a0), (0x6000f7c4#32, 2, .SW .a5 ⟨.sp, (.int64 244)⟩),
  (0x6000f7c6#32, 4, .MULHU .a5 .s3 .a0), (0x6000f7ca#32, 2, .SW .a5 ⟨.sp, (.int64 180)⟩),
  (0x6000f7cc#32, 4, .MUL .a5 .s3 .t6), (0x6000f7d0#32, 2, .SW .a5 ⟨.sp, (.int64 192)⟩),
  (0x6000f7d2#32, 4, .MUL .a5 .s3 .s2), (0x6000f7d6#32, 2, .SW .a5 ⟨.sp, (.int64 204)⟩),
  (0x6000f7d8#32, 4, .MUL .s0 .a6 .s2), (0x6000f7dc#32, 4, .SW .s0 ⟨.sp, (.int64 676)⟩),
  (0x6000f7e0#32, 4, .MULHU .s0 .a6 .s2), (0x6000f7e4#32, 4, .SW .s0 ⟨.sp, (.int64 632)⟩),
  (0x6000f7e8#32, 4, .MUL .a5 .s4 .s2), (0x6000f7ec#32, 2, .SW .a5 ⟨.sp, (.int64 196)⟩),
  (0x6000f7ee#32, 4, .MULHU .a5 .s4 .s2), (0x6000f7f2#32, 2, .SW .a5 ⟨.sp, (.int64 152)⟩),
  (0x6000f7f4#32, 4, .MUL .a5 .a6 .t6), (0x6000f7f8#32, 4, .SW .a5 ⟨.sp, (.int64 656)⟩),
  (0x6000f7fc#32, 4, .MULHU .a5 .a6 .t6), (0x6000f800#32, 4, .SW .a5 ⟨.sp, (.int64 600)⟩),
  (0x6000f804#32, 4, .MUL .a5 .s4 .t6), (0x6000f808#32, 2, .SW .a5 ⟨.sp, (.int64 188)⟩),
  (0x6000f80a#32, 4, .MUL .s0 .a7 .t6), (0x6000f80e#32, 4, .SW .s0 ⟨.sp, (.int64 696)⟩),
  (0x6000f812#32, 4, .MULHU .a5 .a7 .t6), (0x6000f816#32, 4, .SW .a5 ⟨.sp, (.int64 660)⟩),
  (0x6000f81a#32, 4, .MULHU .a5 .t3 .t6), (0x6000f81e#32, 2, .SW .a5 ⟨.sp, (.int64 164)⟩),
  (0x6000f820#32, 4, .MUL .a5 .t3 .t6), (0x6000f824#32, 2, .SW .a5 ⟨.sp, (.int64 240)⟩),
  (0x6000f826#32, 4, .MUL .a5 .a6 .a0), (0x6000f82a#32, 4, .SW .a5 ⟨.sp, (.int64 636)⟩),
  (0x6000f82e#32, 4, .MULHU .a5 .a6 .a0), (0x6000f832#32, 4, .SW .a5 ⟨.sp, (.int64 556)⟩),
  (0x6000f836#32, 4, .MUL .a5 .s4 .a0), (0x6000f83a#32, 2, .SW .a5 ⟨.sp, (.int64 168)⟩),
  (0x6000f83c#32, 4, .MUL .a5 .a7 .a0), (0x6000f840#32, 4, .SW .a5 ⟨.sp, (.int64 684)⟩),
  (0x6000f844#32, 4, .MULHU .a5 .a7 .a0), (0x6000f848#32, 4, .SW .a5 ⟨.sp, (.int64 640)⟩),
  (0x6000f84c#32, 4, .MULHU .a5 .t3 .a0), (0x6000f850#32, 2, .SW .a5 ⟨.sp, (.int64 144)⟩),
  (0x6000f852#32, 4, .MUL .a5 .t3 .a0), (0x6000f856#32, 2, .SW .a5 ⟨.sp, (.int64 220)⟩),
  (0x6000f858#32, 4, .MUL .s0 .t0 .a0), (0x6000f85c#32, 4, .SW .s0 ⟨.sp, (.int64 708)⟩),
  (0x6000f860#32, 4, .MULHU .a5 .t0 .a0), (0x6000f864#32, 4, .SW .a5 ⟨.sp, (.int64 688)⟩),
  (0x6000f868#32, 4, .MUL .a5 .t4 .a0), (0x6000f86c#32, 4, .SW .a5 ⟨.sp, (.int64 256)⟩),
  (0x6000f870#32, 4, .MULHU .a0 .t4 .a0), (0x6000f874#32, 2, .SW .a0 ⟨.sp, (.int64 252)⟩),
  (0x6000f876#32, 4, .MUL .a0 .a6 .ra), (0x6000f87a#32, 4, .SW .a0 ⟨.sp, (.int64 604)⟩),
  (0x6000f87e#32, 4, .MULHU .a0 .a6 .ra), (0x6000f882#32, 4, .SW .a0 ⟨.sp, (.int64 468)⟩),
  (0x6000f886#32, 4, .MUL .a0 .ra .s4), (0x6000f88a#32, 4, .SW .a0 ⟨.sp, (.int64 476)⟩),
  (0x6000f88e#32, 4, .MULHU .a0 .ra .s4), (0x6000f892#32, 4, .SW .a0 ⟨.sp, (.int64 320)⟩),
  (0x6000f896#32, 4, .MUL .a0 .a7 .ra), (0x6000f89a#32, 4, .SW .a0 ⟨.sp, (.int64 664)⟩),
  (0x6000f89e#32, 4, .MULHU .a0 .a7 .ra), (0x6000f8a2#32, 4, .SW .a0 ⟨.sp, (.int64 612)⟩),
  (0x6000f8a6#32, 4, .MUL .a0 .ra .t3), (0x6000f8aa#32, 4, .SW .a0 ⟨.sp, (.int64 332)⟩),
  (0x6000f8ae#32, 4, .MULHU .a0 .ra .t3), (0x6000f8b2#32, 4, .SW .a0 ⟨.sp, (.int64 268)⟩),
  (0x6000f8b6#32, 4, .MUL .a0 .t0 .ra), (0x6000f8ba#32, 4, .SW .a0 ⟨.sp, (.int64 700)⟩),
  (0x6000f8be#32, 4, .MULHU .a0 .t0 .ra), (0x6000f8c2#32, 4, .SW .a0 ⟨.sp, (.int64 672)⟩),
  (0x6000f8c6#32, 4, .MUL .a0 .ra .t4), (0x6000f8ca#32, 4, .SW .a0 ⟨.sp, (.int64 344)⟩),
  (0x6000f8ce#32, 4, .MULHU .a0 .ra .t4), (0x6000f8d2#32, 4, .SW .a0 ⟨.sp, (.int64 272)⟩)
] -- 90 insns

private noncomputable def tr_mul_p1_3 : List (BitVec 32 × Nat × Operation) := [
  (0x6000f8d6#32, 4, .MUL .a0 .t5 .ra), (0x6000f8da#32, 4, .SW .a0 ⟨.sp, (.int64 712)⟩),
  (0x6000f8de#32, 4, .MULHU .a0 .t5 .ra), (0x6000f8e2#32, 4, .SW .a0 ⟨.sp, (.int64 704)⟩),
  (0x6000f8e6#32, 4, .LW .s6 ⟨.sp, (.int64 716)⟩), (0x6000f8ea#32, 4, .MUL .a0 .ra .s6),
  (0x6000f8ee#32, 4, .SW .a0 ⟨.sp, (.int64 352)⟩), (0x6000f8f2#32, 4, .MULHU .a0 .ra .s6),
  (0x6000f8f6#32, 4, .SW .a0 ⟨.sp, (.int64 276)⟩), (0x6000f8fa#32, 4, .SLLI .s2 .s6 1),
  (0x6000f8fe#32, 2, .ADD .a0 .x0 .s6), (0x6000f900#32, 4, .LW .s0 ⟨.sp, (.int64 720)⟩),
  (0x6000f904#32, 4, .MUL .a5 .s2 .s0), (0x6000f908#32, 4, .SW .a5 ⟨.sp, (.int64 280)⟩),
  (0x6000f90c#32, 4, .MULHU .a5 .s2 .s0), (0x6000f910#32, 2, .SW .a5 ⟨.sp, (.int64 248)⟩),
  (0x6000f912#32, 4, .MUL .a5 .a6 .s10), (0x6000f916#32, 4, .SW .a5 ⟨.sp, (.int64 568)⟩),
  (0x6000f91a#32, 4, .MULHU .a5 .a6 .s10), (0x6000f91e#32, 4, .SW .a5 ⟨.sp, (.int64 416)⟩),
  (0x6000f922#32, 4, .MUL .a5 .a6 .t2), (0x6000f926#32, 4, .SW .a5 ⟨.sp, (.int64 428)⟩),
  (0x6000f92a#32, 4, .MULHU .a5 .a6 .t2), (0x6000f92e#32, 4, .SW .a5 ⟨.sp, (.int64 296)⟩),
  (0x6000f932#32, 4, .MUL .a5 .a6 .s11), (0x6000f936#32, 4, .SW .a5 ⟨.sp, (.int64 444)⟩),
  (0x6000f93a#32, 4, .MULHU .a5 .a6 .s11), (0x6000f93e#32, 4, .SW .a5 ⟨.sp, (.int64 308)⟩),
  (0x6000f942#32, 4, .MUL .a5 .a6 .s7), (0x6000f946#32, 4, .SW .a5 ⟨.sp, (.int64 464)⟩),
  (0x6000f94a#32, 4, .MULHU .a5 .a6 .s7), (0x6000f94e#32, 4, .SW .a5 ⟨.sp, (.int64 316)⟩),
  (0x6000f952#32, 4, .MUL .a5 .a6 .a2), (0x6000f956#32, 4, .SW .a5 ⟨.sp, (.int64 488)⟩),
  (0x6000f95a#32, 4, .MULHU .a5 .a6 .a2), (0x6000f95e#32, 4, .SW .a5 ⟨.sp, (.int64 324)⟩),
  (0x6000f962#32, 4, .MUL .a5 .a6 .a1), (0x6000f966#32, 4, .SW .a5 ⟨.sp, (.int64 500)⟩),
  (0x6000f96a#32, 4, .MULHU .a5 .a6 .a1), (0x6000f96e#32, 4, .SW .a5 ⟨.sp, (.int64 340)⟩),
  (0x6000f972#32, 4, .SLLI .s0 .s4 1), (0x6000f976#32, 4, .MUL .a5 .s4 .a2),
  (0x6000f97a#32, 2, .SW .a5 ⟨.sp, (.int64 136)⟩), (0x6000f97c#32, 4, .MULHU .a5 .s4 .a2),
  (0x6000f980#32, 2, .SW .a5 ⟨.sp, (.int64 80)⟩), (0x6000f982#32, 4, .MUL .a5 .t5 .s9),
  (0x6000f986#32, 4, .SW .a5 ⟨.sp, (.int64 720)⟩), (0x6000f98a#32, 4, .MULHU .a5 .t5 .s9),
  (0x6000f98e#32, 4, .SW .a5 ⟨.sp, (.int64 652)⟩), (0x6000f992#32, 4, .MUL .a5 .s6 .s9),
  (0x6000f996#32, 2, .SW .a5 ⟨.sp, (.int64 228)⟩), (0x6000f998#32, 4, .MULHU .a5 .s6 .s9),
  (0x6000f99c#32, 2, .SW .a5 ⟨.sp, (.int64 224)⟩), (0x6000f99e#32, 4, .SLLI .t6 .t4 1),
  (0x6000f9a2#32, 4, .MUL .a5 .t6 .s8), (0x6000f9a6#32, 2, .SW .a5 ⟨.sp, (.int64 212)⟩),
  (0x6000f9a8#32, 4, .MULHU .a5 .t6 .s8), (0x6000f9ac#32, 2, .SW .a5 ⟨.sp, (.int64 200)⟩),
  (0x6000f9ae#32, 4, .MUL .a5 .t5 .s8), (0x6000f9b2#32, 4, .SW .a5 ⟨.sp, (.int64 692)⟩),
  (0x6000f9b6#32, 4, .MULHU .a5 .t5 .s8), (0x6000f9ba#32, 4, .SW .a5 ⟨.sp, (.int64 648)⟩),
  (0x6000f9be#32, 4, .MUL .a5 .s2 .s8), (0x6000f9c2#32, 4, .SW .a5 ⟨.sp, (.int64 304)⟩),
  (0x6000f9c6#32, 4, .MULHU .a5 .s2 .s8), (0x6000f9ca#32, 4, .SW .a5 ⟨.sp, (.int64 260)⟩),
  (0x6000f9ce#32, 4, .MUL .a5 .a7 .s10), (0x6000f9d2#32, 4, .SW .a5 ⟨.sp, (.int64 496)⟩),
  (0x6000f9d6#32, 4, .MULHU .a5 .a7 .s10), (0x6000f9da#32, 4, .SW .a5 ⟨.sp, (.int64 336)⟩),
  (0x6000f9de#32, 4, .MUL .a5 .a7 .t2), (0x6000f9e2#32, 4, .SW .a5 ⟨.sp, (.int64 516)⟩),
  (0x6000f9e6#32, 4, .MULHU .a5 .a7 .t2), (0x6000f9ea#32, 4, .SW .a5 ⟨.sp, (.int64 356)⟩),
  (0x6000f9ee#32, 4, .MUL .a5 .a7 .s11), (0x6000f9f2#32, 4, .SW .a5 ⟨.sp, (.int64 536)⟩),
  (0x6000f9f6#32, 4, .MULHU .a5 .a7 .s11), (0x6000f9fa#32, 4, .SW .a5 ⟨.sp, (.int64 384)⟩),
  (0x6000f9fe#32, 4, .MUL .a5 .a7 .s1), (0x6000fa02#32, 4, .SW .a5 ⟨.sp, (.int64 544)⟩),
  (0x6000fa06#32, 4, .MULHU .a5 .a7 .s1), (0x6000fa0a#32, 4, .SW .a5 ⟨.sp, (.int64 396)⟩),
  (0x6000fa0e#32, 4, .MUL .a5 .a7 .a3), (0x6000fa12#32, 4, .SW .a5 ⟨.sp, (.int64 548)⟩),
  (0x6000fa16#32, 4, .MULHU .a5 .a7 .a3), (0x6000fa1a#32, 4, .SW .a5 ⟨.sp, (.int64 404)⟩),
  (0x6000fa1e#32, 4, .MUL .a5 .a7 .a2), (0x6000fa22#32, 4, .SW .a5 ⟨.sp, (.int64 572)⟩),
  (0x6000fa26#32, 4, .MULHU .a5 .a7 .a2), (0x6000fa2a#32, 4, .SW .a5 ⟨.sp, (.int64 420)⟩)
] -- 90 insns

private noncomputable def tr_mul_p1_4 : List (BitVec 32 × Nat × Operation) := [
  (0x6000fa2e#32, 4, .MUL .a5 .a7 .a1), (0x6000fa32#32, 4, .SW .a5 ⟨.sp, (.int64 576)⟩),
  (0x6000fa36#32, 4, .MULHU .a5 .a7 .a1), (0x6000fa3a#32, 4, .SW .a5 ⟨.sp, (.int64 424)⟩),
  (0x6000fa3e#32, 4, .SLLI .s6 .t3 1), (0x6000fa42#32, 4, .MUL .a5 .t3 .s1),
  (0x6000fa46#32, 2, .SW .a5 ⟨.sp, (.int64 84)⟩), (0x6000fa48#32, 4, .MULHU .a5 .t3 .s1),
  (0x6000fa4c#32, 2, .SW .a5 ⟨.sp, (.int64 40)⟩), (0x6000fa4e#32, 4, .MUL .a5 .t3 .a2),
  (0x6000fa52#32, 2, .SW .a5 ⟨.sp, (.int64 108)⟩), (0x6000fa54#32, 4, .MULHU .a5 .t3 .a2),
  (0x6000fa58#32, 2, .SW .a5 ⟨.sp, (.int64 36)⟩), (0x6000fa5a#32, 4, .MUL .a5 .t0 .t1),
  (0x6000fa5e#32, 4, .SW .a5 ⟨.sp, (.int64 620)⟩), (0x6000fa62#32, 4, .MULHU .a5 .t0 .t1),
  (0x6000fa66#32, 4, .SW .a5 ⟨.sp, (.int64 504)⟩), (0x6000fa6a#32, 4, .MULHU .a5 .t4 .t1),
  (0x6000fa6e#32, 2, .SW .a5 ⟨.sp, (.int64 64)⟩), (0x6000fa70#32, 4, .MUL .a5 .t4 .t1),
  (0x6000fa74#32, 2, .SW .a5 ⟨.sp, (.int64 132)⟩), (0x6000fa76#32, 4, .MUL .a5 .t5 .t1),
  (0x6000fa7a#32, 4, .SW .a5 ⟨.sp, (.int64 680)⟩), (0x6000fa7e#32, 4, .MULHU .a5 .t5 .t1),
  (0x6000fa82#32, 4, .SW .a5 ⟨.sp, (.int64 628)⟩), (0x6000fa86#32, 4, .MUL .a5 .a0 .t1),
  (0x6000fa8a#32, 2, .SW .a5 ⟨.sp, (.int64 176)⟩), (0x6000fa8c#32, 4, .MULHU .a5 .a0 .t1),
  (0x6000fa90#32, 2, .SW .a5 ⟨.sp, (.int64 172)⟩), (0x6000fa92#32, 4, .MULHU .a5 .s6 .a4),
  (0x6000fa96#32, 2, .SW .a5 ⟨.sp, (.int64 48)⟩), (0x6000fa98#32, 4, .MUL .a5 .s6 .a4),
  (0x6000fa9c#32, 2, .SW .a5 ⟨.sp, (.int64 120)⟩), (0x6000fa9e#32, 4, .MUL .a5 .t0 .a4),
  (0x6000faa2#32, 4, .SW .a5 ⟨.sp, (.int64 608)⟩), (0x6000faa6#32, 4, .MULHU .a5 .t0 .a4),
  (0x6000faaa#32, 4, .SW .a5 ⟨.sp, (.int64 472)⟩), (0x6000faae#32, 4, .MUL .a5 .t6 .a4),
  (0x6000fab2#32, 2, .SW .a5 ⟨.sp, (.int64 160)⟩), (0x6000fab4#32, 4, .MULHU .a5 .t6 .a4),
  (0x6000fab8#32, 2, .SW .a5 ⟨.sp, (.int64 156)⟩), (0x6000faba#32, 4, .MUL .a5 .t5 .a4),
  (0x6000fabe#32, 4, .SW .a5 ⟨.sp, (.int64 668)⟩), (0x6000fac2#32, 4, .MULHU .a5 .t5 .a4),
  (0x6000fac6#32, 4, .SW .a5 ⟨.sp, (.int64 616)⟩), (0x6000faca#32, 4, .MUL .a5 .s2 .a4),
  (0x6000face#32, 4, .SW .a5 ⟨.sp, (.int64 264)⟩), (0x6000fad2#32, 4, .MULHU .a4 .s2 .a4),
  (0x6000fad6#32, 2, .SW .a4 ⟨.sp, (.int64 236)⟩), (0x6000fad8#32, 4, .MUL .a4 .t0 .s10),
  (0x6000fadc#32, 4, .SW .a4 ⟨.sp, (.int64 532)⟩), (0x6000fae0#32, 4, .MULHU .a4 .t0 .s10),
  (0x6000fae4#32, 4, .SW .a4 ⟨.sp, (.int64 376)⟩), (0x6000fae8#32, 4, .MUL .a4 .t0 .t2),
  (0x6000faec#32, 4, .SW .a4 ⟨.sp, (.int64 552)⟩), (0x6000faf0#32, 4, .MULHU .a4 .t0 .t2),
  (0x6000faf4#32, 4, .SW .a4 ⟨.sp, (.int64 408)⟩), (0x6000faf8#32, 4, .MUL .a4 .t0 .s1),
  (0x6000fafc#32, 4, .SW .a4 ⟨.sp, (.int64 588)⟩), (0x6000fb00#32, 4, .MULHU .a4 .t0 .s1),
  (0x6000fb04#32, 4, .SW .a4 ⟨.sp, (.int64 440)⟩), (0x6000fb08#32, 4, .MUL .a4 .t0 .a3),
  (0x6000fb0c#32, 4, .SW .a4 ⟨.sp, (.int64 592)⟩), (0x6000fb10#32, 4, .MULHU .a4 .t0 .a3),
  (0x6000fb14#32, 4, .SW .a4 ⟨.sp, (.int64 452)⟩), (0x6000fb18#32, 4, .MUL .a4 .t0 .a2),
  (0x6000fb1c#32, 4, .SW .a4 ⟨.sp, (.int64 596)⟩), (0x6000fb20#32, 4, .MULHU .a4 .t0 .a2),
  (0x6000fb24#32, 4, .SW .a4 ⟨.sp, (.int64 456)⟩), (0x6000fb28#32, 4, .MUL .a4 .t0 .a1),
  (0x6000fb2c#32, 4, .SW .a4 ⟨.sp, (.int64 460)⟩), (0x6000fb30#32, 4, .MULHU .a4 .t0 .a1),
  (0x6000fb34#32, 4, .SW .a4 ⟨.sp, (.int64 312)⟩), (0x6000fb38#32, 4, .MULHU .a4 .t4 .s1),
  (0x6000fb3c#32, 2, .SW .a4 ⟨.sp, (.int64 16)⟩), (0x6000fb3e#32, 4, .MUL .a4 .t4 .s1),
  (0x6000fb42#32, 2, .SW .a4 ⟨.sp, (.int64 96)⟩), (0x6000fb44#32, 4, .MULHU .ra .t4 .a2),
  (0x6000fb48#32, 4, .MUL .a4 .t4 .a2), (0x6000fb4c#32, 2, .SW .a4 ⟨.sp, (.int64 60)⟩),
  (0x6000fb4e#32, 4, .MUL .a4 .t5 .s1), (0x6000fb52#32, 4, .SW .a4 ⟨.sp, (.int64 644)⟩),
  (0x6000fb56#32, 4, .MULHU .a4 .t5 .s1), (0x6000fb5a#32, 4, .SW .a4 ⟨.sp, (.int64 580)⟩),
  (0x6000fb5e#32, 4, .MUL .a4 .a0 .s1), (0x6000fb62#32, 2, .SW .a4 ⟨.sp, (.int64 100)⟩),
  (0x6000fb64#32, 4, .MULHU .a4 .a0 .s1), (0x6000fb68#32, 2, .SW .a4 ⟨.sp, (.int64 88)⟩),
  (0x6000fb6a#32, 4, .MUL .a4 .s5 .s7), (0x6000fb6e#32, 2, .SW .a4 ⟨.sp, (.int64 72)⟩)
] -- 90 insns

private noncomputable def tr_mul_p1_5 : List (BitVec 32 × Nat × Operation) := [
  (0x6000fb70#32, 4, .MULHU .a4 .s5 .s7), (0x6000fb74#32, 2, .SW .a4 ⟨.sp, (.int64 12)⟩),
  (0x6000fb76#32, 4, .MUL .a4 .s5 .a1), (0x6000fb7a#32, 2, .SW .a4 ⟨.sp, (.int64 20)⟩),
  (0x6000fb7c#32, 4, .MULHU .s7 .s5 .a1), (0x6000fb80#32, 4, .MUL .a4 .s5 .s10),
  (0x6000fb84#32, 2, .SW .a4 ⟨.sp, (.int64 24)⟩), (0x6000fb86#32, 4, .MULHU .s9 .s5 .s10),
  (0x6000fb8a#32, 4, .MUL .a4 .s5 .t2), (0x6000fb8e#32, 2, .SW .a4 ⟨.sp, (.int64 28)⟩),
  (0x6000fb90#32, 4, .MULHU .s3 .s5 .t2), (0x6000fb94#32, 2, .ADD .a4 .x0 .s11),
  (0x6000fb96#32, 4, .MUL .a5 .s5 .s11), (0x6000fb9a#32, 2, .SW .a5 ⟨.sp, (.int64 32)⟩),
  (0x6000fb9c#32, 4, .MULHU .s4 .s5 .s11), (0x6000fba0#32, 4, .MUL .s11 .s0 .s11),
  (0x6000fba4#32, 4, .MULHU .s5 .s0 .a4), (0x6000fba8#32, 4, .MUL .t0 .s0 .a3),
  (0x6000fbac#32, 4, .MULHU .a7 .s0 .a3), (0x6000fbb0#32, 4, .MUL .t1 .s0 .a1),
  (0x6000fbb4#32, 4, .MULHU .a4 .s0 .a1), (0x6000fbb8#32, 4, .MUL .t4 .s0 .s10),
  (0x6000fbbc#32, 4, .MULHU .a5 .s0 .s10), (0x6000fbc0#32, 4, .MUL .s8 .s0 .t2),
  (0x6000fbc4#32, 4, .MULHU .a6 .s0 .t2), (0x6000fbc8#32, 4, .MULHU .s1 .s6 .t2),
  (0x6000fbcc#32, 2, .SW .s1 ⟨.sp, (.int64 8)⟩), (0x6000fbce#32, 4, .MUL .s1 .s6 .t2),
  (0x6000fbd2#32, 2, .SW .s1 ⟨.sp, (.int64 76)⟩), (0x6000fbd4#32, 4, .MULHU .t2 .s6 .a3),
  (0x6000fbd8#32, 4, .MUL .s1 .s6 .a3), (0x6000fbdc#32, 2, .SW .s1 ⟨.sp, (.int64 44)⟩),
  (0x6000fbde#32, 4, .MULHU .t3 .s6 .a1), (0x6000fbe2#32, 4, .MUL .s0 .s6 .a1),
  (0x6000fbe6#32, 2, .SW .s0 ⟨.sp, (.int64 56)⟩), (0x6000fbe8#32, 4, .MULHU .s0 .s6 .s10),
  (0x6000fbec#32, 4, .MUL .s1 .s6 .s10), (0x6000fbf0#32, 2, .SW .s1 ⟨.sp, (.int64 68)⟩),
  (0x6000fbf2#32, 4, .MUL .s6 .t5 .s10), (0x6000fbf6#32, 4, .SW .s6 ⟨.sp, (.int64 560)⟩),
  (0x6000fbfa#32, 4, .MULHU .s1 .t5 .s10), (0x6000fbfe#32, 4, .SW .s1 ⟨.sp, (.int64 372)⟩),
  (0x6000fc02#32, 4, .MUL .s1 .t6 .s10), (0x6000fc06#32, 2, .SW .s1 ⟨.sp, (.int64 128)⟩),
  (0x6000fc08#32, 4, .MULHU .s1 .t6 .s10), (0x6000fc0c#32, 2, .SW .s1 ⟨.sp, (.int64 124)⟩),
  (0x6000fc0e#32, 4, .MUL .s1 .t6 .a3), (0x6000fc12#32, 2, .SW .s1 ⟨.sp, (.int64 104)⟩),
  (0x6000fc14#32, 4, .MULHU .s1 .t6 .a3), (0x6000fc18#32, 2, .SW .s1 ⟨.sp, (.int64 92)⟩),
  (0x6000fc1a#32, 4, .MUL .s1 .t6 .a1), (0x6000fc1e#32, 2, .SW .s1 ⟨.sp, (.int64 116)⟩),
  (0x6000fc20#32, 4, .MULHU .s1 .t6 .a1), (0x6000fc24#32, 2, .SW .s1 ⟨.sp, (.int64 112)⟩),
  (0x6000fc26#32, 4, .MUL .s1 .a0 .a2), (0x6000fc2a#32, 2, .SW .s1 ⟨.sp, (.int64 52)⟩),
  (0x6000fc2c#32, 4, .MULHU .t6 .a0 .a2), (0x6000fc30#32, 4, .MUL .a0 .t5 .a2),
  (0x6000fc34#32, 4, .SW .a0 ⟨.sp, (.int64 716)⟩), (0x6000fc38#32, 4, .MULHU .a0 .t5 .a2),
  (0x6000fc3c#32, 4, .SW .a0 ⟨.sp, (.int64 436)⟩), (0x6000fc40#32, 4, .MUL .a0 .t5 .a3),
  (0x6000fc44#32, 4, .SW .a0 ⟨.sp, (.int64 484)⟩), (0x6000fc48#32, 4, .MULHU .a0 .t5 .a3),
  (0x6000fc4c#32, 4, .SW .a0 ⟨.sp, (.int64 292)⟩), (0x6000fc50#32, 4, .MUL .a0 .s2 .a3),
  (0x6000fc54#32, 2, .SW .a0 ⟨.sp, (.int64 208)⟩), (0x6000fc56#32, 4, .MULHU .a0 .s2 .a3),
  (0x6000fc5a#32, 2, .SW .a0 ⟨.sp, (.int64 140)⟩), (0x6000fc5c#32, 4, .MUL .a0 .t5 .a1),
  (0x6000fc60#32, 4, .SW .a0 ⟨.sp, (.int64 480)⟩), (0x6000fc64#32, 4, .MULHU .a0 .t5 .a1),
  (0x6000fc68#32, 4, .SW .a0 ⟨.sp, (.int64 300)⟩), (0x6000fc6c#32, 4, .MUL .a0 .s2 .a1),
  (0x6000fc70#32, 2, .SW .a0 ⟨.sp, (.int64 216)⟩), (0x6000fc72#32, 4, .MULHU .a0 .s2 .a1),
  (0x6000fc76#32, 2, .SW .a0 ⟨.sp, (.int64 148)⟩)
] -- 77 insns

private theorem chk_mul_p1_1 : boot0CheckTrace tr_mul_p1_1 := by decide
private theorem chk_mul_p1_2 : boot0CheckTrace tr_mul_p1_2 := by decide
private theorem chk_mul_p1_3 : boot0CheckTrace tr_mul_p1_3 := by decide
private theorem chk_mul_p1_4 : boot0CheckTrace tr_mul_p1_4 := by decide
private theorem chk_mul_p1_5 : boot0CheckTrace tr_mul_p1_5 := by decide

private noncomputable def runMulP1_5 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_mul_p1_1 cs0 with
  | none => none
  | some cs1 =>
    match cryptoSymTraceV2 tr_mul_p1_2 cs1 with
    | none => none
    | some cs2 =>
      match cryptoSymTraceV2 tr_mul_p1_3 cs2 with
      | none => none
      | some cs3 =>
        match cryptoSymTraceV2 tr_mul_p1_4 cs3 with
        | none => none
        | some cs4 => cryptoSymTraceV2 tr_mul_p1_5 cs4

private theorem runMulP1_5_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runMulP1_5 cs0).map summary = some exp) :
    ∃ (cs5 : CryptoSymStateV2) (st5 : MmioState 32),
      Boot0Steps env 437 st0 st5 ∧ st5.mmioLog = st0.mmioLog ∧
      cs5.Matches frame st5 ∧ summary cs5 = exp := by
  obtain ⟨cs5, hR, hEq⟩ := option_map_some_exists hRun
  unfold runMulP1_5 at hR
  cases h1 : cryptoSymTraceV2 tr_mul_p1_1 cs0 with
  | none => rw [h1] at hR; cases hR
  | some cs1 =>
    rw [h1] at hR; dsimp only at hR
    cases h2 : cryptoSymTraceV2 tr_mul_p1_2 cs1 with
    | none => rw [h2] at hR; cases hR
    | some cs2 =>
      rw [h2] at hR; dsimp only at hR
      cases h3 : cryptoSymTraceV2 tr_mul_p1_3 cs2 with
      | none => rw [h3] at hR; cases hR
      | some cs3 =>
        rw [h3] at hR; dsimp only at hR
        cases h4 : cryptoSymTraceV2 tr_mul_p1_4 cs3 with
        | none => rw [h4] at hR; cases hR
        | some cs4 =>
          rw [h4] at hR; dsimp only at hR
          obtain ⟨st1, hB1, hL1, hM1⟩ :=
            cryptoSymTraceV2_sound env tr_mul_p1_1 chk_mul_p1_1 hMatch h1
          obtain ⟨st2, hB2, hL2, hM2⟩ :=
            cryptoSymTraceV2_sound env tr_mul_p1_2 chk_mul_p1_2 hM1 h2
          obtain ⟨st3, hB3, hL3, hM3⟩ :=
            cryptoSymTraceV2_sound env tr_mul_p1_3 chk_mul_p1_3 hM2 h3
          obtain ⟨st4, hB4, hL4, hM4⟩ :=
            cryptoSymTraceV2_sound env tr_mul_p1_4 chk_mul_p1_4 hM3 h4
          obtain ⟨st5, hB5, hL5, hM5⟩ :=
            cryptoSymTraceV2_sound env tr_mul_p1_5 chk_mul_p1_5 hM4 hR
          exact ⟨cs5, st5, (((hB1.trans hB2).trans hB3).trans hB4).trans hB5,
            by rw [hL5, hL4, hL3, hL2, hL1], hM5, hEq⟩

/-! ## 3. Clean Phase-1 Exit Checkpoint (`idx = 437`, `0x6000_fc78`) Parameterized by `(lo, hi)` -/

private noncomputable def mulRawLo (a b : Fin 10 → BitVec 32) (i j : Fin 10) : BitVec 32 :=
  if j.val = 0 ∧ (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 9) then
    mulFactorB b i j * mulFactorA a i j
  else if i.val = 9 ∧ (j.val = 4 ∨ j.val = 6 ∨ j.val = 8) then
    (0#32 + mulFactorA a i j) * mulFactorB b i j
  else
    mulFactorA a i j * mulFactorB b i j

private noncomputable def mulRawHi (a b : Fin 10 → BitVec 32) (i j : Fin 10) : BitVec 32 :=
  if j.val = 0 ∧ (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 9) then
    rvMulhu (mulFactorB b i j) (mulFactorA a i j)
  else if i.val = 9 ∧ (j.val = 4 ∨ j.val = 6 ∨ j.val = 8) then
    rvMulhu (0#32 + mulFactorA a i j) (mulFactorB b i j)
  else if i.val = 3 ∧ j.val = 5 then
    rvMulhu (mulFactorA a i j) (0#32 + mulFactorB b i j)
  else
    rvMulhu (mulFactorA a i j) (mulFactorB b i j)

private theorem rvMulhu_comm (x y : BitVec 32) : rvMulhu x y = rvMulhu y x := by
  unfold rvMulhu; rw [BitVec.mul_comm]

private theorem mulRawLo_eq (a b : Fin 10 → BitVec 32) :
    mulRawLo a b = fun i j => u64Lo (fe2625MulProd a b i j) := by
  funext i j; unfold mulRawLo fe2625MulProd u64Lo
  split
  · rw [BitVec.mul_comm]; exact u32_mul_lo _ _
  · split
    · rw [BitVec.zero_add]; exact u32_mul_lo _ _
    · exact u32_mul_lo _ _

private theorem mulRawHi_eq (a b : Fin 10 → BitVec 32) :
    mulRawHi a b = fun i j => u64Hi (fe2625MulProd a b i j) := by
  funext i j; unfold mulRawHi fe2625MulProd u64Hi
  split
  · rw [rvMulhu_comm]; exact u32_mul_hi _ _
  · split
    · rw [BitVec.zero_add]; exact u32_mul_hi _ _
    · split
      · rw [BitVec.zero_add]; exact u32_mul_hi _ _
      · exact u32_mul_hi _ _

@[expose] def mulTree437_0 (stackW : Nat → BitVec 32) (rf : RegFile 32)
    (lo : Fin 10 → Fin 10 → BitVec 32) (hi : Fin 10 → Fin 10 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (stackW 0)) (.leaf (lo (f10 7) (f10 2)))
        (.leaf (lo (f10 0) (f10 1))) (.leaf (stackW 192)))
      (.node (.leaf (hi (f10 7) (f10 4))) (.leaf (hi (f10 3) (f10 0)))
        (.leaf (lo (f10 4) (f10 9))) (.leaf (rf.X22)))
      (.node (.leaf (lo (f10 7) (f10 1))) (.leaf (hi (f10 4) (f10 5)))
        (.leaf (hi (f10 4) (f10 2))) (.leaf (stackW 224)))
      (.node (.leaf (lo (f10 1) (f10 4))) (.leaf ((hi (f10 1) (f10 4) + hi (f10 3) (f10 2))))
        (.leaf (hi (f10 8) (f10 0))) (.leaf (stackW 240)))
    )
    (.node
      (.node (.leaf (hi (f10 7) (f10 6))) (.leaf (hi (f10 7) (f10 0)))
        (.leaf (lo (f10 0) (f10 4))) (.leaf (stackW 196)))
      (.node (.leaf (hi (f10 3) (f10 8))) (.leaf (hi (f10 4) (f10 1)))
        (.leaf (lo (f10 6) (f10 7))) (.leaf (rf.X18)))
      (.node (.leaf (hi (f10 5) (f10 2))) (.leaf (lo (f10 0) (f10 7)))
        (.leaf (lo (f10 2) (f10 4))) (.leaf (stackW 228)))
      (.node (.leaf (lo (f10 9) (f10 7))) (.leaf (lo (f10 2) (f10 7)))
        (.leaf (lo (f10 8) (f10 2))) (.leaf (stackW 244)))
    )
    (.node
      (.node (.leaf (lo (f10 1) (f10 5))) (.leaf (hi (f10 0) (f10 7)))
        (.leaf (lo (f10 4) (f10 6))) (.leaf (stackW 200)))
      (.node (.leaf (lo (f10 7) (f10 6))) (.leaf (lo (f10 9) (f10 0)))
        (.leaf (lo (f10 6) (f10 5))) (.leaf (stackW 216)))
      (.node (.leaf (lo (f10 7) (f10 5))) (.leaf (hi (f10 2) (f10 1)))
        (.leaf (hi (f10 6) (f10 0))) (.leaf (stackW 232)))
      (.node (.leaf (hi (f10 9) (f10 2))) (.leaf (lo (f10 8) (f10 9)))
        (.leaf (stackW 184)) (.leaf (stackW 248)))
    )
    (.node
      (.node (.leaf (hi (f10 5) (f10 5))) (.leaf (lo (f10 9) (f10 3)))
        (.leaf (lo (f10 8) (f10 1))) (.leaf (rf.X26)))
      (.node (.leaf (hi (f10 7) (f10 9))) (.leaf (hi (f10 0) (f10 4)))
        (.leaf (lo (f10 0) (f10 0))) (.leaf (stackW 220)))
      (.node (.leaf (lo (f10 9) (f10 4))) (.leaf (hi (f10 1) (f10 0)))
        (.leaf (hi (f10 6) (f10 2))) (.leaf (stackW 236)))
      (.node (.leaf (lo (f10 5) (f10 4))) (.leaf (lo (f10 4) (f10 1)))
        (.leaf (stackW 188)) (.leaf (stackW 252)))
    )

@[expose] def mulTree437_1 (stackW : Nat → BitVec 32) (pOut : BitVec 32) (rf : RegFile 32)
    (lo : Fin 10 → Fin 10 → BitVec 32) (hi : Fin 10 → Fin 10 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (stackW 1)) (.leaf (hi (f10 9) (f10 3)))
        (.leaf (lo (f10 4) (f10 3))) (.leaf (stackW 193)))
      (.node (.leaf (lo (f10 5) (f10 1))) (.leaf (hi (f10 2) (f10 8)))
        (.leaf (hi (f10 8) (f10 6))) (.leaf (rf.X21)))
      (.node (.leaf (lo (f10 7) (f10 4))) (.leaf ((hi (f10 3) (f10 4) + hi (f10 1) (f10 6))))
        (.leaf (lo (f10 8) (f10 6))) (.leaf (stackW 225)))
      (.node (.leaf (lo (f10 3) (f10 6))) (.leaf (hi (f10 6) (f10 7)))
        (.leaf (lo (f10 6) (f10 2))) (.leaf (stackW 241)))
    )
    (.node
      (.node (.leaf (lo (f10 1) (f10 9))) (.leaf (hi (f10 9) (f10 0)))
        (.leaf (lo (f10 6) (f10 1))) (.leaf (stackW 197)))
      (.node (.leaf (lo (f10 5) (f10 6))) (.leaf (hi (f10 2) (f10 9)))
        (.leaf (lo (f10 6) (f10 8))) (.leaf (rf.X9)))
      (.node (.leaf (hi (f10 9) (f10 9))) (.leaf (hi (f10 4) (f10 7)))
        (.leaf (hi (f10 4) (f10 4))) (.leaf (stackW 229)))
      (.node (.leaf (lo (f10 7) (f10 3))) (.leaf (hi (f10 2) (f10 0)))
        (.leaf (pOut)) (.leaf (stackW 245)))
    )
    (.node
      (.node (.leaf (hi (f10 5) (f10 8))) (.leaf (hi (f10 8) (f10 7)))
        (.leaf (lo (f10 4) (f10 7))) (.leaf (stackW 201)))
      (.node (.leaf (lo (f10 9) (f10 6))) (.leaf (hi (f10 4) (f10 3)))
        (.leaf (hi (f10 4) (f10 0))) (.leaf (stackW 217)))
      (.node (.leaf (hi (f10 5) (f10 4))) (.leaf (hi (f10 4) (f10 8)))
        (.leaf (lo (f10 2) (f10 6))) (.leaf (stackW 233)))
      (.node (.leaf (lo (f10 9) (f10 2))) (.leaf (lo (f10 8) (f10 7)))
        (.leaf (stackW 185)) (.leaf (stackW 249)))
    )
    (.node
      (.node (.leaf (lo (f10 9) (f10 8))) (.leaf (hi (f10 2) (f10 5)))
        (.leaf (lo (f10 0) (f10 8))) (.leaf (rf.X25)))
      (.node (.leaf (lo (f10 7) (f10 9))) (.leaf (hi (f10 8) (f10 1)))
        (.leaf (hi (f10 8) (f10 4))) (.leaf (stackW 221)))
      (.node (.leaf (hi (f10 1) (f10 2))) (.leaf (hi (f10 8) (f10 8)))
        (.leaf (lo (f10 8) (f10 3))) (.leaf (stackW 237)))
      (.node (.leaf (lo (f10 1) (f10 2))) (.leaf (lo (f10 2) (f10 9)))
        (.leaf (stackW 189)) (.leaf (stackW 253)))
    )

@[expose] def mulTree437_2 (stackW : Nat → BitVec 32) (rf : RegFile 32)
    (lo : Fin 10 → Fin 10 → BitVec 32) (hi : Fin 10 → Fin 10 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (hi (f10 5) (f10 3))) (.leaf (lo (f10 9) (f10 5)))
        (.leaf (lo (f10 0) (f10 2))) (.leaf (stackW 194)))
      (.node (.leaf (lo (f10 1) (f10 7))) (.leaf (hi (f10 0) (f10 9)))
        (.leaf (lo (f10 1) (f10 0))) (.leaf (rf.X20)))
      (.node (.leaf (lo (f10 3) (f10 8))) (.leaf (hi (f10 0) (f10 6)))
        (.leaf (hi (f10 8) (f10 3))) (.leaf (stackW 226)))
      (.node (.leaf (hi (f10 7) (f10 3))) (.leaf (hi (f10 6) (f10 8)))
        (.leaf (lo (f10 8) (f10 0))) (.leaf (stackW 242)))
    )
    (.node
      (.node (.leaf (lo (f10 1) (f10 1))) (.leaf (lo (f10 9) (f10 1)))
        (.leaf (lo (f10 4) (f10 5))) (.leaf (stackW 198)))
      (.node (.leaf (hi (f10 9) (f10 6))) (.leaf (lo (f10 7) (f10 0)))
        (.leaf (hi (f10 2) (f10 4))) (.leaf (rf.X8)))
      (.node (.leaf (hi (f10 3) (f10 6))) (.leaf (hi (f10 6) (f10 3)))
        (.leaf (lo (f10 4) (f10 0))) (.leaf (stackW 230)))
      (.node (.leaf (lo (f10 9) (f10 9))) (.leaf (hi (f10 6) (f10 5)))
        (.leaf (stackW 182)) (.leaf (stackW 246)))
    )
    (.node
      (.node (.leaf (hi (f10 5) (f10 6))) (.leaf (hi (f10 2) (f10 3)))
        (.leaf (lo (f10 6) (f10 3))) (.leaf (stackW 202)))
      (.node (.leaf (lo (f10 7) (f10 7))) (.leaf (hi (f10 0) (f10 2)))
        (.leaf (hi (f10 8) (f10 5))) (.leaf (stackW 218)))
      (.node (.leaf (lo (f10 3) (f10 2))) (.leaf (hi (f10 4) (f10 9)))
        (.leaf (lo (f10 8) (f10 4))) (.leaf (stackW 234)))
      (.node (.leaf (lo (f10 1) (f10 8))) (.leaf (lo (f10 2) (f10 8)))
        (.leaf (stackW 186)) (.leaf (stackW 250)))
    )
    (.node
      (.node (.leaf (lo (f10 5) (f10 9))) (.leaf (hi (f10 6) (f10 9)))
        (.leaf (lo (f10 2) (f10 1))) (.leaf (rf.X24)))
      (.node (.leaf (lo (f10 5) (f10 5))) (.leaf (hi (f10 6) (f10 1)))
        (.leaf (hi (f10 2) (f10 6))) (.leaf (stackW 222)))
      (.node (.leaf (hi (f10 1) (f10 8))) (.leaf (hi (f10 6) (f10 6)))
        (.leaf (lo (f10 4) (f10 4))) (.leaf (stackW 238)))
      (.node (.leaf (hi (f10 9) (f10 1))) (.leaf (hi (f10 6) (f10 4)))
        (.leaf (stackW 190)) (.leaf (stackW 254)))
    )

@[expose] def mulTree437_3 (stackW : Nat → BitVec 32) (ra : BitVec 32) (rf : RegFile 32)
    (lo : Fin 10 → Fin 10 → BitVec 32) (hi : Fin 10 → Fin 10 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (hi (f10 1) (f10 7))) (.leaf (hi (f10 5) (f10 0)))
        (.leaf (lo (f10 0) (f10 3))) (.leaf (stackW 195)))
      (.node (.leaf (lo (f10 5) (f10 3))) (.leaf (lo (f10 5) (f10 0)))
        (.leaf (lo (f10 6) (f10 6))) (.leaf (rf.X19)))
      (.node (.leaf (hi (f10 9) (f10 7))) (.leaf (hi (f10 4) (f10 6)))
        (.leaf (hi (f10 8) (f10 2))) (.leaf (stackW 227)))
      (.node (.leaf (lo (f10 1) (f10 6))) (.leaf (lo (f10 6) (f10 9)))
        (.leaf (lo (f10 8) (f10 8))) (.leaf (stackW 243)))
    )
    (.node
      (.node (.leaf (lo (f10 1) (f10 3))) (.leaf (hi (f10 0) (f10 5)))
        (.leaf (lo (f10 0) (f10 6))) (.leaf (stackW 199)))
      (.node (.leaf (hi (f10 7) (f10 7))) (.leaf (hi (f10 0) (f10 1)))
        (.leaf (lo (f10 2) (f10 0))) (.leaf (ra)))
      (.node (.leaf (hi (f10 7) (f10 5))) (.leaf (hi (f10 0) (f10 8)))
        (.leaf (lo (f10 8) (f10 5))) (.leaf (stackW 231)))
      (.node (.leaf (lo (f10 5) (f10 2))) (.leaf (lo (f10 3) (f10 0)))
        (.leaf (stackW 183)) (.leaf (stackW 247)))
    )
    (.node
      (.node (.leaf (lo (f10 5) (f10 7))) (.leaf (hi (f10 8) (f10 9)))
        (.leaf (hi (f10 2) (f10 2))) (.leaf (rf.X27)))
      (.node (.leaf (lo (f10 5) (f10 8))) (.leaf (hi (f10 0) (f10 3)))
        (.leaf (lo (f10 6) (f10 4))) (.leaf (stackW 219)))
      (.node (.leaf (hi (f10 9) (f10 4))) (.leaf (lo (f10 2) (f10 3)))
        (.leaf (lo (f10 4) (f10 2))) (.leaf (stackW 235)))
      (.node (.leaf (hi (f10 9) (f10 5))) (.leaf (lo (f10 0) (f10 9)))
        (.leaf (stackW 187)) (.leaf (stackW 251)))
    )
    (.node
      (.node (.leaf (lo (f10 7) (f10 8))) (.leaf (hi (f10 2) (f10 7)))
        (.leaf (lo (f10 4) (f10 8))) (.leaf (rf.X23)))
      (.node (.leaf (hi (f10 7) (f10 1))) (.leaf (lo (f10 0) (f10 5)))
        (.leaf (lo (f10 2) (f10 2))) (.leaf (stackW 223)))
      (.node (.leaf (lo (f10 3) (f10 4))) (.leaf (lo (f10 2) (f10 5)))
        (.leaf (lo (f10 6) (f10 0))) (.leaf (stackW 239)))
      (.node (.leaf (hi (f10 7) (f10 2))) (.leaf (hi (f10 0) (f10 0)))
        (.leaf (stackW 191)) (.leaf (stackW 255)))
    )

@[expose] def mulTree437 (stackW : Nat → BitVec 32) (pOut ra : BitVec 32) (rf : RegFile 32)
    (lo hi : Fin 10 → Fin 10 → BitVec 32) : WordTree4 :=
  .node (mulTree437_0 stackW rf lo hi)
        (mulTree437_1 stackW pOut rf lo hi)
        (mulTree437_2 stackW rf lo hi)
        (mulTree437_3 stackW ra rf lo hi)

private structure MulP1RegsA437 where
  pc : BitVec 32
  sp : BitVec 32
  r_a4 : BitVec 32
  r_a5 : BitVec 32
  r_a6 : BitVec 32
  r_a7 : BitVec 32
  r_ra : BitVec 32
  r_s0 : BitVec 32
  r_s11 : BitVec 32
  r_s3 : BitVec 32
  r_s4 : BitVec 32
  r_s5 : BitVec 32

private structure MulP1RegsB437 where
  r_s7 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t6 : BitVec 32

private structure MulP1Ckpt437 where
  ra  : MulP1RegsA437
  rb  : MulP1RegsB437
  mem : CryptoMemV2

private noncomputable def mulP1Summary437 (cs : CryptoSymStateV2) : MulP1Ckpt437 where
  ra := {
    pc := cs.pc,
    sp := (cs.regs.get .sp).eval,
    r_a4 := (cs.regs.get .a4).eval,
    r_a5 := (cs.regs.get .a5).eval,
    r_a6 := (cs.regs.get .a6).eval,
    r_a7 := (cs.regs.get .a7).eval,
    r_ra := (cs.regs.get .ra).eval,
    r_s0 := (cs.regs.get .s0).eval,
    r_s11 := (cs.regs.get .s11).eval,
    r_s3 := (cs.regs.get .s3).eval,
    r_s4 := (cs.regs.get .s4).eval,
    r_s5 := (cs.regs.get .s5).eval
  }
  rb := {
    r_s7 := (cs.regs.get .s7).eval,
    r_s8 := (cs.regs.get .s8).eval,
    r_s9 := (cs.regs.get .s9).eval,
    r_t0 := (cs.regs.get .t0).eval,
    r_t1 := (cs.regs.get .t1).eval,
    r_t2 := (cs.regs.get .t2).eval,
    r_t3 := (cs.regs.get .t3).eval,
    r_t4 := (cs.regs.get .t4).eval,
    r_t6 := (cs.regs.get .t6).eval
  }
  mem := cs.mem

private noncomputable def mulP1Exp437 (mulSp pOut pA pB ra : BitVec 32)
    (stackW aW bW : Nat → BitVec 32) (rf : RegFile 32)
    (lo hi : Fin 10 → Fin 10 → BitVec 32) : MulP1Ckpt437 where
  ra := {
    pc := 0x6000fc78#32,
    sp := mulSp + 0#32,
    r_a4 := hi (f10 3) (f10 9),
    r_a5 := hi (f10 3) (f10 1),
    r_a6 := hi (f10 3) (f10 3),
    r_a7 := hi (f10 3) (f10 7),
    r_ra := hi (f10 7) (f10 8),
    r_s0 := hi (f10 5) (f10 1),
    r_s11 := lo (f10 3) (f10 5),
    r_s3 := hi (f10 1) (f10 3),
    r_s4 := hi (f10 1) (f10 5),
    r_s5 := hi (f10 3) (f10 5)
  }
  rb := {
    r_s7 := hi (f10 1) (f10 9),
    r_s8 := lo (f10 3) (f10 3),
    r_s9 := hi (f10 1) (f10 1),
    r_t0 := lo (f10 3) (f10 7),
    r_t1 := lo (f10 3) (f10 9),
    r_t2 := hi (f10 5) (f10 7),
    r_t3 := hi (f10 5) (f10 9),
    r_t4 := lo (f10 3) (f10 1),
    r_t6 := hi (f10 9) (f10 8)
  }
  mem := CryptoMemV2.mk
    (.wordTree mulSp 4 216 (mulTree437 stackW pOut ra rf lo hi))
    (.word pA 10 aW) (.word pB 10 bW) .empty .empty .empty

@[expose] def mulRegsOvs437 (mulSp : BitVec 32)
    (lo hi : Fin 10 → Fin 10 → BitVec 32) : List (Reg × RVal) :=
  [ (.sp, .ptr 0 mulSp 0#32)
  , (.a4, .val (hi (f10 3) (f10 9)))
  , (.a5, .val (hi (f10 3) (f10 1)))
  , (.a6, .val (hi (f10 3) (f10 3)))
  , (.a7, .val (hi (f10 3) (f10 7)))
  , (.ra, .val (hi (f10 7) (f10 8)))
  , (.s0, .val (hi (f10 5) (f10 1)))
  , (.s11, .val (lo (f10 3) (f10 5)))
  , (.s3, .val (hi (f10 1) (f10 3)))
  , (.s4, .val (hi (f10 1) (f10 5)))
  , (.s5, .val (hi (f10 3) (f10 5)))
  , (.s7, .val (hi (f10 1) (f10 9)))
  , (.s8, .val (lo (f10 3) (f10 3)))
  , (.s9, .val (hi (f10 1) (f10 1)))
  , (.t0, .val (lo (f10 3) (f10 7)))
  , (.t1, .val (lo (f10 3) (f10 9)))
  , (.t2, .val (hi (f10 5) (f10 7)))
  , (.t3, .val (hi (f10 5) (f10 9)))
  , (.t4, .val (lo (f10 3) (f10 1)))
  , (.t6, .val (hi (f10 9) (f10 8)))
  ]

/-- **Phase 1 Machine-Code Theorem (`fe2625_mul_phase1_correct`, `437` `Boot0Steps`, `<= std3`):**
Executes `0x6000_f630..0x6000_fc78` on `bao1x-boot0.img`, computing all `100` 64-bit partial
products `fe2625MulProd a b i j` and landing in the clean re-abstracted state at `0x6000_fc78`! -/
theorem fe2625_mul_phase1_correct (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp pOut pA pB ra : BitVec 32)
    (stackW aW bW : Nat → BitVec 32)
    (hPc : st0.mach.pc = pc64 0x6000_f630#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp + 864#32)
    (hA0 : st0.mach.data.regs.get .a0 = pOut)
    (hA1 : st0.mach.data.regs.get .a1 = pA)
    (hA2 : st0.mach.data.regs.get .a2 = pB)
    (hRa : st0.mach.data.regs.get .ra = ra)
    (hStV : (CryptoRegionV2.word mulSp 216 stackW).Valid)
    (hAV : (CryptoRegionV2.word pA 10 aW).Valid)
    (hBV : (CryptoRegionV2.word pB 10 bW).Valid)
    (hMem : st0.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 216 stackW).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame) :
    let a : Fin 10 → BitVec 32 := fun i => aW i.val
    let b : Fin 10 → BitVec 32 := fun i => bW i.val
    let lo : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Lo (fe2625MulProd a b i j)
    let hi : Fin 10 → Fin 10 → BitVec 32 := fun i j => u64Hi (fe2625MulProd a b i j)
    ∃ st437, Boot0Steps env 437 st0 st437 ∧ st437.mmioLog = st0.mmioLog ∧
      (CryptoSymStateV2.mk 0x6000_fc78#32
        (mkCryptoRegsV2 st437.mach.data.regs (mulRegsOvs437 mulSp lo hi))
        (CryptoMemV2.mk
          (.wordTree mulSp 4 216 (mulTree437 stackW pOut ra st0.mach.data.regs lo hi))
          .empty .empty .empty .empty .empty)).Matches
        ((CryptoRegionV2.word pA 10 aW).asSep ⋆ (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame)
        st437 := by
  intro a b lo hi
  have hTreeV : (CryptoRegionV2.wordTree mulSp 4 216 (WordTree4.ofFn 4 stackW)).Valid :=
    ⟨hStV.1, hStV.2, by decide, WordTree4.wf_ofFn 4 stackW⟩
  have hMemT : st0.mach.data.dmem =⋆
      (CryptoRegionV2.wordTree mulSp 4 216 (WordTree4.ofFn 4 stackW)).asSep ⋆
      (CryptoRegionV2.word pA 10 aW).asSep ⋆
      (CryptoRegionV2.word pB 10 bW).asSep ⋆ frame := by
    rwa [← wordRegionV2_eq_wordTree mulSp 4 216 stackW (by decide)]
  let m0 := CryptoMemV2.mk (.wordTree mulSp 4 216 (WordTree4.ofFn 4 stackW))
    (.word pA 10 aW) (.word pB 10 bW) .empty .empty .empty
  have hM0 : m0.Matches frame st0.mach.data.dmem :=
    cryptoMemV2_mk3_matches hTreeV hAV hBV hMemT
  let r0 := mkCryptoRegsV2 st0.mach.data.regs
    [(.sp, .ptr 0 mulSp 864#32), (.a0, .val pOut), (.a1, .ptr 1 pA 0#32),
     (.a2, .ptr 2 pB 0#32), (.ra, .val ra)]
  have hAg0 : r0.agrees m0 st0.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp, rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hA1, rfl⟩
    · exact ⟨by simp, by dsimp only [RVal.eval]; rw [BitVec.add_zero]; exact hA2, rfl⟩
    · exact ⟨by simp, hRa, trivial⟩
  have hRun : (runMulP1_5 ⟨0x6000_f630#32, r0, m0⟩).map mulP1Summary437 =
      some (mulP1Exp437 mulSp pOut pA pB ra stackW aW bW st0.mach.data.regs
        (mulRawLo a b) (mulRawHi a b)) := rfl
  obtain ⟨cs5, st5, hB5, hLog5, ⟨hPc5, hAg, hMem5⟩, hEq⟩ :=
    runMulP1_5_sound env ⟨0x6000_f630#32, r0, m0⟩ frame st0 mulP1Summary437 _
      ⟨hPc, hAg0, hM0⟩ hRun
  rw [mulRawLo_eq, mulRawHi_eq] at hEq
  have hMemEq : cs5.mem = CryptoMemV2.mk
      (.wordTree mulSp 4 216 (mulTree437 stackW pOut ra st0.mach.data.regs lo hi))
      (.word pA 10 aW) (.word pB 10 bW) .empty .empty .empty :=
    congrArg MulP1Ckpt437.mem hEq
  rw [hMemEq] at hMem5
  obtain ⟨hT5V, _, _, hSep5⟩ := cryptoMemV2_mk3_unmatch hMem5
  refine ⟨st5, hB5, hLog5, ?_, ?_,
    cryptoMemV2_mk1_matches hT5V (by simpa only [Std.ExtHashMap.sep_assoc] using hSep5)⟩
  · exact hPc5.trans (congrArg pc64 (congrArg (fun x => x.ra.pc) hEq))
  · apply mkCryptoRegsV2_agrees; intro p hp
    simp only [mulRegsOvs437, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hAg .sp).1.trans (congrArg (fun x => x.ra.sp) hEq), rfl⟩
    · exact ⟨by simp, (hAg .a4).1.trans (congrArg (fun x => x.ra.r_a4) hEq), trivial⟩
    · exact ⟨by simp, (hAg .a5).1.trans (congrArg (fun x => x.ra.r_a5) hEq), trivial⟩
    · exact ⟨by simp, (hAg .a6).1.trans (congrArg (fun x => x.ra.r_a6) hEq), trivial⟩
    · exact ⟨by simp, (hAg .a7).1.trans (congrArg (fun x => x.ra.r_a7) hEq), trivial⟩
    · exact ⟨by simp, (hAg .ra).1.trans (congrArg (fun x => x.ra.r_ra) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s0).1.trans (congrArg (fun x => x.ra.r_s0) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s11).1.trans (congrArg (fun x => x.ra.r_s11) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s3).1.trans (congrArg (fun x => x.ra.r_s3) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s4).1.trans (congrArg (fun x => x.ra.r_s4) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s5).1.trans (congrArg (fun x => x.ra.r_s5) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s7).1.trans (congrArg (fun x => x.rb.r_s7) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s8).1.trans (congrArg (fun x => x.rb.r_s8) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s9).1.trans (congrArg (fun x => x.rb.r_s9) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t0).1.trans (congrArg (fun x => x.rb.r_t0) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t1).1.trans (congrArg (fun x => x.rb.r_t1) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t2).1.trans (congrArg (fun x => x.rb.r_t2) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t3).1.trans (congrArg (fun x => x.rb.r_t3) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t4).1.trans (congrArg (fun x => x.rb.r_t4) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t6).1.trans (congrArg (fun x => x.rb.r_t6) hEq), trivial⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.fe2625_mul_phase1_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fe2625_mul_phase1_correct

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.dalekMulRawSpec_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dalekMulRawSpec_mod_p25519

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.dalekReduceSpec63_mod_p25519'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dalekReduceSpec63_mod_p25519

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
