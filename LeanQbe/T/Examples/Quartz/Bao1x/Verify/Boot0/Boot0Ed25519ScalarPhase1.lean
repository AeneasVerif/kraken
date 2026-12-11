/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarSubL

/-!
# Phase-2B Tier 2C (Part 2): `Scalar29` Montgomery Algebra, Karatsuba Soundness,
& `Scalar29::montgomery_mul` Phase-1 Product Spill (`0x6000_e164..0x6000_e548`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarPhase1`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-`omega`-on-255-bit-sums, 100% self-contained:
1. Pure algebraic specifications & soundness for `Scalar29::mul_internal` (`dalekScalarMulInternal`,
   `scalarKaratsubaProd65`, `scalarKaratsubaRecombine`, `scalarKaratsubaRecombine_eq_schoolbook`),
   `Scalar29::montgomery_reduce` (`scalarMontPart1`, `scalarMontPart2`, `dalekScalarMontReduceSpec`,
   `dalekScalarMontReduceSpec_sound`), and `Scalar29::montgomery_mul` (`dalekScalarMontMulSpec`,
   `dalekScalarMontMulSpec_mod_L`).
2. Phase 1 of `Scalar29::montgomery_mul` (`0x6000_e164..0x6000_e548`, `303` branchless RV32IMAC
   insns in 4 `<= 76`-insn sub-traces, `65` Karatsuba `(mul, mulhu)` products into `120`-word
   depth-4 `WordTree4`) → `scalar29_mmul_phase1_correct`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Pure Specifications: Karatsuba 65 Products & Montgomery Reduction -/

/-- Low 32 bits of a 64-bit word. -/
@[expose] def s64Lo (x : BitVec 64) : BitVec 32 := x.extractLsb' 0 32

/-- High 32 bits of a 64-bit word. -/
@[expose] def s64Hi (x : BitVec 64) : BitVec 32 := x.extractLsb' 32 32

/-- Exact 65 Karatsuba 64-bit products computed by Phase 1 of `Scalar29::montgomery_mul`. -/
@[expose] def scalarKaratsubaProd65 (a b : Fin 9 → BitVec 32) (k : Fin 65) : BitVec 64 :=
  match k.val with
  |  0 => (a (f9 0)).zeroExtend 64 * (b (f9 0)).zeroExtend 64
  |  1 => (a (f9 0)).zeroExtend 64 * (b (f9 1)).zeroExtend 64
  |  2 => (a (f9 0)).zeroExtend 64 * (b (f9 2)).zeroExtend 64
  |  3 => (a (f9 0)).zeroExtend 64 * (b (f9 3)).zeroExtend 64
  |  4 => (a (f9 0)).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  |  5 => (a (f9 1)).zeroExtend 64 * (b (f9 0)).zeroExtend 64
  |  6 => (a (f9 1)).zeroExtend 64 * (b (f9 1)).zeroExtend 64
  |  7 => (a (f9 1)).zeroExtend 64 * (b (f9 2)).zeroExtend 64
  |  8 => (a (f9 1)).zeroExtend 64 * (b (f9 3)).zeroExtend 64
  |  9 => (a (f9 1)).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  | 10 => (a (f9 2)).zeroExtend 64 * (b (f9 0)).zeroExtend 64
  | 11 => (a (f9 2)).zeroExtend 64 * (b (f9 1)).zeroExtend 64
  | 12 => (a (f9 2)).zeroExtend 64 * (b (f9 2)).zeroExtend 64
  | 13 => (a (f9 2)).zeroExtend 64 * (b (f9 3)).zeroExtend 64
  | 14 => (a (f9 2)).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  | 15 => (a (f9 3)).zeroExtend 64 * (b (f9 0)).zeroExtend 64
  | 16 => (a (f9 3)).zeroExtend 64 * (b (f9 1)).zeroExtend 64
  | 17 => (a (f9 3)).zeroExtend 64 * (b (f9 2)).zeroExtend 64
  | 18 => (a (f9 3)).zeroExtend 64 * (b (f9 3)).zeroExtend 64
  | 19 => (a (f9 3)).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  | 20 => (a (f9 4)).zeroExtend 64 * (b (f9 0)).zeroExtend 64
  | 21 => (a (f9 4)).zeroExtend 64 * (b (f9 1)).zeroExtend 64
  | 22 => (a (f9 4)).zeroExtend 64 * (b (f9 2)).zeroExtend 64
  | 23 => (a (f9 4)).zeroExtend 64 * (b (f9 3)).zeroExtend 64
  | 24 => (a (f9 4)).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  | 25 => (a (f9 5)).zeroExtend 64 * (b (f9 5)).zeroExtend 64
  | 26 => (a (f9 5)).zeroExtend 64 * (b (f9 6)).zeroExtend 64
  | 27 => (a (f9 5)).zeroExtend 64 * (b (f9 7)).zeroExtend 64
  | 28 => (a (f9 5)).zeroExtend 64 * (b (f9 8)).zeroExtend 64
  | 29 => (a (f9 6)).zeroExtend 64 * (b (f9 5)).zeroExtend 64
  | 30 => (a (f9 6)).zeroExtend 64 * (b (f9 6)).zeroExtend 64
  | 31 => (a (f9 6)).zeroExtend 64 * (b (f9 7)).zeroExtend 64
  | 32 => (a (f9 6)).zeroExtend 64 * (b (f9 8)).zeroExtend 64
  | 33 => (a (f9 7)).zeroExtend 64 * (b (f9 5)).zeroExtend 64
  | 34 => (a (f9 7)).zeroExtend 64 * (b (f9 6)).zeroExtend 64
  | 35 => (a (f9 7)).zeroExtend 64 * (b (f9 7)).zeroExtend 64
  | 36 => (a (f9 7)).zeroExtend 64 * (b (f9 8)).zeroExtend 64
  | 37 => (a (f9 8)).zeroExtend 64 * (b (f9 5)).zeroExtend 64
  | 38 => (a (f9 8)).zeroExtend 64 * (b (f9 6)).zeroExtend 64
  | 39 => (a (f9 8)).zeroExtend 64 * (b (f9 7)).zeroExtend 64
  | 40 => (a (f9 8)).zeroExtend 64 * (b (f9 8)).zeroExtend 64
  | 41 => ((a (f9 0) + a (f9 5))).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
  | 42 => ((a (f9 0) + a (f9 5))).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64
  | 43 => ((a (f9 0) + a (f9 5))).zeroExtend 64 * ((b (f9 2) + b (f9 7))).zeroExtend 64
  | 44 => ((a (f9 0) + a (f9 5))).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
  | 45 => ((a (f9 0) + a (f9 5))).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  | 46 => ((a (f9 1) + a (f9 6))).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
  | 47 => ((a (f9 1) + a (f9 6))).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64
  | 48 => ((a (f9 1) + a (f9 6))).zeroExtend 64 * ((b (f9 2) + b (f9 7))).zeroExtend 64
  | 49 => ((a (f9 1) + a (f9 6))).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
  | 50 => ((a (f9 1) + a (f9 6))).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  | 51 => ((a (f9 2) + a (f9 7))).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
  | 52 => ((a (f9 2) + a (f9 7))).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64
  | 53 => ((a (f9 2) + a (f9 7))).zeroExtend 64 * ((b (f9 2) + b (f9 7))).zeroExtend 64
  | 54 => ((a (f9 2) + a (f9 7))).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
  | 55 => ((a (f9 2) + a (f9 7))).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  | 56 => ((a (f9 3) + a (f9 8))).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
  | 57 => ((a (f9 3) + a (f9 8))).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64
  | 58 => ((a (f9 3) + a (f9 8))).zeroExtend 64 * ((b (f9 2) + b (f9 7))).zeroExtend 64
  | 59 => ((a (f9 3) + a (f9 8))).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
  | 60 => ((a (f9 3) + a (f9 8))).zeroExtend 64 * (b (f9 4)).zeroExtend 64
  | 61 => (a (f9 4)).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
  | 62 => (a (f9 4)).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64
  | 63 => (a (f9 4)).zeroExtend 64 * ((b (f9 2) + b (f9 7))).zeroExtend 64
  | _  => (a (f9 4)).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64

/-- Exact 17-limb 64-bit schoolbook product `Scalar29::mul_internal(a, b)`. -/
@[expose] def dalekScalarMulInternal (a b : Fin 9 → BitVec 32) (k : Fin 17) : BitVec 64 :=
  let P (i j : Nat) (hi : i < 9 := by decide) (hj : j < 9 := by decide) : BitVec 64 :=
    (a ⟨i, hi⟩).zeroExtend 64 * (b ⟨j, hj⟩).zeroExtend 64
  match k.val with
  | 0  => P 0 0
  | 1  => P 0 1 + P 1 0
  | 2  => P 0 2 + P 1 1 + P 2 0
  | 3  => P 0 3 + P 1 2 + P 2 1 + P 3 0
  | 4  => P 0 4 + P 1 3 + P 2 2 + P 3 1 + P 4 0
  | 5  => P 0 5 + P 1 4 + P 2 3 + P 3 2 + P 4 1 + P 5 0
  | 6  => P 0 6 + P 1 5 + P 2 4 + P 3 3 + P 4 2 + P 5 1 + P 6 0
  | 7  => P 0 7 + P 1 6 + P 2 5 + P 3 4 + P 4 3 + P 5 2 + P 6 1 + P 7 0
  | 8  => P 0 8 + P 1 7 + P 2 6 + P 3 5 + P 4 4 + P 5 3 + P 6 2 + P 7 1 + P 8 0
  | 9  => P 1 8 + P 2 7 + P 3 6 + P 4 5 + P 5 4 + P 6 3 + P 7 2 + P 8 1
  | 10 => P 2 8 + P 3 7 + P 4 6 + P 5 5 + P 6 4 + P 7 3 + P 8 2
  | 11 => P 3 8 + P 4 7 + P 5 6 + P 6 5 + P 7 4 + P 8 3
  | 12 => P 4 8 + P 5 7 + P 6 6 + P 7 5 + P 8 4
  | 13 => P 5 8 + P 6 7 + P 7 6 + P 8 5
  | 14 => P 6 8 + P 7 7 + P 8 6
  | 15 => P 7 8 + P 8 7
  | _  => P 8 8

/-- Radix-`2^29` integer value of a 17-limb 64-bit product array. -/
@[expose] def scalarMul17Val (z : Fin 17 → BitVec 64) : Nat :=
  (z (f17 0)).toNat + (z (f17 1)).toNat * 2 ^ 29 + (z (f17 2)).toNat * 2 ^ 58 +
  (z (f17 3)).toNat * 2 ^ 87 + (z (f17 4)).toNat * 2 ^ 116 + (z (f17 5)).toNat * 2 ^ 145 +
  (z (f17 6)).toNat * 2 ^ 174 + (z (f17 7)).toNat * 2 ^ 203 + (z (f17 8)).toNat * 2 ^ 232 +
  (z (f17 9)).toNat * 2 ^ 261 + (z (f17 10)).toNat * 2 ^ 290 + (z (f17 11)).toNat * 2 ^ 319 +
  (z (f17 12)).toNat * 2 ^ 348 + (z (f17 13)).toNat * 2 ^ 377 + (z (f17 14)).toNat * 2 ^ 406 +
  (z (f17 15)).toNat * 2 ^ 435 + (z (f17 16)).toNat * 2 ^ 464

/-- Karatsuba recombination of the 65 Phase-1 products into the 17 64-bit limbs `z_0..z_16`. -/
@[expose] def scalarKaratsubaRecombine (P : Fin 65 → BitVec 64) (k : Fin 17) : BitVec 64 :=
  let lo0 := P (f65 0)
  let lo1 := P (f65 1) + P (f65 5)
  let lo2 := P (f65 2) + P (f65 6) + P (f65 10)
  let lo3 := P (f65 3) + P (f65 7) + P (f65 11) + P (f65 15)
  let lo4 := P (f65 4) + P (f65 8) + P (f65 12) + P (f65 16) + P (f65 20)
  let lo5 := P (f65 9) + P (f65 13) + P (f65 17) + P (f65 21)
  let lo6 := P (f65 14) + P (f65 18) + P (f65 22)
  let lo7 := P (f65 19) + P (f65 23)
  let lo8 := P (f65 24)
  let hi0 := P (f65 25)
  let hi1 := P (f65 26) + P (f65 29)
  let hi2 := P (f65 27) + P (f65 30) + P (f65 33)
  let hi3 := P (f65 28) + P (f65 31) + P (f65 34) + P (f65 37)
  let hi4 := P (f65 32) + P (f65 35) + P (f65 38)
  let hi5 := P (f65 36) + P (f65 39)
  let hi6 := P (f65 40)
  let m0 := P (f65 41)
  let m1 := P (f65 42) + P (f65 46)
  let m2 := P (f65 43) + P (f65 47) + P (f65 51)
  let m3 := P (f65 44) + P (f65 48) + P (f65 52) + P (f65 56)
  let m4 := P (f65 45) + P (f65 49) + P (f65 53) + P (f65 57) + P (f65 61)
  let m5 := P (f65 50) + P (f65 54) + P (f65 58) + P (f65 62)
  let m6 := P (f65 55) + P (f65 59) + P (f65 63)
  let m7 := P (f65 60) + P (f65 64)
  match k.val with
  | 0  => lo0
  | 1  => lo1
  | 2  => lo2
  | 3  => lo3
  | 4  => lo4
  | 5  => lo5 + (m0 - lo0 - hi0)
  | 6  => lo6 + (m1 - lo1 - hi1)
  | 7  => lo7 + (m2 - lo2 - hi2)
  | 8  => lo8 + (m3 - lo3 - hi3)
  | 9  => m4 - lo4 - hi4
  | 10 => hi0 + (m5 - lo5 - hi5)
  | 11 => hi1 + (m6 - lo6 - hi6)
  | 12 => hi2 + (m7 - lo7)
  | 13 => hi3
  | 14 => hi4
  | 15 => hi5
  | _  => hi6

/-- `part1` of `Scalar29::montgomery_reduce`: returns `(carry, n)` with `s + n * L_0 = 2^29 * c`. -/
@[expose] def scalarMontPart1 (s : BitVec 64) : BitVec 64 × BitVec 32 :=
  let n : BitVec 32 := (s64Lo s * SCALAR_LFACTOR) &&& SCALAR_M29
  let c : BitVec 64 := (s + n.zeroExtend 64 * (edL29 (f9 0)).zeroExtend 64).ushiftRight 29
  (c, n)

/-- `part2` of `Scalar29::montgomery_reduce`: splits `(carry, low29)`. -/
@[expose] def scalarMontPart2 (s : BitVec 64) : BitVec 64 × BitVec 32 :=
  (s.ushiftRight 29, s64Lo s &&& SCALAR_M29)

abbrev mL64 (n : BitVec 32) (i : Fin 9) : BitVec 64 :=
  n.zeroExtend 64 * (edL29 i).zeroExtend 64

/-- Step `0` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP0 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1 (z (f17 0))

/-- Step `1` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP1 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1 ((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))

/-- Step `2` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP2 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1
    ((montP1 z).1 + z (f17 2) + mL64 (montP0 z).2 (f9 2) + mL64 (montP1 z).2 (f9 1))

/-- Step `3` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP3 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1
    ((montP2 z).1 + z (f17 3) + mL64 (montP0 z).2 (f9 3) + mL64 (montP1 z).2 (f9 2) +
     mL64 (montP2 z).2 (f9 1))

/-- Step `4` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP4 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1
    ((montP3 z).1 + z (f17 4) + mL64 (montP0 z).2 (f9 4) + mL64 (montP1 z).2 (f9 3) +
     mL64 (montP2 z).2 (f9 2) + mL64 (montP3 z).2 (f9 1))

/-- Step `5` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP5 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1
    ((montP4 z).1 + z (f17 5) + mL64 (montP1 z).2 (f9 4) + mL64 (montP2 z).2 (f9 3) +
     mL64 (montP3 z).2 (f9 2) + mL64 (montP4 z).2 (f9 1))

/-- Step `6` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP6 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1
    ((montP5 z).1 + z (f17 6) + mL64 (montP2 z).2 (f9 4) + mL64 (montP3 z).2 (f9 3) +
     mL64 (montP4 z).2 (f9 2) + mL64 (montP5 z).2 (f9 1))

/-- Step `7` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP7 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1
    ((montP6 z).1 + z (f17 7) + mL64 (montP3 z).2 (f9 4) + mL64 (montP4 z).2 (f9 3) +
     mL64 (montP5 z).2 (f9 2) + mL64 (montP6 z).2 (f9 1))

/-- Step `8` (`part1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montP8 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart1
    ((montP7 z).1 + z (f17 8) + mL64 (montP0 z).2 (f9 8) + mL64 (montP4 z).2 (f9 4) +
     mL64 (montP5 z).2 (f9 3) + mL64 (montP6 z).2 (f9 2) + mL64 (montP7 z).2 (f9 1))

/-- Step `9` (`part2`, limb `0`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montQ0 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart2
    ((montP8 z).1 + z (f17 9) + mL64 (montP1 z).2 (f9 8) + mL64 (montP5 z).2 (f9 4) +
     mL64 (montP6 z).2 (f9 3) + mL64 (montP7 z).2 (f9 2) + mL64 (montP8 z).2 (f9 1))

/-- Step `10` (`part2`, limb `1`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montQ1 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart2
    ((montQ0 z).1 + z (f17 10) + mL64 (montP2 z).2 (f9 8) + mL64 (montP6 z).2 (f9 4) +
     mL64 (montP7 z).2 (f9 3) + mL64 (montP8 z).2 (f9 2))

/-- Step `11` (`part2`, limb `2`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montQ2 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart2
    ((montQ1 z).1 + z (f17 11) + mL64 (montP3 z).2 (f9 8) + mL64 (montP7 z).2 (f9 4) +
     mL64 (montP8 z).2 (f9 3))

/-- Step `12` (`part2`, limb `3`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montQ3 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart2
    ((montQ2 z).1 + z (f17 12) + mL64 (montP4 z).2 (f9 8) + mL64 (montP8 z).2 (f9 4))

/-- Step `13` (`part2`, limb `4`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montQ4 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart2 ((montQ3 z).1 + z (f17 13) + mL64 (montP5 z).2 (f9 8))

/-- Step `14` (`part2`, limb `5`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montQ5 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart2 ((montQ4 z).1 + z (f17 14) + mL64 (montP6 z).2 (f9 8))

/-- Step `15` (`part2`, limb `6`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montQ6 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart2 ((montQ5 z).1 + z (f17 15) + mL64 (montP7 z).2 (f9 8))

/-- Step `16` (`part2`, limbs `7, 8`) of `Scalar29::montgomery_reduce`. -/
@[expose] def montQ7 (z : Fin 17 → BitVec 64) : BitVec 64 × BitVec 32 :=
  scalarMontPart2 ((montQ6 z).1 + z (f17 16) + mL64 (montP8 z).2 (f9 8))

/-- Exact 9-limb Montgomery reduction `Scalar29::montgomery_reduce` (before final `sub_l`). -/
@[expose] def dalekScalarMontReduceSpec (z : Fin 17 → BitVec 64) (i : Fin 9) : BitVec 32 :=
  match i.val with
  | 0 => (montQ0 z).2 | 1 => (montQ1 z).2 | 2 => (montQ2 z).2 | 3 => (montQ3 z).2
  | 4 => (montQ4 z).2 | 5 => (montQ5 z).2 | 6 => (montQ6 z).2 | 7 => (montQ7 z).2
  | _ => s64Lo (montQ7 z).1

/-- Complete pure specification of `Scalar29::montgomery_mul` (`0x6000_e164`). -/
@[expose] def dalekScalarMontMulSpec (a b : Fin 9 → BitVec 32) : Fin 9 → BitVec 32 :=
  dalekScalarSubLSpec (dalekScalarMontReduceSpec (dalekScalarMulInternal a b))

/-! ## 2. Karatsuba Recombination & Mod-`edL` Montgomery Soundness (`<= std3`) -/

private theorem bv32_zext64_toNat_p1 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (x.setWidth 64).toNat = x.toNat
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem bv32_zext64_add_p1 {x y : BitVec 32} (hx : x.toNat < 2 ^ 29)
    (hy : y.toNat < 2 ^ 29) :
    (x + y).zeroExtend 64 = x.zeroExtend 64 + y.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv32_zext64_toNat_p1, BitVec.toNat_add, BitVec.toNat_add,
      bv32_zext64_toNat_p1, bv32_zext64_toNat_p1,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_add_sub_cancel_p1 (x y : BitVec 64) : x + y - y = x :=
  BitVec.add_sub_cancel x y

private theorem bv64_sub_sub_p1 (x y z : BitVec 64) : x - y - z = x - (y + z) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]

/-- **Karatsuba Identity (`<= std3`):** Recombining the 65 Phase-1 products equals
`dalekScalarMulInternal a b k` for every `k : Fin 17` whenever all input limbs `< 2 ^ 29`. -/
theorem scalarKaratsubaRecombine_eq_schoolbook (a b : Fin 9 → BitVec 32)
    (hA : ∀ i : Fin 9, (a i).toNat < 2 ^ 29) (hB : ∀ i : Fin 9, (b i).toNat < 2 ^ 29)
    (k : Fin 17) :
    scalarKaratsubaRecombine (scalarKaratsubaProd65 a b) k = dalekScalarMulInternal a b k := by
  let A (i : Nat) (hi : i < 9 := by decide) : BitVec 64 := (a ⟨i, hi⟩).zeroExtend 64
  let B (j : Nat) (hj : j < 9 := by decide) : BitVec 64 := (b ⟨j, hj⟩).zeroExtend 64
  have hEx1 : ∀ (i j : Nat) (hi : i < 4) (hj : j < 4),
      (a ⟨i, by omega⟩ + a ⟨i + 5, by omega⟩).zeroExtend 64 *
      (b ⟨j, by omega⟩ + b ⟨j + 5, by omega⟩).zeroExtend 64 =
      A i (by omega) * B j (by omega) + A i (by omega) * B (j + 5) (by omega) +
      A (i + 5) (by omega) * B j (by omega) + A (i + 5) (by omega) * B (j + 5) (by omega) := by
    intro i j hi hj
    rw [bv32_zext64_add_p1 (hA _) (hA _), bv32_zext64_add_p1 (hB _) (hB _)]
    change (A i _ + A (i + 5) _) * (B j _ + B (j + 5) _) = _
    rw [BitVec.add_mul, BitVec.mul_add, BitVec.mul_add]; ac_rfl
  have hExL : ∀ (i : Nat) (hi : i < 4),
      (a ⟨i, by omega⟩ + a ⟨i + 5, by omega⟩).zeroExtend 64 * (b (f9 4)).zeroExtend 64 =
      A i (by omega) * B 4 + A (i + 5) (by omega) * B 4 := by
    intro i hi; rw [bv32_zext64_add_p1 (hA _) (hA _)]; exact BitVec.add_mul
  have hExR : ∀ (j : Nat) (hj : j < 4),
      (a (f9 4)).zeroExtend 64 * (b ⟨j, by omega⟩ + b ⟨j + 5, by omega⟩).zeroExtend 64 =
      A 4 * B j (by omega) + A 4 * B (j + 5) (by omega) := by
    intro j hj; rw [bv32_zext64_add_p1 (hB _) (hB _)]; exact BitVec.mul_add
  have hCancel : ∀ (base mid lo hi cross : BitVec 64),
      mid = cross + (lo + hi) → base + (mid - lo - hi) = base + cross := by
    intro base mid lo hi cross hm
    rw [hm, bv64_sub_sub_p1, bv64_add_sub_cancel_p1]
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
  | 5, _ =>
    change (A 1 * B 4 + A 2 * B 3 + A 3 * B 2 + A 4 * B 1) +
      ((a (f9 0) + a (f9 5)).zeroExtend 64 * (b (f9 0) + b (f9 5)).zeroExtend 64 -
        A 0 * B 0 - A 5 * B 5) =
      A 0 * B 5 + A 1 * B 4 + A 2 * B 3 + A 3 * B 2 + A 4 * B 1 + A 5 * B 0
    rw [hCancel _ _ _ _ (A 0 * B 5 + A 5 * B 0) (by rw [hEx1 0 0 (by decide) (by decide)]; ac_rfl)]
    ac_rfl
  | 6, _ =>
    change (A 2 * B 4 + A 3 * B 3 + A 4 * B 2) +
      (((a (f9 0) + a (f9 5)).zeroExtend 64 * (b (f9 1) + b (f9 6)).zeroExtend 64 +
        (a (f9 1) + a (f9 6)).zeroExtend 64 * (b (f9 0) + b (f9 5)).zeroExtend 64) -
        (A 0 * B 1 + A 1 * B 0) - (A 5 * B 6 + A 6 * B 5)) =
      A 0 * B 6 + A 1 * B 5 + A 2 * B 4 + A 3 * B 3 + A 4 * B 2 + A 5 * B 1 + A 6 * B 0
    rw [hCancel _ _ _ _ (A 0 * B 6 + A 1 * B 5 + A 5 * B 1 + A 6 * B 0) (by
      rw [hEx1 0 1 (by decide) (by decide), hEx1 1 0 (by decide) (by decide)]; ac_rfl)]
    ac_rfl
  | 7, _ =>
    change (A 3 * B 4 + A 4 * B 3) +
      (((a (f9 0) + a (f9 5)).zeroExtend 64 * (b (f9 2) + b (f9 7)).zeroExtend 64 +
        (a (f9 1) + a (f9 6)).zeroExtend 64 * (b (f9 1) + b (f9 6)).zeroExtend 64 +
        (a (f9 2) + a (f9 7)).zeroExtend 64 * (b (f9 0) + b (f9 5)).zeroExtend 64) -
        (A 0 * B 2 + A 1 * B 1 + A 2 * B 0) - (A 5 * B 7 + A 6 * B 6 + A 7 * B 5)) =
      A 0 * B 7 + A 1 * B 6 + A 2 * B 5 + A 3 * B 4 +
      A 4 * B 3 + A 5 * B 2 + A 6 * B 1 + A 7 * B 0
    rw [hCancel _ _ _ _ (A 0 * B 7 + A 1 * B 6 + A 2 * B 5 + A 5 * B 2 + A 6 * B 1 + A 7 * B 0)
      (by rw [hEx1 0 2 (by decide) (by decide), hEx1 1 1 (by decide) (by decide),
              hEx1 2 0 (by decide) (by decide)]; ac_rfl)]
    ac_rfl
  | 8, _ =>
    change A 4 * B 4 +
      (((a (f9 0) + a (f9 5)).zeroExtend 64 * (b (f9 3) + b (f9 8)).zeroExtend 64 +
        (a (f9 1) + a (f9 6)).zeroExtend 64 * (b (f9 2) + b (f9 7)).zeroExtend 64 +
        (a (f9 2) + a (f9 7)).zeroExtend 64 * (b (f9 1) + b (f9 6)).zeroExtend 64 +
        (a (f9 3) + a (f9 8)).zeroExtend 64 * (b (f9 0) + b (f9 5)).zeroExtend 64) -
        (A 0 * B 3 + A 1 * B 2 + A 2 * B 1 + A 3 * B 0) -
        (A 5 * B 8 + A 6 * B 7 + A 7 * B 6 + A 8 * B 5)) =
      A 0 * B 8 + A 1 * B 7 + A 2 * B 6 + A 3 * B 5 + A 4 * B 4 +
      A 5 * B 3 + A 6 * B 2 + A 7 * B 1 + A 8 * B 0
    rw [hCancel _ _ _ _
      (A 0 * B 8 + A 1 * B 7 + A 2 * B 6 + A 3 * B 5 +
       A 5 * B 3 + A 6 * B 2 + A 7 * B 1 + A 8 * B 0)
      (by rw [hEx1 0 3 (by decide) (by decide), hEx1 1 2 (by decide) (by decide),
              hEx1 2 1 (by decide) (by decide), hEx1 3 0 (by decide) (by decide)]; ac_rfl)]
    ac_rfl
  | 9, _ =>
    change ((a (f9 0) + a (f9 5)).zeroExtend 64 * (b (f9 4)).zeroExtend 64 +
        (a (f9 1) + a (f9 6)).zeroExtend 64 * (b (f9 3) + b (f9 8)).zeroExtend 64 +
        (a (f9 2) + a (f9 7)).zeroExtend 64 * (b (f9 2) + b (f9 7)).zeroExtend 64 +
        (a (f9 3) + a (f9 8)).zeroExtend 64 * (b (f9 1) + b (f9 6)).zeroExtend 64 +
        (a (f9 4)).zeroExtend 64 * (b (f9 0) + b (f9 5)).zeroExtend 64) -
        (A 0 * B 4 + A 1 * B 3 + A 2 * B 2 + A 3 * B 1 + A 4 * B 0) -
        (A 6 * B 8 + A 7 * B 7 + A 8 * B 6) =
      A 1 * B 8 + A 2 * B 7 + A 3 * B 6 + A 4 * B 5 +
      A 5 * B 4 + A 6 * B 3 + A 7 * B 2 + A 8 * B 1
    have hm : (a (f9 0) + a (f9 5)).zeroExtend 64 * (b (f9 4)).zeroExtend 64 +
        (a (f9 1) + a (f9 6)).zeroExtend 64 * (b (f9 3) + b (f9 8)).zeroExtend 64 +
        (a (f9 2) + a (f9 7)).zeroExtend 64 * (b (f9 2) + b (f9 7)).zeroExtend 64 +
        (a (f9 3) + a (f9 8)).zeroExtend 64 * (b (f9 1) + b (f9 6)).zeroExtend 64 +
        (a (f9 4)).zeroExtend 64 * (b (f9 0) + b (f9 5)).zeroExtend 64 =
        (A 1 * B 8 + A 2 * B 7 + A 3 * B 6 + A 4 * B 5 +
         A 5 * B 4 + A 6 * B 3 + A 7 * B 2 + A 8 * B 1) +
        ((A 0 * B 4 + A 1 * B 3 + A 2 * B 2 + A 3 * B 1 + A 4 * B 0) +
         (A 6 * B 8 + A 7 * B 7 + A 8 * B 6)) := by
      rw [hExL 0 (by decide), hEx1 1 3 (by decide) (by decide), hEx1 2 2 (by decide) (by decide),
          hEx1 3 1 (by decide) (by decide), hExR 0 (by decide)]; ac_rfl
    rw [hm, bv64_sub_sub_p1, bv64_add_sub_cancel_p1]
  | 10, _ =>
    change A 5 * B 5 +
      (((a (f9 1) + a (f9 6)).zeroExtend 64 * (b (f9 4)).zeroExtend 64 +
        (a (f9 2) + a (f9 7)).zeroExtend 64 * (b (f9 3) + b (f9 8)).zeroExtend 64 +
        (a (f9 3) + a (f9 8)).zeroExtend 64 * (b (f9 2) + b (f9 7)).zeroExtend 64 +
        (a (f9 4)).zeroExtend 64 * (b (f9 1) + b (f9 6)).zeroExtend 64) -
        (A 1 * B 4 + A 2 * B 3 + A 3 * B 2 + A 4 * B 1) - (A 7 * B 8 + A 8 * B 7)) =
      A 2 * B 8 + A 3 * B 7 + A 4 * B 6 + A 5 * B 5 + A 6 * B 4 + A 7 * B 3 + A 8 * B 2
    rw [hCancel _ _ _ _ (A 2 * B 8 + A 3 * B 7 + A 4 * B 6 + A 6 * B 4 + A 7 * B 3 + A 8 * B 2)
      (by rw [hExL 1 (by decide), hEx1 2 3 (by decide) (by decide),
              hEx1 3 2 (by decide) (by decide), hExR 1 (by decide)]; ac_rfl)]
    ac_rfl
  | 11, _ =>
    change (A 5 * B 6 + A 6 * B 5) +
      (((a (f9 2) + a (f9 7)).zeroExtend 64 * (b (f9 4)).zeroExtend 64 +
        (a (f9 3) + a (f9 8)).zeroExtend 64 * (b (f9 3) + b (f9 8)).zeroExtend 64 +
        (a (f9 4)).zeroExtend 64 * (b (f9 2) + b (f9 7)).zeroExtend 64) -
        (A 2 * B 4 + A 3 * B 3 + A 4 * B 2) - A 8 * B 8) =
      A 3 * B 8 + A 4 * B 7 + A 5 * B 6 + A 6 * B 5 + A 7 * B 4 + A 8 * B 3
    rw [hCancel _ _ _ _ (A 3 * B 8 + A 4 * B 7 + A 7 * B 4 + A 8 * B 3)
      (by rw [hExL 2 (by decide), hEx1 3 3 (by decide) (by decide), hExR 2 (by decide)]; ac_rfl)]
    ac_rfl
  | 12, _ =>
    change (A 5 * B 7 + A 6 * B 6 + A 7 * B 5) +
      (((a (f9 3) + a (f9 8)).zeroExtend 64 * (b (f9 4)).zeroExtend 64 +
        (a (f9 4)).zeroExtend 64 * (b (f9 3) + b (f9 8)).zeroExtend 64) -
        (A 3 * B 4 + A 4 * B 3)) =
      A 4 * B 8 + A 5 * B 7 + A 6 * B 6 + A 7 * B 5 + A 8 * B 4
    have hm : (a (f9 3) + a (f9 8)).zeroExtend 64 * (b (f9 4)).zeroExtend 64 +
        (a (f9 4)).zeroExtend 64 * (b (f9 3) + b (f9 8)).zeroExtend 64 =
        (A 4 * B 8 + A 8 * B 4) + (A 3 * B 4 + A 4 * B 3) := by
      rw [hExL 3 (by decide), hExR 3 (by decide)]; ac_rfl
    rw [hm, bv64_add_sub_cancel_p1]; ac_rfl
  | _ + 17, h => exact absurd h (by omega)

private theorem bv32_and_m29_p1 (x : BitVec 32) :
    (x &&& SCALAR_M29).toNat = x.toNat % 2 ^ 29 := by
  have hm : SCALAR_M29 = BitVec.ofNat 32 (2 ^ 29 - 1) := rfl
  rw [hm, BitVec.toNat_and]
  have h1 : (BitVec.ofNat 32 (2 ^ 29 - 1)).toNat = 2 ^ 29 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_mul_zext_toNat_p1 (x y : BitVec 32) :
    (x.zeroExtend 64 * y.zeroExtend 64).toNat = x.toNat * y.toNat := by
  have hlt : x.toNat * y.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt) (by decide)
  rw [BitVec.toNat_mul, bv32_zext64_toNat_p1, bv32_zext64_toNat_p1, Nat.mod_eq_of_lt hlt]

private theorem u64Lo_toNat_p1 (x : BitVec 64) : (s64Lo x).toNat = x.toNat % 2 ^ 32 := by
  unfold s64Lo; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private theorem bv64_shr_toNat_p1 (x : BitVec 64) (k : Nat) :
    (x.ushiftRight k).toNat = x.toNat / 2 ^ k := by
  change (x >>> k).toNat = x.toNat / 2 ^ k
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem edL29_lt_29_p1 (i : Fin 9) : (edL29 i).toNat < 2 ^ 29 :=
  (show ∀ k : Fin 9, (edL29 k).toNat < 2 ^ 29 by decide) i

private theorem pow2_add_eq {a b c : Nat} (h : a + b = c) : 2 ^ (a + b) = 2 ^ c :=
  congrArg (2 ^ ·) h

private theorem scalar29Val_lt_261_p1 (x : Fin 9 → BitVec 32)
    (h : ∀ i : Fin 9, (x i).toNat < 2 ^ 29) : scalar29Val x < 2 ^ 261 := by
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
  have h261 : 2 ^ 261 = 2 ^ 232 * 2 ^ 29 :=
    (pow2_add_eq (a := 232) (b := 29) (c := 261) rfl).symm.trans (Nat.pow_add 2 232 29)
  rw [h261]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right b7 _) (by rw [Nat.add_comm] at h10; exact h10)

private theorem mont_part1_nat (s : BitVec 64) (hS : s.toNat < 2 ^ 63) :
    let p := scalarMontPart1 s
    p.2.toNat < 2 ^ 29 ∧
    p.1.toNat * 2 ^ 29 = s.toNat + p.2.toNat * (edL29 (f9 0)).toNat ∧
    p.1.toNat < 2 ^ 35 := by
  intro p
  have hL0 : (edL29 (f9 0)).toNat = 0x1cf5d3ed := by decide
  have hLF : SCALAR_LFACTOR.toNat = 0x12547e1b := rfl
  have hN : p.2.toNat = (s.toNat * 0x12547e1b) % 2 ^ 29 := by
    dsimp only [p, scalarMontPart1]
    rw [bv32_and_m29_p1, BitVec.toNat_mul, u64Lo_toNat_p1, hLF]
    have hd1 : 2 ^ 29 ∣ 2 ^ 32 := ⟨2 ^ 3, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hd1, Nat.mul_mod, Nat.mod_mod_of_dvd _ hd1, ← Nat.mul_mod]
  have hNlt : p.2.toNat < 2 ^ 29 := by rw [hN]; exact Nat.mod_lt _ (by decide)
  have hProd : (p.2.zeroExtend 64 * (edL29 (f9 0)).zeroExtend 64).toNat =
      p.2.toNat * (edL29 (f9 0)).toNat := bv64_mul_zext_toNat_p1 _ _
  have hSumLt : s.toNat + p.2.toNat * (edL29 (f9 0)).toNat < 2 ^ 64 := by rw [hL0]; omega
  have hDiv0 : (s.toNat + p.2.toNat * (edL29 (f9 0)).toNat) % 2 ^ 29 = 0 := by
    rw [hN, hL0, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    have hInv : (1 + 0x12547e1b * 0x1cf5d3ed) % 2 ^ 29 = 0 := by decide
    have hFac : s.toNat + s.toNat * (0x12547e1b * 0x1cf5d3ed) =
        s.toNat * (1 + 0x12547e1b * 0x1cf5d3ed) := by rw [Nat.mul_add, Nat.mul_one]
    rw [← Nat.add_mod, hFac, Nat.mul_mod, hInv, Nat.mul_zero, Nat.zero_mod]
  have hC : p.1.toNat = (s.toNat + p.2.toNat * (edL29 (f9 0)).toNat) / 2 ^ 29 := by
    change ((s + p.2.zeroExtend 64 * (edL29 (f9 0)).zeroExtend 64).ushiftRight 29).toNat = _
    rw [bv64_shr_toNat_p1, BitVec.toNat_add, hProd, Nat.mod_eq_of_lt hSumLt]
  refine ⟨hNlt, ?_, ?_⟩
  · rw [hC]
    have hd := Nat.div_add_mod (s.toNat + p.2.toNat * (edL29 (f9 0)).toNat) (2 ^ 29)
    rw [hDiv0, Nat.add_zero, Nat.mul_comm] at hd; exact hd
  · rw [hC, hL0]; omega

private theorem mont_part2_nat (s : BitVec 64) :
    let q := scalarMontPart2 s
    q.2.toNat < 2 ^ 29 ∧
    q.1.toNat * 2 ^ 29 + q.2.toNat = s.toNat := by
  intro q
  have hW : q.2.toNat = s.toNat % 2 ^ 29 := by
    dsimp only [q, scalarMontPart2]
    rw [bv32_and_m29_p1, u64Lo_toNat_p1]
    exact Nat.mod_mod_of_dvd _ ⟨2 ^ 3, by decide⟩
  have hC : q.1.toNat = s.toNat / 2 ^ 29 := bv64_shr_toNat_p1 s 29
  refine ⟨by rw [hW]; exact Nat.mod_lt _ (by decide), ?_⟩
  rw [hC, hW]
  have hd := Nat.div_add_mod s.toNat (2 ^ 29); rw [Nat.mul_comm] at hd; exact hd


private theorem mont_p1_eq {p : BitVec 64 × BitVec 32} {s : BitVec 64}
    (hp : p = scalarMontPart1 s) (hS : s.toNat < 2 ^ 63) :
    p.2.toNat < 2 ^ 29 ∧
    p.1.toNat * 2 ^ 29 = s.toNat + p.2.toNat * (edL29 (f9 0)).toNat ∧
    p.1.toNat < 2 ^ 35 := hp ▸ mont_part1_nat s hS

private theorem mont_p2_eq {q : BitVec 64 × BitVec 32} {s : BitVec 64}
    (hq : q = scalarMontPart2 s) (hS : s.toNat < 2 ^ 63) :
    q.2.toNat < 2 ^ 29 ∧
    q.1.toNat * 2 ^ 29 + q.2.toNat = s.toNat ∧
    q.1.toNat < 2 ^ 35 := by
  subst hq
  obtain ⟨h1, h2⟩ := mont_part2_nat s
  refine ⟨h1, h2, ?_⟩
  dsimp only [scalarMontPart2]; rw [bv64_shr_toNat_p1]; omega

private theorem bv64_add_noWrap_p1 {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem peel_diag9 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat) :
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) +
    (a7 + b7) + b8 =
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) +
    (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8) := by ac_rfl

private theorem diag17_eq_rows9 (f : Nat → Nat → Nat) :
    f 0 0 +
    (f 0 1 + f 1 0) +
    (f 0 2 + f 1 1 + f 2 0) +
    (f 0 3 + f 1 2 + f 2 1 + f 3 0) +
    (f 0 4 + f 1 3 + f 2 2 + f 3 1 + f 4 0) +
    (f 0 5 + f 1 4 + f 2 3 + f 3 2 + f 4 1 + f 5 0) +
    (f 0 6 + f 1 5 + f 2 4 + f 3 3 + f 4 2 + f 5 1 + f 6 0) +
    (f 0 7 + f 1 6 + f 2 5 + f 3 4 + f 4 3 + f 5 2 + f 6 1 + f 7 0) +
    (f 0 8 + f 1 7 + f 2 6 + f 3 5 + f 4 4 + f 5 3 + f 6 2 + f 7 1 + f 8 0) +
    (f 1 8 + f 2 7 + f 3 6 + f 4 5 + f 5 4 + f 6 3 + f 7 2 + f 8 1) +
    (f 2 8 + f 3 7 + f 4 6 + f 5 5 + f 6 4 + f 7 3 + f 8 2) +
    (f 3 8 + f 4 7 + f 5 6 + f 6 5 + f 7 4 + f 8 3) +
    (f 4 8 + f 5 7 + f 6 6 + f 7 5 + f 8 4) +
    (f 5 8 + f 6 7 + f 7 6 + f 8 5) +
    (f 6 8 + f 7 7 + f 8 6) +
    (f 7 8 + f 8 7) +
    f 8 8 =
    (f 0 0 + f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 + f 0 7 + f 0 8) +
    (f 1 0 + f 1 1 + f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 + f 1 7 + f 1 8) +
    (f 2 0 + f 2 1 + f 2 2 + f 2 3 + f 2 4 + f 2 5 + f 2 6 + f 2 7 + f 2 8) +
    (f 3 0 + f 3 1 + f 3 2 + f 3 3 + f 3 4 + f 3 5 + f 3 6 + f 3 7 + f 3 8) +
    (f 4 0 + f 4 1 + f 4 2 + f 4 3 + f 4 4 + f 4 5 + f 4 6 + f 4 7 + f 4 8) +
    (f 5 0 + f 5 1 + f 5 2 + f 5 3 + f 5 4 + f 5 5 + f 5 6 + f 5 7 + f 5 8) +
    (f 6 0 + f 6 1 + f 6 2 + f 6 3 + f 6 4 + f 6 5 + f 6 6 + f 6 7 + f 6 8) +
    (f 7 0 + f 7 1 + f 7 2 + f 7 3 + f 7 4 + f 7 5 + f 7 6 + f 7 7 + f 7 8) +
    (f 8 0 + f 8 1 + f 8 2 + f 8 3 + f 8 4 + f 8 5 + f 8 6 + f 8 7 + f 8 8) := by
  have grp : ∀ (P x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat),
      P + x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 =
      P + (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) := fun _ _ _ _ _ _ _ _ _ _ => by ac_rfl
  have grp8 : ∀ (P x0 x1 x2 x3 x4 x5 x6 x7 : Nat),
      P + (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) =
      P + x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 := fun _ _ _ _ _ _ _ _ _ => by ac_rfl
  have st : ∀ (P x0 x1 x2 x3 x4 x5 x6 x7 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat),
      P + (x0 + b0) + (x1 + b1) + (x2 + b2) + (x3 + b3) + (x4 + b4) + (x5 + b5) + (x6 + b6) +
      (x7 + b7) + b8 =
      P + x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 +
      (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8) := by
    intro P x0 x1 x2 x3 x4 x5 x6 x7 b0 b1 b2 b3 b4 b5 b6 b7 b8
    have mv : ∀ (Q R : Nat), P + (Q + R) = P + Q + R := fun _ _ => (Nat.add_assoc _ _ _).symm
    rw [grp P (x0 + b0), peel_diag9, mv, grp8 P]
  have peel0 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Nat),
      a0 + (a1 + b0) + (a2 + b1) + (a3 + b2) + (a4 + b3) + (a5 + b4) + (a6 + b5) +
      (a7 + b6) + (a8 + b7) + b8 =
      (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) +
      (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        ac_rfl
  rw [st, st, st, st, st, st, st]
  conv => lhs; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; rw [peel0]

private theorem bv64_sumL_toNat : ∀ (xs : List (BitVec 64)) (m : Nat),
    xs.length ≤ m → m ≤ 9 → (∀ x ∈ xs, x.toNat < 2 ^ 58) →
    (xs.foldl (· + ·) 0#64).toNat = (xs.map BitVec.toNat).sum ∧
    (xs.foldl (· + ·) 0#64).toNat < 9 * 2 ^ 58 := by
  have go : ∀ (xs : List (BitVec 64)) (acc : BitVec 64) (k : Nat),
      acc.toNat < k * 2 ^ 58 → k + xs.length ≤ 9 → (∀ x ∈ xs, x.toNat < 2 ^ 58) →
      (xs.foldl (· + ·) acc).toNat = acc.toNat + (xs.map BitVec.toNat).sum ∧
      (xs.foldl (· + ·) acc).toNat < (k + xs.length) * 2 ^ 58 := by
    intro xs; induction xs with
    | nil => intro acc k ha _ _; exact ⟨by simp, by simpa using ha⟩
    | cons a t ih =>
      intro acc k ha hlen hx
      have ha1 := hx a (List.mem_cons_self ..)
      have hlt : acc.toNat + a.toNat < (k + 1) * 2 ^ 58 := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add ha ha1
      have h64 : acc.toNat + a.toNat < 2 ^ 64 := by
        have hk1 : k + 1 ≤ 9 := by simp only [List.length_cons] at hlen; omega
        exact Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.mul_le_mul_right _ hk1) (by decide))
      have he := bv64_add_noWrap_p1 h64
      obtain ⟨eT, bT⟩ := ih (acc + a) (k + 1) (he ▸ hlt)
        (by simp only [List.length_cons] at hlen; omega)
        (fun x hx' => hx x (List.mem_cons_of_mem a hx'))
      refine ⟨?_, ?_⟩
      · simp only [List.foldl_cons, List.map_cons, List.sum_cons, eT, he]; omega
      · simp only [List.foldl_cons, List.length_cons]
        have hEq : k + (t.length + 1) = k + 1 + t.length := by omega
        rw [hEq]; exact bT
  intro xs m hlm hm9 hx
  cases xs with
  | nil => exact ⟨rfl, by decide⟩
  | cons a t =>
    have ha1 := hx a (List.mem_cons_self ..)
    have hlt1 : (0#64 + a).toNat < 1 * 2 ^ 58 := by rw [BitVec.zero_add, Nat.one_mul]; exact ha1
    obtain ⟨eT, bT⟩ := go t (0#64 + a) 1 hlt1 (by simp only [List.length_cons] at hlm; omega)
      (fun x hx' => hx x (List.mem_cons_of_mem a hx'))
    refine ⟨?_, Nat.lt_of_lt_of_le bT
      (Nat.mul_le_mul_right _ (by simp only [List.length_cons] at hlm; omega))⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [eT, BitVec.zero_add]

theorem scalar_mulInternal_bounds_finish (a b : Fin 9 → BitVec 32)
    (hA : ∀ i : Fin 9, (a i).toNat < 2 ^ 29) (hB : ∀ i : Fin 9, (b i).toNat < 2 ^ 29) :
    let z := dalekScalarMulInternal a b
    (∀ k : Fin 17, (z k).toNat < 9 * 2 ^ 58) ∧
    scalarMul17Val z = scalar29Val a * scalar29Val b := by
  intro z
  let P (i j : Nat) (hi : i < 9 := by decide) (hj : j < 9 := by decide) : BitVec 64 :=
    (a ⟨i, hi⟩).zeroExtend 64 * (b ⟨j, hj⟩).zeroExtend 64
  let p (i j : Nat) (hi : i < 9 := by decide) (hj : j < 9 := by decide) : Nat :=
    (a ⟨i, hi⟩).toNat * (b ⟨j, hj⟩).toNat
  have hPe : ∀ (i j : Nat) (hi : i < 9) (hj : j < 9), (P i j hi hj).toNat = p i j hi hj :=
    fun i j hi hj => bv64_mul_zext_toNat_p1 (a ⟨i, hi⟩) (b ⟨j, hj⟩)
  have hPb : ∀ (i j : Nat) (hi : i < 9) (hj : j < 9), (P i j hi hj).toNat < 2 ^ 58 :=
    fun i j hi hj => by
      rw [hPe i j hi hj]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (hA ⟨i, hi⟩) (hB ⟨j, hj⟩)) (by decide)
  have mk : ∀ (x0 : BitVec 64) (xs : List (BitVec 64)) (v : BitVec 64), xs.foldl (· + ·) x0 = v →
      (x0 :: xs).length ≤ 9 → (∀ x ∈ x0 :: xs, x.toNat < 2 ^ 58) →
      v.toNat = ((x0 :: xs).map BitVec.toNat).sum ∧ v.toNat < 9 * 2 ^ 58 := by
    intro x0 xs v hv hl hx
    have hF : (x0 :: xs).foldl (· + ·) 0#64 = v := by
      simp only [List.foldl_cons, BitVec.zero_add]; exact hv
    rw [← hF]; exact bv64_sumL_toNat (x0 :: xs) 9 hl (by decide) hx
  have memAll : ∀ {x : BitVec 64} {xs : List (BitVec 64)},
      x.toNat < 2 ^ 58 → (∀ y ∈ xs, y.toNat < 2 ^ 58) → ∀ y ∈ x :: xs, y.toNat < 2 ^ 58 := by
    intro x xs hx hxs y hy; simp only [List.mem_cons] at hy
    rcases hy with rfl | h; exact hx; exact hxs y h
  have memNil : ∀ y ∈ ([] : List (BitVec 64)), y.toNat < 2 ^ 58 := fun _ h => nomatch h
  have hS0 := mk (P 0 0) [] (z (f17 0)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 0 _ _) memNil)
  have hS1 := mk (P 0 1) [P 1 0] (z (f17 1)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 1 _ _) (memAll (hPb 1 0 _ _) memNil))
  have hS2 := mk (P 0 2) [P 1 1, P 2 0] (z (f17 2)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 2 _ _) (memAll (hPb 1 1 _ _) (memAll (hPb 2 0 _ _) memNil)))
  have hS3 := mk (P 0 3) [P 1 2, P 2 1, P 3 0] (z (f17 3)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 3 _ _) (memAll (hPb 1 2 _ _)
      (memAll (hPb 2 1 _ _) (memAll (hPb 3 0 _ _) memNil))))
  have hS4 := mk (P 0 4) [P 1 3, P 2 2, P 3 1, P 4 0] (z (f17 4)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 4 _ _) (memAll (hPb 1 3 _ _) (memAll (hPb 2 2 _ _)
      (memAll (hPb 3 1 _ _) (memAll (hPb 4 0 _ _) memNil)))))
  have hS5 := mk (P 0 5) [P 1 4, P 2 3, P 3 2, P 4 1, P 5 0] (z (f17 5)) rfl
    (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 5 _ _) (memAll (hPb 1 4 _ _) (memAll (hPb 2 3 _ _)
      (memAll (hPb 3 2 _ _) (memAll (hPb 4 1 _ _) (memAll (hPb 5 0 _ _) memNil))))))
  have hS6 := mk (P 0 6) [P 1 5, P 2 4, P 3 3, P 4 2, P 5 1, P 6 0] (z (f17 6)) rfl
    (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 6 _ _) (memAll (hPb 1 5 _ _) (memAll (hPb 2 4 _ _)
      (memAll (hPb 3 3 _ _) (memAll (hPb 4 2 _ _)
        (memAll (hPb 5 1 _ _) (memAll (hPb 6 0 _ _) memNil)))))))
  have hS7 := mk (P 0 7) [P 1 6, P 2 5, P 3 4, P 4 3, P 5 2, P 6 1, P 7 0] (z (f17 7)) rfl
    (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 7 _ _) (memAll (hPb 1 6 _ _) (memAll (hPb 2 5 _ _) (memAll (hPb 3 4 _ _)
      (memAll (hPb 4 3 _ _) (memAll (hPb 5 2 _ _)
        (memAll (hPb 6 1 _ _) (memAll (hPb 7 0 _ _) memNil))))))))
  have hS8 := mk (P 0 8) [P 1 7, P 2 6, P 3 5, P 4 4, P 5 3, P 6 2, P 7 1, P 8 0] (z (f17 8)) rfl
    (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 0 8 _ _) (memAll (hPb 1 7 _ _) (memAll (hPb 2 6 _ _) (memAll (hPb 3 5 _ _)
      (memAll (hPb 4 4 _ _) (memAll (hPb 5 3 _ _) (memAll (hPb 6 2 _ _)
        (memAll (hPb 7 1 _ _) (memAll (hPb 8 0 _ _) memNil)))))))))
  have hS9 := mk (P 1 8) [P 2 7, P 3 6, P 4 5, P 5 4, P 6 3, P 7 2, P 8 1] (z (f17 9)) rfl
    (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 1 8 _ _) (memAll (hPb 2 7 _ _) (memAll (hPb 3 6 _ _) (memAll (hPb 4 5 _ _)
      (memAll (hPb 5 4 _ _) (memAll (hPb 6 3 _ _)
        (memAll (hPb 7 2 _ _) (memAll (hPb 8 1 _ _) memNil))))))))
  have hS10 := mk (P 2 8) [P 3 7, P 4 6, P 5 5, P 6 4, P 7 3, P 8 2] (z (f17 10)) rfl
    (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 2 8 _ _) (memAll (hPb 3 7 _ _) (memAll (hPb 4 6 _ _)
      (memAll (hPb 5 5 _ _) (memAll (hPb 6 4 _ _)
        (memAll (hPb 7 3 _ _) (memAll (hPb 8 2 _ _) memNil)))))))
  have hS11 := mk (P 3 8) [P 4 7, P 5 6, P 6 5, P 7 4, P 8 3] (z (f17 11)) rfl
    (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 3 8 _ _) (memAll (hPb 4 7 _ _) (memAll (hPb 5 6 _ _)
      (memAll (hPb 6 5 _ _) (memAll (hPb 7 4 _ _) (memAll (hPb 8 3 _ _) memNil))))))
  have hS12 := mk (P 4 8) [P 5 7, P 6 6, P 7 5, P 8 4] (z (f17 12)) rfl
    (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 4 8 _ _) (memAll (hPb 5 7 _ _) (memAll (hPb 6 6 _ _)
      (memAll (hPb 7 5 _ _) (memAll (hPb 8 4 _ _) memNil)))))
  have hS13 := mk (P 5 8) [P 6 7, P 7 6, P 8 5] (z (f17 13)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 5 8 _ _) (memAll (hPb 6 7 _ _)
      (memAll (hPb 7 6 _ _) (memAll (hPb 8 5 _ _) memNil))))
  have hS14 := mk (P 6 8) [P 7 7, P 8 6] (z (f17 14)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 6 8 _ _) (memAll (hPb 7 7 _ _) (memAll (hPb 8 6 _ _) memNil)))
  have hS15 := mk (P 7 8) [P 8 7] (z (f17 15)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 7 8 _ _) (memAll (hPb 8 7 _ _) memNil))
  have hS16 := mk (P 8 8) [] (z (f17 16)) rfl (Nat.le_of_ble_eq_true rfl)
    (memAll (hPb 8 8 _ _) memNil)
  refine ⟨fun ⟨kv, hkv⟩ => match kv, hkv with
    | 0, _ => hS0.2 | 1, _ => hS1.2 | 2, _ => hS2.2 | 3, _ => hS3.2 | 4, _ => hS4.2
    | 5, _ => hS5.2 | 6, _ => hS6.2 | 7, _ => hS7.2 | 8, _ => hS8.2 | 9, _ => hS9.2
    | 10, _ => hS10.2 | 11, _ => hS11.2 | 12, _ => hS12.2 | 13, _ => hS13.2 | 14, _ => hS14.2
    | 15, _ => hS15.2 | 16, _ => hS16.2 | _ + 17, h => absurd h (by omega), ?_⟩
  unfold scalarMul17Val
  rw [hS0.1, hS1.1, hS2.1, hS3.1, hS4.1, hS5.1, hS6.1, hS7.1, hS8.1, hS9.1,
      hS10.1, hS11.1, hS12.1, hS13.1, hS14.1, hS15.1, hS16.1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hPe]
  let f (i j : Nat) : Nat :=
    if hi : i < 9 then if hj : j < 9 then p i j hi hj * 2 ^ (29 * (i + j)) else 0 else 0
  have hF : ∀ (i j : Nat) (hi : i < 9) (hj : j < 9),
      p i j hi hj * 2 ^ (29 * (i + j)) = f i j := fun i j hi hj => by
    dsimp only [f]; rw [dite_eq_left hi, dite_eq_left hj]
  have hRow : ∀ (i : Nat) (hi : i < 9),
      (a ⟨i, hi⟩).toNat * 2 ^ (29 * i) * scalar29Val b =
      f i 0 + f i 1 + f i 2 + f i 3 + f i 4 + f i 5 + f i 6 + f i 7 + f i 8 := fun i hi => by
    unfold scalar29Val
    have ht : ∀ (j : Nat) (hj : j < 9),
        (a ⟨i, hi⟩).toNat * 2 ^ (29 * i) * ((b ⟨j, hj⟩).toNat * 2 ^ (29 * j)) = f i j := by
      intro j hj; rw [← hF i j hi hj]; dsimp only [p]; rw [Nat.mul_add, Nat.pow_add]; ac_rfl
    have ht0 : (a ⟨i, hi⟩).toNat * 2 ^ (29 * i) * (b (f9 0)).toNat = f i 0 := by
      simpa only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] using ht 0 (by decide)
    simp only [Nat.mul_add]
    rw [ht0, ht 1 (by decide), ht 2 (by decide), ht 3 (by decide), ht 4 (by decide),
        ht 5 (by decide), ht 6 (by decide), ht 7 (by decide), ht 8 (by decide)]
  have hRHS : scalar29Val a * scalar29Val b =
      (f 0 0 + f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 + f 0 7 + f 0 8) +
      (f 1 0 + f 1 1 + f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 + f 1 7 + f 1 8) +
      (f 2 0 + f 2 1 + f 2 2 + f 2 3 + f 2 4 + f 2 5 + f 2 6 + f 2 7 + f 2 8) +
      (f 3 0 + f 3 1 + f 3 2 + f 3 3 + f 3 4 + f 3 5 + f 3 6 + f 3 7 + f 3 8) +
      (f 4 0 + f 4 1 + f 4 2 + f 4 3 + f 4 4 + f 4 5 + f 4 6 + f 4 7 + f 4 8) +
      (f 5 0 + f 5 1 + f 5 2 + f 5 3 + f 5 4 + f 5 5 + f 5 6 + f 5 7 + f 5 8) +
      (f 6 0 + f 6 1 + f 6 2 + f 6 3 + f 6 4 + f 6 5 + f 6 6 + f 6 7 + f 6 8) +
      (f 7 0 + f 7 1 + f 7 2 + f 7 3 + f 7 4 + f 7 5 + f 7 6 + f 7 7 + f 7 8) +
      (f 8 0 + f 8 1 + f 8 2 + f 8 3 + f 8 4 + f 8 5 + f 8 6 + f 8 7 + f 8 8) := by
    conv => lhs; arg 1; unfold scalar29Val
    simp only [Nat.add_mul]
    have h0 : (a ⟨0, by decide⟩).toNat * scalar29Val b =
        (a ⟨0, by decide⟩).toNat * 2 ^ (29 * 0) * scalar29Val b := by simp
    rw [h0, hRow 0 (by decide), hRow 1 (by decide), hRow 2 (by decide), hRow 3 (by decide),
        hRow 4 (by decide), hRow 5 (by decide), hRow 6 (by decide), hRow 7 (by decide),
        hRow 8 (by decide)]
  rw [hRHS, ← diag17_eq_rows9 f]
  simp only [Nat.add_mul]
  have h00 : p 0 0 = f 0 0 := by
    simpa only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one] using
      hF 0 0 (by decide) (by decide)
  have hFw : ∀ (i j : Nat) (hi : i < 9) (hj : j < 9) (e : Nat),
      e = 29 * (i + j) → p i j hi hj * 2 ^ e = f i j :=
    fun i j hi hj _ he => he ▸ hF i j hi hj
  rw [h00, hFw 0 1 _ _ 29 rfl, hFw 1 0 _ _ 29 rfl, hFw 0 2 _ _ 58 rfl, hFw 1 1 _ _ 58 rfl,
      hFw 2 0 _ _ 58 rfl, hFw 0 3 _ _ 87 rfl, hFw 1 2 _ _ 87 rfl, hFw 2 1 _ _ 87 rfl,
      hFw 3 0 _ _ 87 rfl, hFw 0 4 _ _ 116 rfl, hFw 1 3 _ _ 116 rfl, hFw 2 2 _ _ 116 rfl,
      hFw 3 1 _ _ 116 rfl, hFw 4 0 _ _ 116 rfl, hFw 0 5 _ _ 145 rfl, hFw 1 4 _ _ 145 rfl,
      hFw 2 3 _ _ 145 rfl, hFw 3 2 _ _ 145 rfl, hFw 4 1 _ _ 145 rfl, hFw 5 0 _ _ 145 rfl,
      hFw 0 6 _ _ 174 rfl, hFw 1 5 _ _ 174 rfl, hFw 2 4 _ _ 174 rfl, hFw 3 3 _ _ 174 rfl,
      hFw 4 2 _ _ 174 rfl, hFw 5 1 _ _ 174 rfl, hFw 6 0 _ _ 174 rfl, hFw 0 7 _ _ 203 rfl,
      hFw 1 6 _ _ 203 rfl, hFw 2 5 _ _ 203 rfl, hFw 3 4 _ _ 203 rfl, hFw 4 3 _ _ 203 rfl,
      hFw 5 2 _ _ 203 rfl, hFw 6 1 _ _ 203 rfl, hFw 7 0 _ _ 203 rfl, hFw 0 8 _ _ 232 rfl,
      hFw 1 7 _ _ 232 rfl, hFw 2 6 _ _ 232 rfl, hFw 3 5 _ _ 232 rfl, hFw 4 4 _ _ 232 rfl,
      hFw 5 3 _ _ 232 rfl, hFw 6 2 _ _ 232 rfl, hFw 7 1 _ _ 232 rfl, hFw 8 0 _ _ 232 rfl,
      hFw 1 8 _ _ 261 rfl, hFw 2 7 _ _ 261 rfl, hFw 3 6 _ _ 261 rfl, hFw 4 5 _ _ 261 rfl,
      hFw 5 4 _ _ 261 rfl, hFw 6 3 _ _ 261 rfl, hFw 7 2 _ _ 261 rfl, hFw 8 1 _ _ 261 rfl,
      hFw 2 8 _ _ 290 rfl, hFw 3 7 _ _ 290 rfl, hFw 4 6 _ _ 290 rfl, hFw 5 5 _ _ 290 rfl,
      hFw 6 4 _ _ 290 rfl, hFw 7 3 _ _ 290 rfl, hFw 8 2 _ _ 290 rfl, hFw 3 8 _ _ 319 rfl,
      hFw 4 7 _ _ 319 rfl, hFw 5 6 _ _ 319 rfl, hFw 6 5 _ _ 319 rfl, hFw 7 4 _ _ 319 rfl,
      hFw 8 3 _ _ 319 rfl, hFw 4 8 _ _ 348 rfl, hFw 5 7 _ _ 348 rfl, hFw 6 6 _ _ 348 rfl,
      hFw 7 5 _ _ 348 rfl, hFw 8 4 _ _ 348 rfl, hFw 5 8 _ _ 377 rfl, hFw 6 7 _ _ 377 rfl,
      hFw 7 6 _ _ 377 rfl, hFw 8 5 _ _ 377 rfl, hFw 6 8 _ _ 406 rfl, hFw 7 7 _ _ 406 rfl,
      hFw 8 6 _ _ 406 rfl, hFw 7 8 _ _ 435 rfl, hFw 8 7 _ _ 435 rfl, hFw 8 8 _ _ 464 rfl]
  simp only [Nat.add_assoc]

/-- Zero-bloat 17-step incremental regrouping (all `<= 10`-term `ac_rfl`s, `< 50 ms`!). -/
private theorem mont_regroup_17 (z : Nat → Nat) (m : Nat → Nat → Nat) :
    (z 0 + m 0 0) +
    (z 1 + (m 0 1 + m 1 0)) +
    (z 2 + (m 0 2 + (m 1 1 + m 2 0))) +
    (z 3 + (m 0 3 + (m 1 2 + (m 2 1 + m 3 0)))) +
    (z 4 + (m 0 4 + (m 1 3 + (m 2 2 + (m 3 1 + m 4 0))))) +
    (z 5 + (m 1 4 + (m 2 3 + (m 3 2 + (m 4 1 + m 5 0))))) +
    (z 6 + (m 2 4 + (m 3 3 + (m 4 2 + (m 5 1 + m 6 0))))) +
    (z 7 + (m 3 4 + (m 4 3 + (m 5 2 + (m 6 1 + m 7 0))))) +
    (z 8 + (m 0 8 + (m 4 4 + (m 5 3 + (m 6 2 + (m 7 1 + m 8 0)))))) +
    (z 9 + (m 1 8 + (m 5 4 + (m 6 3 + (m 7 2 + m 8 1))))) +
    (z 10 + (m 2 8 + (m 6 4 + (m 7 3 + m 8 2)))) +
    (z 11 + (m 3 8 + (m 7 4 + m 8 3))) +
    (z 12 + (m 4 8 + m 8 4)) +
    (z 13 + m 5 8) +
    (z 14 + m 6 8) +
    (z 15 + m 7 8) +
    (z 16 + m 8 8) =
    (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7 + z 8 + z 9 + z 10 +
     z 11 + z 12 + z 13 + z 14 + z 15 + z 16) +
    ((m 0 0 + m 0 1 + m 0 2 + m 0 3 + m 0 4 + m 0 8) +
     (m 1 0 + m 1 1 + m 1 2 + m 1 3 + m 1 4 + m 1 8) +
     (m 2 0 + m 2 1 + m 2 2 + m 2 3 + m 2 4 + m 2 8) +
     (m 3 0 + m 3 1 + m 3 2 + m 3 3 + m 3 4 + m 3 8) +
     (m 4 0 + m 4 1 + m 4 2 + m 4 3 + m 4 4 + m 4 8) +
     (m 5 0 + m 5 1 + m 5 2 + m 5 3 + m 5 4 + m 5 8) +
     (m 6 0 + m 6 1 + m 6 2 + m 6 3 + m 6 4 + m 6 8) +
     (m 7 0 + m 7 1 + m 7 2 + m 7 3 + m 7 4 + m 7 8) +
     (m 8 0 + m 8 1 + m 8 2 + m 8 3 + m 8 4 + m 8 8)) := by
  have az : ∀ {Z M zk mk : Nat}, (Z + M) + (zk + mk) = (Z + zk) + (M + mk) :=
    fun {_ _ _ _} => by ac_rfl
  have s1 : (z 0 + m 0 0) + (z 1 + (m 0 1 + m 1 0)) =
      (z 0 + z 1) + ((m 0 0 + m 0 1) + m 1 0) := by ac_rfl
  have s2 : ∀ {Z a b : Nat}, (Z + (a + b)) + (z 2 + (m 0 2 + (m 1 1 + m 2 0))) =
      (Z + z 2) + ((a + m 0 2) + (b + m 1 1) + m 2 0) := fun {_ _ _} => by
    rw [az]; congr 1; ac_rfl
  have s3 : ∀ {Z a b c : Nat}, (Z + (a + b + c)) + (z 3 + (m 0 3 + (m 1 2 + (m 2 1 + m 3 0)))) =
      (Z + z 3) + ((a + m 0 3) + (b + m 1 2) + (c + m 2 1) + m 3 0) := fun {_ _ _ _} => by
    rw [az]; congr 1; ac_rfl
  have s4 : ∀ {Z a b c d : Nat},
      (Z + (a + b + c + d)) + (z 4 + (m 0 4 + (m 1 3 + (m 2 2 + (m 3 1 + m 4 0))))) =
      (Z + z 4) + ((a + m 0 4) + (b + m 1 3) + (c + m 2 2) + (d + m 3 1) + m 4 0) :=
    fun {_ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have s5 : ∀ {Z r0 a b c d : Nat},
      (Z + (r0 + a + b + c + d)) + (z 5 + (m 1 4 + (m 2 3 + (m 3 2 + (m 4 1 + m 5 0))))) =
      (Z + z 5) + (r0 + (a + m 1 4) + (b + m 2 3) + (c + m 3 2) + (d + m 4 1) + m 5 0) :=
    fun {_ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have s6 : ∀ {Z r0 r1 a b c d : Nat},
      (Z + (r0 + r1 + a + b + c + d)) + (z 6 + (m 2 4 + (m 3 3 + (m 4 2 + (m 5 1 + m 6 0))))) =
      (Z + z 6) + (r0 + r1 + (a + m 2 4) + (b + m 3 3) + (c + m 4 2) + (d + m 5 1) + m 6 0) :=
    fun {_ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have s7 : ∀ {Z r0 r1 r2 a b c d : Nat},
      (Z + (r0 + r1 + r2 + a + b + c + d)) +
      (z 7 + (m 3 4 + (m 4 3 + (m 5 2 + (m 6 1 + m 7 0))))) =
      (Z + z 7) + (r0 + r1 + r2 + (a + m 3 4) + (b + m 4 3) + (c + m 5 2) +
        (d + m 6 1) + m 7 0) := fun {_ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have s8 : ∀ {Z r0 r1 r2 r3 a b c d : Nat},
      (Z + (r0 + r1 + r2 + r3 + a + b + c + d)) +
      (z 8 + (m 0 8 + (m 4 4 + (m 5 3 + (m 6 2 + (m 7 1 + m 8 0)))))) =
      (Z + z 8) + ((r0 + m 0 8) + r1 + r2 + r3 + (a + m 4 4) + (b + m 5 3) + (c + m 6 2) +
        (d + m 7 1) + m 8 0) := fun {_ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have g0 : ∀ {Z r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat},
      (Z + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)) +
      (z 9 + (m 1 8 + (m 5 4 + (m 6 3 + (m 7 2 + m 8 1))))) =
      (Z + z 9) + (r0 + (r1 + m 1 8) + r2 + r3 + r4 + (r5 + m 5 4) + (r6 + m 6 3) +
        (r7 + m 7 2) + (r8 + m 8 1)) := fun {_ _ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have g1 : ∀ {Z r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat},
      (Z + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)) +
      (z 10 + (m 2 8 + (m 6 4 + (m 7 3 + m 8 2)))) =
      (Z + z 10) + (r0 + r1 + (r2 + m 2 8) + r3 + r4 + r5 + (r6 + m 6 4) +
        (r7 + m 7 3) + (r8 + m 8 2)) := fun {_ _ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have g2 : ∀ {Z r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat},
      (Z + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)) +
      (z 11 + (m 3 8 + (m 7 4 + m 8 3))) =
      (Z + z 11) + (r0 + r1 + r2 + (r3 + m 3 8) + r4 + r5 + r6 + (r7 + m 7 4) +
        (r8 + m 8 3)) := fun {_ _ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have g3 : ∀ {Z r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat},
      (Z + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)) + (z 12 + (m 4 8 + m 8 4)) =
      (Z + z 12) + (r0 + r1 + r2 + r3 + (r4 + m 4 8) + r5 + r6 + r7 + (r8 + m 8 4)) :=
    fun {_ _ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have g4 : ∀ {Z r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat},
      (Z + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)) + (z 13 + m 5 8) =
      (Z + z 13) + (r0 + r1 + r2 + r3 + r4 + (r5 + m 5 8) + r6 + r7 + r8) :=
    fun {_ _ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have g5 : ∀ {Z r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat},
      (Z + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)) + (z 14 + m 6 8) =
      (Z + z 14) + (r0 + r1 + r2 + r3 + r4 + r5 + (r6 + m 6 8) + r7 + r8) :=
    fun {_ _ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have g6 : ∀ {Z r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat},
      (Z + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)) + (z 15 + m 7 8) =
      (Z + z 15) + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + (r7 + m 7 8) + r8) :=
    fun {_ _ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; ac_rfl
  have g7 : ∀ {Z r0 r1 r2 r3 r4 r5 r6 r7 r8 : Nat},
      (Z + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8)) + (z 16 + m 8 8) =
      (Z + z 16) + (r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + (r8 + m 8 8)) :=
    fun {_ _ _ _ _ _ _ _ _ _} => by rw [az]; congr 1; rw [Nat.add_assoc]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, g0, g1, g2, g3, g4, g5, g6, g7]

private theorem mont_step1 {cPrev cNext A B k c : Nat} (hc : k + 29 = c)
    (h1 : cPrev * 2 ^ k = A) (h2 : cNext * 2 ^ 29 = cPrev + B) :
    cNext * 2 ^ c = A + B * 2 ^ k := by
  subst hc
  have hm := congrArg (· * 2 ^ k) h2
  rw [Nat.add_mul, Nat.mul_assoc cNext (2 ^ 29) (2 ^ k), ← Nat.pow_add, Nat.add_comm 29 k] at hm
  rw [hm, h1]

private theorem mont_step2 {cPrev cNext R w A B k c : Nat} (hc : k + 29 = c)
    (h1 : cPrev * 2 ^ k + R = A) (h2 : cNext * 2 ^ 29 + w = cPrev + B) :
    cNext * 2 ^ c + (R + w * 2 ^ k) = A + B * 2 ^ k := by
  subst hc
  have hm := congrArg (· * 2 ^ k) h2
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc cNext (2 ^ 29) (2 ^ k),
      ← Nat.pow_add, Nat.add_comm 29 k] at hm
  have hL : cNext * 2 ^ (k + 29) + (R + w * 2 ^ k) =
      (cNext * 2 ^ (k + 29) + w * 2 ^ k) + R := by
    rw [← Nat.add_assoc, Nat.add_right_comm]
  rw [hL, hm, Nat.add_right_comm, h1]

private theorem edL_decomp_p1 :
    edL = (edL29 (f9 0)).toNat + (edL29 (f9 1)).toNat * 2 ^ 29 +
      (edL29 (f9 2)).toNat * 2 ^ 58 + (edL29 (f9 3)).toNat * 2 ^ 87 +
      (edL29 (f9 4)).toNat * 2 ^ 116 + (edL29 (f9 8)).toNat * 2 ^ 232 := by decide

private noncomputable def p2w (k : Nat) : Nat := match k with
  | 0 => 1 | 1 => 2 ^ 29 | 2 => 2 ^ 58 | 3 => 2 ^ 87 | 4 => 2 ^ 116 | 5 => 2 ^ 145
  | 6 => 2 ^ 174 | 7 => 2 ^ 203 | 8 => 2 ^ 232 | 9 => 2 ^ 261 | 10 => 2 ^ 290
  | 11 => 2 ^ 319 | 12 => 2 ^ 348 | 13 => 2 ^ 377 | 14 => 2 ^ 406 | 15 => 2 ^ 435
  | _ => 2 ^ 464

private theorem pow2_eq_exp {e1 e2 : Nat} (h : e1 = e2) : 2 ^ e1 = 2 ^ e2 := by
  subst h; rfl

private theorem p2w_eq (k : Nat) (hk : k ≤ 16) : p2w k = 2 ^ (29 * k) := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => unfold p2w; exact pow2_eq_exp (e1 := 29) (e2 := 29 * 1) rfl
  | 2, _ => unfold p2w; exact pow2_eq_exp (e1 := 58) (e2 := 29 * 2) rfl
  | 3, _ => unfold p2w; exact pow2_eq_exp (e1 := 87) (e2 := 29 * 3) rfl
  | 4, _ => unfold p2w; exact pow2_eq_exp (e1 := 116) (e2 := 29 * 4) rfl
  | 5, _ => unfold p2w; exact pow2_eq_exp (e1 := 145) (e2 := 29 * 5) rfl
  | 6, _ => unfold p2w; exact pow2_eq_exp (e1 := 174) (e2 := 29 * 6) rfl
  | 7, _ => unfold p2w; exact pow2_eq_exp (e1 := 203) (e2 := 29 * 7) rfl
  | 8, _ => unfold p2w; exact pow2_eq_exp (e1 := 232) (e2 := 29 * 8) rfl
  | 9, _ => unfold p2w; exact pow2_eq_exp (e1 := 261) (e2 := 29 * 9) rfl
  | 10, _ => unfold p2w; exact pow2_eq_exp (e1 := 290) (e2 := 29 * 10) rfl
  | 11, _ => unfold p2w; exact pow2_eq_exp (e1 := 319) (e2 := 29 * 11) rfl
  | 12, _ => unfold p2w; exact pow2_eq_exp (e1 := 348) (e2 := 29 * 12) rfl
  | 13, _ => unfold p2w; exact pow2_eq_exp (e1 := 377) (e2 := 29 * 13) rfl
  | 14, _ => unfold p2w; exact pow2_eq_exp (e1 := 406) (e2 := 29 * 14) rfl
  | 15, _ => unfold p2w; exact pow2_eq_exp (e1 := 435) (e2 := 29 * 15) rfl
  | 16, _ => unfold p2w; exact pow2_eq_exp (e1 := 464) (e2 := 29 * 16) rfl
  | _ + 17, h => exact absurd h (by omega)

private theorem p2w_mul (i j : Nat) (hi : i < 9) (hj : j < 9) :
    p2w i * p2w j = p2w (i + j) := by
  rw [p2w_eq i (by omega), p2w_eq j (by omega), p2w_eq (i + j) (by omega),
      ← Nat.pow_add, ← Nat.mul_add]

private theorem mont_nrow_P (P : Nat → Nat) (hM : ∀ i j, i < 9 → j < 9 → P i * P j = P (i + j))
    (L0 L1 L2 L3 L4 L8 nv sh : Nat) (hsh : sh < 9) :
    nv * P sh * (L0 + L1 * P 1 + L2 * P 2 + L3 * P 3 + L4 * P 4 + L8 * P 8) =
    nv * L0 * P sh + nv * L1 * P (sh + 1) + nv * L2 * P (sh + 2) +
    nv * L3 * P (sh + 3) + nv * L4 * P (sh + 4) + nv * L8 * P (sh + 8) := by
  simp only [Nat.mul_add]
  have step : ∀ (c j : Nat) (hj : j < 9), nv * P sh * (c * P j) = nv * c * P (sh + j) := by
    intro c j hj; rw [← hM sh j hsh hj]; ac_rfl
  rw [step L1 1 (by decide), step L2 2 (by decide), step L3 3 (by decide),
      step L4 4 (by decide), step L8 8 (by decide), Nat.mul_right_comm nv (P sh) L0]

private theorem pow2_mul_eq {a b c : Nat} (h : a + b = c) : 2 ^ c = 2 ^ a * 2 ^ b :=
  (pow2_add_eq h).symm.trans (Nat.pow_add 2 a b)

private theorem mont_lhs_gen (B q0 q1 q2 q3 q4 q5 q6 q7 c7 : Nat) :
    c7 * (B * 2 ^ 232) +
    (0 + q0 * B + q1 * (B * 2 ^ 29) + q2 * (B * 2 ^ 58) + q3 * (B * 2 ^ 87) +
     q4 * (B * 2 ^ 116) + q5 * (B * 2 ^ 145) + q6 * (B * 2 ^ 174) + q7 * (B * 2 ^ 203)) =
    B * (q0 + q1 * 2 ^ 29 + q2 * 2 ^ 58 + q3 * 2 ^ 87 + q4 * 2 ^ 116 +
      q5 * 2 ^ 145 + q6 * 2 ^ 174 + q7 * 2 ^ 203 + c7 * 2 ^ 232) := by
  rw [Nat.zero_add]; simp only [Nat.mul_add]
  have hP : ∀ (x a : Nat), B * (x * a) = x * (B * a) := fun x a => by ac_rfl
  rw [hP q1 _, hP q2 _, hP q3 _, hP q4 _, hP q5 _, hP q6 _, hP q7 _, hP c7 _, Nat.mul_comm B q0]
  ac_rfl

private theorem mont_lhs_eq (q0 q1 q2 q3 q4 q5 q6 q7 c7 : Nat) :
    c7 * 2 ^ 493 +
    (0 + q0 * 2 ^ 261 + q1 * 2 ^ 290 + q2 * 2 ^ 319 + q3 * 2 ^ 348 +
     q4 * 2 ^ 377 + q5 * 2 ^ 406 + q6 * 2 ^ 435 + q7 * 2 ^ 464) =
    2 ^ 261 * (q0 + q1 * 2 ^ 29 + q2 * 2 ^ 58 + q3 * 2 ^ 87 + q4 * 2 ^ 116 +
      q5 * 2 ^ 145 + q6 * 2 ^ 174 + q7 * 2 ^ 203 + c7 * 2 ^ 232) := by
  have h := mont_lhs_gen (2 ^ 261) q0 q1 q2 q3 q4 q5 q6 q7 c7
  rw [← pow2_mul_eq (a := 261) (b := 232) (c := 493) rfl,
      ← pow2_mul_eq (a := 261) (b := 29) (c := 290) rfl,
      ← pow2_mul_eq (a := 261) (b := 58) (c := 319) rfl,
      ← pow2_mul_eq (a := 261) (b := 87) (c := 348) rfl,
      ← pow2_mul_eq (a := 261) (b := 116) (c := 377) rfl,
      ← pow2_mul_eq (a := 261) (b := 145) (c := 406) rfl,
      ← pow2_mul_eq (a := 261) (b := 174) (c := 435) rfl,
      ← pow2_mul_eq (a := 261) (b := 203) (c := 464) rfl] at h
  exact h

private theorem mont_addCZ (c zk : BitVec 64) (hc : c.toNat < 2 ^ 35)
    (hzk : zk.toNat < 9 * 2 ^ 58) :
    (c + zk).toNat = c.toNat + zk.toNat ∧ (c + zk).toNat < 10 * 2 ^ 58 := by
  have h : c.toNat + zk.toNat < 10 * 2 ^ 58 := by omega
  have he := bv64_add_noWrap_p1 (Nat.lt_trans h (by decide))
  exact ⟨he, he ▸ h⟩

private theorem mont_addM {u : BitVec 64} {n : BitVec 32} {i : Fin 9} {k : Nat}
    (hu : u.toNat < k * 2 ^ 58) (hn : n.toNat < 2 ^ 29) (hk : k < 16) :
    (u + mL64 n i).toNat = u.toNat + n.toNat * (edL29 i).toNat ∧
    (u + mL64 n i).toNat < (k + 1) * 2 ^ 58 := by
  have em := bv64_mul_zext_toNat_p1 n (edL29 i)
  have bm : (mL64 n i).toNat < 2 ^ 58 := by
    change (n.zeroExtend 64 * (edL29 i).zeroExtend 64).toNat < 2 ^ 58
    rw [em]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hn (edL29_lt_29_p1 i)) (by decide)
  have hlt : u.toNat + (mL64 n i).toNat < (k + 1) * 2 ^ 58 := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add hu bm
  have h64 : u.toNat + (mL64 n i).toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.mul_le_mul_right _ hk) (by decide))
  have ea := bv64_add_noWrap_p1 h64
  exact ⟨ea.trans (by rw [em]), ea ▸ hlt⟩

private theorem mont_reduce_part1_eqs (z : Fin 17 → BitVec 64)
    (hZ : ∀ k : Fin 17, (z k).toNat < 9 * 2 ^ 58) :
    let p0 := montP0 z; let p1 := montP1 z; let p2 := montP2 z; let p3 := montP3 z
    let p4 := montP4 z; let p5 := montP5 z; let p6 := montP6 z; let p7 := montP7 z
    let p8 := montP8 z
    let L (j : Nat) (hj : j < 9 := by decide) := (edL29 ⟨j, hj⟩).toNat
    p0.2.toNat < 2 ^ 29 ∧ p1.2.toNat < 2 ^ 29 ∧ p2.2.toNat < 2 ^ 29 ∧
    p3.2.toNat < 2 ^ 29 ∧ p4.2.toNat < 2 ^ 29 ∧ p5.2.toNat < 2 ^ 29 ∧
    p6.2.toNat < 2 ^ 29 ∧ p7.2.toNat < 2 ^ 29 ∧ p8.2.toNat < 2 ^ 29 ∧
    p8.1.toNat < 2 ^ 35 ∧
    p8.1.toNat * 2 ^ 261 =
      (z (f17 0)).toNat + p0.2.toNat * L 0 +
      ((z (f17 1)).toNat + (p0.2.toNat * L 1 + p1.2.toNat * L 0)) * 2 ^ 29 +
      ((z (f17 2)).toNat + (p0.2.toNat * L 2 + (p1.2.toNat * L 1 + p2.2.toNat * L 0))) * 2 ^ 58 +
      ((z (f17 3)).toNat + (p0.2.toNat * L 3 + (p1.2.toNat * L 2 +
        (p2.2.toNat * L 1 + p3.2.toNat * L 0)))) * 2 ^ 87 +
      ((z (f17 4)).toNat + (p0.2.toNat * L 4 + (p1.2.toNat * L 3 + (p2.2.toNat * L 2 +
        (p3.2.toNat * L 1 + p4.2.toNat * L 0))))) * 2 ^ 116 +
      ((z (f17 5)).toNat + (p1.2.toNat * L 4 + (p2.2.toNat * L 3 + (p3.2.toNat * L 2 +
        (p4.2.toNat * L 1 + p5.2.toNat * L 0))))) * 2 ^ 145 +
      ((z (f17 6)).toNat + (p2.2.toNat * L 4 + (p3.2.toNat * L 3 + (p4.2.toNat * L 2 +
        (p5.2.toNat * L 1 + p6.2.toNat * L 0))))) * 2 ^ 174 +
      ((z (f17 7)).toNat + (p3.2.toNat * L 4 + (p4.2.toNat * L 3 + (p5.2.toNat * L 2 +
        (p6.2.toNat * L 1 + p7.2.toNat * L 0))))) * 2 ^ 203 +
      ((z (f17 8)).toNat + (p0.2.toNat * L 8 + (p4.2.toNat * L 4 + (p5.2.toNat * L 3 +
        (p6.2.toNat * L 2 + (p7.2.toNat * L 1 + p8.2.toNat * L 0)))))) * 2 ^ 232 := by
  intro p0 p1 p2 p3 p4 p5 p6 p7 p8 L
  obtain ⟨n0Lt, e0, c0Lt⟩ := mont_p1_eq (p := p0) rfl (Nat.lt_trans (hZ (f17 0)) (by decide))
  obtain ⟨a1a, b1a⟩ := mont_addCZ p0.1 (z (f17 1)) c0Lt (hZ (f17 1))
  obtain ⟨a1b, b1b⟩ := mont_addM b1a n0Lt (i := f9 1) (by decide)
  obtain ⟨n1Lt, e1, c1Lt⟩ := mont_p1_eq (p := p1) rfl (Nat.lt_of_lt_of_le b1b (by decide))
  obtain ⟨a2a, b2a⟩ := mont_addCZ p1.1 (z (f17 2)) c1Lt (hZ (f17 2))
  obtain ⟨a2b, b2b⟩ := mont_addM b2a n0Lt (i := f9 2) (by decide)
  obtain ⟨a2c, b2c⟩ := mont_addM b2b n1Lt (i := f9 1) (by decide)
  obtain ⟨n2Lt, e2, c2Lt⟩ := mont_p1_eq (p := p2) rfl (Nat.lt_of_lt_of_le b2c (by decide))
  obtain ⟨a3a, b3a⟩ := mont_addCZ p2.1 (z (f17 3)) c2Lt (hZ (f17 3))
  obtain ⟨a3b, b3b⟩ := mont_addM b3a n0Lt (i := f9 3) (by decide)
  obtain ⟨a3c, b3c⟩ := mont_addM b3b n1Lt (i := f9 2) (by decide)
  obtain ⟨a3d, b3d⟩ := mont_addM b3c n2Lt (i := f9 1) (by decide)
  obtain ⟨n3Lt, e3, c3Lt⟩ := mont_p1_eq (p := p3) rfl (Nat.lt_of_lt_of_le b3d (by decide))
  obtain ⟨a4a, b4a⟩ := mont_addCZ p3.1 (z (f17 4)) c3Lt (hZ (f17 4))
  obtain ⟨a4b, b4b⟩ := mont_addM b4a n0Lt (i := f9 4) (by decide)
  obtain ⟨a4c, b4c⟩ := mont_addM b4b n1Lt (i := f9 3) (by decide)
  obtain ⟨a4d, b4d⟩ := mont_addM b4c n2Lt (i := f9 2) (by decide)
  obtain ⟨a4e, b4e⟩ := mont_addM b4d n3Lt (i := f9 1) (by decide)
  obtain ⟨n4Lt, e4, c4Lt⟩ := mont_p1_eq (p := p4) rfl (Nat.lt_of_lt_of_le b4e (by decide))
  obtain ⟨a5a, b5a⟩ := mont_addCZ p4.1 (z (f17 5)) c4Lt (hZ (f17 5))
  obtain ⟨a5b, b5b⟩ := mont_addM b5a n1Lt (i := f9 4) (by decide)
  obtain ⟨a5c, b5c⟩ := mont_addM b5b n2Lt (i := f9 3) (by decide)
  obtain ⟨a5d, b5d⟩ := mont_addM b5c n3Lt (i := f9 2) (by decide)
  obtain ⟨a5e, b5e⟩ := mont_addM b5d n4Lt (i := f9 1) (by decide)
  obtain ⟨n5Lt, e5, c5Lt⟩ := mont_p1_eq (p := p5) rfl (Nat.lt_of_lt_of_le b5e (by decide))
  obtain ⟨a6a, b6a⟩ := mont_addCZ p5.1 (z (f17 6)) c5Lt (hZ (f17 6))
  obtain ⟨a6b, b6b⟩ := mont_addM b6a n2Lt (i := f9 4) (by decide)
  obtain ⟨a6c, b6c⟩ := mont_addM b6b n3Lt (i := f9 3) (by decide)
  obtain ⟨a6d, b6d⟩ := mont_addM b6c n4Lt (i := f9 2) (by decide)
  obtain ⟨a6e, b6e⟩ := mont_addM b6d n5Lt (i := f9 1) (by decide)
  obtain ⟨n6Lt, e6, c6Lt⟩ := mont_p1_eq (p := p6) rfl (Nat.lt_of_lt_of_le b6e (by decide))
  obtain ⟨a7a, b7a⟩ := mont_addCZ p6.1 (z (f17 7)) c6Lt (hZ (f17 7))
  obtain ⟨a7b, b7b⟩ := mont_addM b7a n3Lt (i := f9 4) (by decide)
  obtain ⟨a7c, b7c⟩ := mont_addM b7b n4Lt (i := f9 3) (by decide)
  obtain ⟨a7d, b7d⟩ := mont_addM b7c n5Lt (i := f9 2) (by decide)
  obtain ⟨a7e, b7e⟩ := mont_addM b7d n6Lt (i := f9 1) (by decide)
  obtain ⟨n7Lt, e7, c7Lt⟩ := mont_p1_eq (p := p7) rfl (Nat.lt_of_lt_of_le b7e (by decide))
  obtain ⟨a8a, b8a⟩ := mont_addCZ p7.1 (z (f17 8)) c7Lt (hZ (f17 8))
  obtain ⟨a8b, b8b⟩ := mont_addM b8a n0Lt (i := f9 8) (by decide)
  obtain ⟨a8c, b8c⟩ := mont_addM b8b n4Lt (i := f9 4) (by decide)
  obtain ⟨a8d, b8d⟩ := mont_addM b8c n5Lt (i := f9 3) (by decide)
  obtain ⟨a8e, b8e⟩ := mont_addM b8d n6Lt (i := f9 2) (by decide)
  obtain ⟨a8f, b8f⟩ := mont_addM b8e n7Lt (i := f9 1) (by decide)
  obtain ⟨n8Lt, e8, c8Lt⟩ := mont_p1_eq (p := p8) rfl (Nat.lt_of_lt_of_le b8f (by decide))
  rw [a1b, a1a] at e1; rw [a2c, a2b, a2a] at e2; rw [a3d, a3c, a3b, a3a] at e3
  rw [a4e, a4d, a4c, a4b, a4a] at e4; rw [a5e, a5d, a5c, a5b, a5a] at e5
  rw [a6e, a6d, a6c, a6b, a6a] at e6; rw [a7e, a7d, a7c, a7b, a7a] at e7
  rw [a8f, a8e, a8d, a8c, a8b, a8a] at e8
  have t1 := mont_step1 (c := 58) rfl e0 (by simpa only [Nat.add_assoc] using e1)
  have t2 := mont_step1 (c := 87) rfl t1 (by simpa only [Nat.add_assoc] using e2)
  have t3 := mont_step1 (c := 116) rfl t2 (by simpa only [Nat.add_assoc] using e3)
  have t4 := mont_step1 (c := 145) rfl t3 (by simpa only [Nat.add_assoc] using e4)
  have t5 := mont_step1 (c := 174) rfl t4 (by simpa only [Nat.add_assoc] using e5)
  have t6 := mont_step1 (c := 203) rfl t5 (by simpa only [Nat.add_assoc] using e6)
  have t7 := mont_step1 (c := 232) rfl t6 (by simpa only [Nat.add_assoc] using e7)
  have t8 := mont_step1 (c := 261) rfl t7 (by simpa only [Nat.add_assoc] using e8)
  exact ⟨n0Lt, n1Lt, n2Lt, n3Lt, n4Lt, n5Lt, n6Lt, n7Lt, n8Lt, c8Lt, t8⟩

private theorem mont_reduce_part2_eqs (z : Fin 17 → BitVec 64) (A8 : Nat)
    (hZ : ∀ k : Fin 17, (z k).toNat < 9 * 2 ^ 58)
    (n1Lt : (montP1 z).2.toNat < 2 ^ 29) (n2Lt : (montP2 z).2.toNat < 2 ^ 29)
    (n3Lt : (montP3 z).2.toNat < 2 ^ 29) (n4Lt : (montP4 z).2.toNat < 2 ^ 29)
    (n5Lt : (montP5 z).2.toNat < 2 ^ 29) (n6Lt : (montP6 z).2.toNat < 2 ^ 29)
    (n7Lt : (montP7 z).2.toNat < 2 ^ 29) (n8Lt : (montP8 z).2.toNat < 2 ^ 29)
    (c8Lt : (montP8 z).1.toNat < 2 ^ 35)
    (t8 : (montP8 z).1.toNat * 2 ^ 261 = A8) :
    let p1 := montP1 z; let p2 := montP2 z; let p3 := montP3 z; let p4 := montP4 z
    let p5 := montP5 z; let p6 := montP6 z; let p7 := montP7 z; let p8 := montP8 z
    let q0 := montQ0 z; let q1 := montQ1 z; let q2 := montQ2 z; let q3 := montQ3 z
    let q4 := montQ4 z; let q5 := montQ5 z; let q6 := montQ6 z; let q7 := montQ7 z
    let L (j : Nat) (hj : j < 9 := by decide) := (edL29 ⟨j, hj⟩).toNat
    q0.2.toNat < 2 ^ 29 ∧ q1.2.toNat < 2 ^ 29 ∧ q2.2.toNat < 2 ^ 29 ∧ q3.2.toNat < 2 ^ 29 ∧
    q4.2.toNat < 2 ^ 29 ∧ q5.2.toNat < 2 ^ 29 ∧ q6.2.toNat < 2 ^ 29 ∧ q7.2.toNat < 2 ^ 29 ∧
    q7.1.toNat * 2 ^ 493 +
      (0 + q0.2.toNat * 2 ^ 261 + q1.2.toNat * 2 ^ 290 + q2.2.toNat * 2 ^ 319 +
       q3.2.toNat * 2 ^ 348 + q4.2.toNat * 2 ^ 377 + q5.2.toNat * 2 ^ 406 +
       q6.2.toNat * 2 ^ 435 + q7.2.toNat * 2 ^ 464) =
      A8 +
      ((z (f17 9)).toNat + (p1.2.toNat * L 8 + (p5.2.toNat * L 4 + (p6.2.toNat * L 3 +
        (p7.2.toNat * L 2 + p8.2.toNat * L 1))))) * 2 ^ 261 +
      ((z (f17 10)).toNat + (p2.2.toNat * L 8 + (p6.2.toNat * L 4 +
        (p7.2.toNat * L 3 + p8.2.toNat * L 2)))) * 2 ^ 290 +
      ((z (f17 11)).toNat + (p3.2.toNat * L 8 +
        (p7.2.toNat * L 4 + p8.2.toNat * L 3))) * 2 ^ 319 +
      ((z (f17 12)).toNat + (p4.2.toNat * L 8 + p8.2.toNat * L 4)) * 2 ^ 348 +
      ((z (f17 13)).toNat + p5.2.toNat * L 8) * 2 ^ 377 +
      ((z (f17 14)).toNat + p6.2.toNat * L 8) * 2 ^ 406 +
      ((z (f17 15)).toNat + p7.2.toNat * L 8) * 2 ^ 435 +
      ((z (f17 16)).toNat + p8.2.toNat * L 8) * 2 ^ 464 := by
  intro p1 p2 p3 p4 p5 p6 p7 p8 q0 q1 q2 q3 q4 q5 q6 q7 L
  obtain ⟨a9a, b9a⟩ := mont_addCZ p8.1 (z (f17 9)) c8Lt (hZ (f17 9))
  obtain ⟨a9b, b9b⟩ := mont_addM b9a n1Lt (i := f9 8) (by decide)
  obtain ⟨a9c, b9c⟩ := mont_addM b9b n5Lt (i := f9 4) (by decide)
  obtain ⟨a9d, b9d⟩ := mont_addM b9c n6Lt (i := f9 3) (by decide)
  obtain ⟨a9e, b9e⟩ := mont_addM b9d n7Lt (i := f9 2) (by decide)
  obtain ⟨a9f, b9f⟩ := mont_addM b9e n8Lt (i := f9 1) (by decide)
  obtain ⟨r0Lt, e9, c9Lt⟩ := mont_p2_eq (q := q0) rfl (Nat.lt_of_lt_of_le b9f (by decide))
  obtain ⟨a10a, b10a⟩ := mont_addCZ q0.1 (z (f17 10)) c9Lt (hZ (f17 10))
  obtain ⟨a10b, b10b⟩ := mont_addM b10a n2Lt (i := f9 8) (by decide)
  obtain ⟨a10c, b10c⟩ := mont_addM b10b n6Lt (i := f9 4) (by decide)
  obtain ⟨a10d, b10d⟩ := mont_addM b10c n7Lt (i := f9 3) (by decide)
  obtain ⟨a10e, b10e⟩ := mont_addM b10d n8Lt (i := f9 2) (by decide)
  obtain ⟨r1Lt, e10, c10Lt⟩ := mont_p2_eq (q := q1) rfl (Nat.lt_of_lt_of_le b10e (by decide))
  obtain ⟨a11a, b11a⟩ := mont_addCZ q1.1 (z (f17 11)) c10Lt (hZ (f17 11))
  obtain ⟨a11b, b11b⟩ := mont_addM b11a n3Lt (i := f9 8) (by decide)
  obtain ⟨a11c, b11c⟩ := mont_addM b11b n7Lt (i := f9 4) (by decide)
  obtain ⟨a11d, b11d⟩ := mont_addM b11c n8Lt (i := f9 3) (by decide)
  obtain ⟨r2Lt, e11, c11Lt⟩ := mont_p2_eq (q := q2) rfl (Nat.lt_of_lt_of_le b11d (by decide))
  obtain ⟨a12a, b12a⟩ := mont_addCZ q2.1 (z (f17 12)) c11Lt (hZ (f17 12))
  obtain ⟨a12b, b12b⟩ := mont_addM b12a n4Lt (i := f9 8) (by decide)
  obtain ⟨a12c, b12c⟩ := mont_addM b12b n8Lt (i := f9 4) (by decide)
  obtain ⟨r3Lt, e12, c12Lt⟩ := mont_p2_eq (q := q3) rfl (Nat.lt_of_lt_of_le b12c (by decide))
  obtain ⟨a13a, b13a⟩ := mont_addCZ q3.1 (z (f17 13)) c12Lt (hZ (f17 13))
  obtain ⟨a13b, b13b⟩ := mont_addM b13a n5Lt (i := f9 8) (by decide)
  obtain ⟨r4Lt, e13, c13Lt⟩ := mont_p2_eq (q := q4) rfl (Nat.lt_of_lt_of_le b13b (by decide))
  obtain ⟨a14a, b14a⟩ := mont_addCZ q4.1 (z (f17 14)) c13Lt (hZ (f17 14))
  obtain ⟨a14b, b14b⟩ := mont_addM b14a n6Lt (i := f9 8) (by decide)
  obtain ⟨r5Lt, e14, c14Lt⟩ := mont_p2_eq (q := q5) rfl (Nat.lt_of_lt_of_le b14b (by decide))
  obtain ⟨a15a, b15a⟩ := mont_addCZ q5.1 (z (f17 15)) c14Lt (hZ (f17 15))
  obtain ⟨a15b, b15b⟩ := mont_addM b15a n7Lt (i := f9 8) (by decide)
  obtain ⟨r6Lt, e15, c15Lt⟩ := mont_p2_eq (q := q6) rfl (Nat.lt_of_lt_of_le b15b (by decide))
  obtain ⟨a16a, b16a⟩ := mont_addCZ q6.1 (z (f17 16)) c15Lt (hZ (f17 16))
  obtain ⟨a16b, b16b⟩ := mont_addM b16a n8Lt (i := f9 8) (by decide)
  obtain ⟨r7Lt, e16, _⟩ := mont_p2_eq (q := q7) rfl (Nat.lt_of_lt_of_le b16b (by decide))
  rw [a9f, a9e, a9d, a9c, a9b, a9a] at e9; rw [a10e, a10d, a10c, a10b, a10a] at e10
  rw [a11d, a11c, a11b, a11a] at e11; rw [a12c, a12b, a12a] at e12
  rw [a13b, a13a] at e13; rw [a14b, a14a] at e14; rw [a15b, a15a] at e15; rw [a16b, a16a] at e16
  have t8' := (Nat.add_zero (p8.1.toNat * 2 ^ 261)).trans t8
  have t9 := mont_step2 (c := 290) rfl t8' (by simpa only [Nat.add_assoc] using e9)
  have t10 := mont_step2 (c := 319) rfl t9 (by simpa only [Nat.add_assoc] using e10)
  have t11 := mont_step2 (c := 348) rfl t10 (by simpa only [Nat.add_assoc] using e11)
  have t12 := mont_step2 (c := 377) rfl t11 (by simpa only [Nat.add_assoc] using e12)
  have t13 := mont_step2 (c := 406) rfl t12 (by simpa only [Nat.add_assoc] using e13)
  have t14 := mont_step2 (c := 435) rfl t13 (by simpa only [Nat.add_assoc] using e14)
  have t15 := mont_step2 (c := 464) rfl t14 (by simpa only [Nat.add_assoc] using e15)
  have t16 := mont_step2 (c := 493) rfl t15 (by simpa only [Nat.add_assoc] using e16)
  exact ⟨r0Lt, r1Lt, r2Lt, r3Lt, r4Lt, r5Lt, r6Lt, r7Lt, t16⟩

private theorem mont_exact_gen (P : Nat → Nat) (hP0 : P 0 = 1)
    (hPM : ∀ i j, i < 9 → j < 9 → P i * P j = P (i + j))
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 : Nat)
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 L0 L1 L2 L3 L4 L8 : Nat) :
    z0 + n0 * L0 +
    (z1 + (n0 * L1 + n1 * L0)) * P 1 +
    (z2 + (n0 * L2 + (n1 * L1 + n2 * L0))) * P 2 +
    (z3 + (n0 * L3 + (n1 * L2 + (n2 * L1 + n3 * L0)))) * P 3 +
    (z4 + (n0 * L4 + (n1 * L3 + (n2 * L2 + (n3 * L1 + n4 * L0))))) * P 4 +
    (z5 + (n1 * L4 + (n2 * L3 + (n3 * L2 + (n4 * L1 + n5 * L0))))) * P 5 +
    (z6 + (n2 * L4 + (n3 * L3 + (n4 * L2 + (n5 * L1 + n6 * L0))))) * P 6 +
    (z7 + (n3 * L4 + (n4 * L3 + (n5 * L2 + (n6 * L1 + n7 * L0))))) * P 7 +
    (z8 + (n0 * L8 + (n4 * L4 + (n5 * L3 + (n6 * L2 + (n7 * L1 + n8 * L0)))))) * P 8 +
    (z9 + (n1 * L8 + (n5 * L4 + (n6 * L3 + (n7 * L2 + n8 * L1))))) * P 9 +
    (z10 + (n2 * L8 + (n6 * L4 + (n7 * L3 + n8 * L2)))) * P 10 +
    (z11 + (n3 * L8 + (n7 * L4 + n8 * L3))) * P 11 +
    (z12 + (n4 * L8 + n8 * L4)) * P 12 +
    (z13 + n5 * L8) * P 13 +
    (z14 + n6 * L8) * P 14 +
    (z15 + n7 * L8) * P 15 +
    (z16 + n8 * L8) * P 16 =
    (z0 + z1 * P 1 + z2 * P 2 + z3 * P 3 + z4 * P 4 + z5 * P 5 +
     z6 * P 6 + z7 * P 7 + z8 * P 8 + z9 * P 9 + z10 * P 10 +
     z11 * P 11 + z12 * P 12 + z13 * P 13 + z14 * P 14 + z15 * P 15 +
     z16 * P 16) +
    (n0 + n1 * P 1 + n2 * P 2 + n3 * P 3 + n4 * P 4 +
     n5 * P 5 + n6 * P 6 + n7 * P 7 + n8 * P 8) *
    (L0 + L1 * P 1 + L2 * P 2 + L3 * P 3 + L4 * P 4 + L8 * P 8) := by
  let EL := L0 + L1 * P 1 + L2 * P 2 + L3 * P 3 + L4 * P 4 + L8 * P 8
  have hNEq :
      (n0 + n1 * P 1 + n2 * P 2 + n3 * P 3 + n4 * P 4 +
       n5 * P 5 + n6 * P 6 + n7 * P 7 + n8 * P 8) * EL =
      n0 * P 0 * EL + n1 * P 1 * EL + n2 * P 2 * EL + n3 * P 3 * EL + n4 * P 4 * EL +
      n5 * P 5 * EL + n6 * P 6 * EL + n7 * P 7 * EL + n8 * P 8 * EL := by
    simp only [hP0, Nat.mul_one, Nat.add_mul]
  change _ = _ + (n0 + n1 * P 1 + n2 * P 2 + n3 * P 3 + n4 * P 4 +
    n5 * P 5 + n6 * P 6 + n7 * P 7 + n8 * P 8) * EL
  rw [hNEq]
  dsimp only [EL]
  rw [mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n0 0 (by decide),
      mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n1 1 (by decide),
      mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n2 2 (by decide),
      mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n3 3 (by decide),
      mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n4 4 (by decide),
      mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n5 5 (by decide),
      mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n6 6 (by decide),
      mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n7 7 (by decide),
      mont_nrow_P P hPM L0 L1 L2 L3 L4 L8 n8 8 (by decide)]
  simp only [hP0, Nat.mul_one, Nat.add_mul]
  let zAt (k : Nat) : Nat := match k with
    | 0 => z0 | 1 => z1 * P 1 | 2 => z2 * P 2 | 3 => z3 * P 3 | 4 => z4 * P 4
    | 5 => z5 * P 5 | 6 => z6 * P 6 | 7 => z7 * P 7 | 8 => z8 * P 8
    | 9 => z9 * P 9 | 10 => z10 * P 10 | 11 => z11 * P 11 | 12 => z12 * P 12
    | 13 => z13 * P 13 | 14 => z14 * P 14 | 15 => z15 * P 15 | _ => z16 * P 16
  let nAt (i : Nat) : Nat := match i with
    | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | 7 => n7 | _ => n8
  let lAt (j : Nat) : Nat := match j with
    | 0 => L0 | 1 => L1 | 2 => L2 | 3 => L3 | 4 => L4 | _ => L8
  exact mont_regroup_17 zAt
    (fun i j => if i + j == 0 then nAt i * lAt j else nAt i * lAt j * P (i + j))

/-- **Pure Algebraic Montgomery Reduction Soundness (`dalekScalarMontReduceSpec_sound`):**
For ALL `z : Fin 17 → BitVec 64` with `∀ k, (z k).toNat < 9 * 2 ^ 58` whose radix-`2^29` integer
value `scalarMul17Val z < edL * 2 ^ 261`, proves `scalar29Val r < 2 * edL`,
`∀ i, (r i).toNat < 2 ^ 29`, and `(2 ^ 261 * scalar29Val r) % edL = scalarMul17Val z % edL`! -/
theorem dalekScalarMontReduceSpec_sound (z : Fin 17 → BitVec 64)
    (hZ : ∀ k : Fin 17, (z k).toNat < 9 * 2 ^ 58)
    (hZVal : scalarMul17Val z < edL * 2 ^ 261) :
    let r := dalekScalarMontReduceSpec z
    (∀ i : Fin 9, (r i).toNat < 2 ^ 29) ∧
    scalar29Val r < 2 * edL ∧
    (2 ^ 261 * scalar29Val r) % edL = scalarMul17Val z % edL := by
  intro r
  let p0 := montP0 z; let p1 := montP1 z; let p2 := montP2 z; let p3 := montP3 z
  let p4 := montP4 z; let p5 := montP5 z; let p6 := montP6 z; let p7 := montP7 z
  let p8 := montP8 z
  let q0 := montQ0 z; let q1 := montQ1 z; let q2 := montQ2 z; let q3 := montQ3 z
  let q4 := montQ4 z; let q5 := montQ5 z; let q6 := montQ6 z; let q7 := montQ7 z
  obtain ⟨n0Lt, n1Lt, n2Lt, n3Lt, n4Lt, n5Lt, n6Lt, n7Lt, n8Lt, c8Lt, t8⟩ :=
    mont_reduce_part1_eqs z hZ
  obtain ⟨r0Lt, r1Lt, r2Lt, r3Lt, r4Lt, r5Lt, r6Lt, r7Lt, t16⟩ :=
    mont_reduce_part2_eqs z _ hZ n1Lt n2Lt n3Lt n4Lt n5Lt n6Lt n7Lt n8Lt c8Lt t8
  let nVec : Fin 9 → BitVec 32 := fun i => match i.val with
    | 0 => p0.2 | 1 => p1.2 | 2 => p2.2 | 3 => p3.2 | 4 => p4.2
    | 5 => p5.2 | 6 => p6.2 | 7 => p7.2 | _ => p8.2
  have hNLt : scalar29Val nVec < 2 ^ 261 := scalar29Val_lt_261_p1 nVec (fun ⟨i, hi⟩ =>
    match i, hi with
    | 0, _ => n0Lt | 1, _ => n1Lt | 2, _ => n2Lt | 3, _ => n3Lt | 4, _ => n4Lt
    | 5, _ => n5Lt | 6, _ => n6Lt | 7, _ => n7Lt | 8, _ => n8Lt
    | _ + 9, h => absurd h (by omega))
  let Rsum := q0.2.toNat + q1.2.toNat * 2 ^ 29 + q2.2.toNat * 2 ^ 58 + q3.2.toNat * 2 ^ 87 +
    q4.2.toNat * 2 ^ 116 + q5.2.toNat * 2 ^ 145 + q6.2.toNat * 2 ^ 174 + q7.2.toNat * 2 ^ 203 +
    q7.1.toNat * 2 ^ 232
  have hLhsEq := mont_lhs_eq q0.2.toNat q1.2.toNat q2.2.toNat q3.2.toNat q4.2.toNat
    q5.2.toNat q6.2.toNat q7.2.toNat q7.1.toNat
  have hExact : 2 ^ 261 * Rsum = scalarMul17Val z + scalar29Val nVec * edL := by
    dsimp only [Rsum]; rw [← hLhsEq, t16]
    rw [edL_decomp_p1]; unfold scalarMul17Val scalar29Val; dsimp only [nVec]
    exact mont_exact_gen p2w rfl p2w_mul
      (z (f17 0)).toNat (z (f17 1)).toNat (z (f17 2)).toNat (z (f17 3)).toNat (z (f17 4)).toNat
      (z (f17 5)).toNat (z (f17 6)).toNat (z (f17 7)).toNat (z (f17 8)).toNat (z (f17 9)).toNat
      (z (f17 10)).toNat (z (f17 11)).toNat (z (f17 12)).toNat (z (f17 13)).toNat
      (z (f17 14)).toNat (z (f17 15)).toNat (z (f17 16)).toNat
      p0.2.toNat p1.2.toNat p2.2.toNat p3.2.toNat p4.2.toNat p5.2.toNat p6.2.toNat p7.2.toNat
      p8.2.toNat (edL29 (f9 0)).toNat (edL29 (f9 1)).toNat (edL29 (f9 2)).toNat
      (edL29 (f9 3)).toNat (edL29 (f9 4)).toNat (edL29 (f9 8)).toNat
  have hRsumLt : Rsum < 2 * edL := by
    have h1 : scalarMul17Val z + scalar29Val nVec * edL < 2 * edL * 2 ^ 261 := by
      have hN2 : scalar29Val nVec * edL < 2 ^ 261 * edL :=
        Nat.mul_lt_mul_of_pos_right hNLt (by decide)
      have h2 : 2 * edL * 2 ^ 261 = edL * 2 ^ 261 + 2 ^ 261 * edL := by
        rw [Nat.mul_comm (2 ^ 261) edL, Nat.two_mul, Nat.add_mul]
      rw [h2]; exact Nat.add_lt_add hZVal hN2
    rw [← hExact, Nat.mul_comm (2 ^ 261) Rsum] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have hQ7Lt : q7.1.toNat < 2 ^ 29 := by
    have h1 : q7.1.toNat * 2 ^ 232 ≤ Rsum := Nat.le_add_left _ _
    have h2 : 2 * edL < 2 ^ 29 * 2 ^ 232 := by decide
    have h3 : q7.1.toNat * 2 ^ 232 < 2 ^ 29 * 2 ^ 232 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt h1 hRsumLt) h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have hR8 : (r (f9 8)).toNat = q7.1.toNat := by
    change (s64Lo q7.1).toNat = q7.1.toNat
    rw [u64Lo_toNat_p1, Nat.mod_eq_of_lt (Nat.lt_trans hQ7Lt (by decide))]
  have hRVal : scalar29Val r = Rsum := by
    unfold scalar29Val; rw [hR8]; rfl
  refine ⟨fun ⟨iv, hiv⟩ => match iv, hiv with
    | 0, _ => r0Lt | 1, _ => r1Lt | 2, _ => r2Lt | 3, _ => r3Lt | 4, _ => r4Lt
    | 5, _ => r5Lt | 6, _ => r6Lt | 7, _ => r7Lt | 8, _ => hR8 ▸ hQ7Lt
    | _ + 9, h => absurd h (by omega),
    hRVal ▸ hRsumLt, ?_⟩
  rw [hRVal, hExact, Nat.add_mul_mod_self_right]

/-- **Pure Algebraic Soundness of `dalekScalarMontMulSpec` (`<= std3`, zero 255-bit `omega`):**
For ALL 9-limb inputs `a, b` with `∀ i, (a i).toNat < 2 ^ 29 ∧ (b i).toNat < 2 ^ 29` and
`scalar29Val a * scalar29Val b < edL * 2 ^ 261` (satisfied whenever `a, b < 2 ^ 256` or `< edL`):
- Every output limb fits strictly `< 2 ^ 29`,
- `scalar29Val (dalekScalarMontMulSpec a b) < edL` (strictly canonical!),
- `(2 ^ 261 * scalar29Val out) % edL = (scalar29Val a * scalar29Val b) % edL`. -/
theorem dalekScalarMontMulSpec_mod_L (a b : Fin 9 → BitVec 32)
    (hA : ∀ i : Fin 9, (a i).toNat < 2 ^ 29) (hB : ∀ i : Fin 9, (b i).toNat < 2 ^ 29)
    (hProd : scalar29Val a * scalar29Val b < edL * 2 ^ 261) :
    let out := dalekScalarMontMulSpec a b
    (∀ i : Fin 9, (out i).toNat < 2 ^ 29) ∧
    scalar29Val out < edL ∧
    (2 ^ 261 * scalar29Val out) % edL = (scalar29Val a * scalar29Val b) % edL := by
  intro out
  obtain ⟨hZ, hZVal⟩ := scalar_mulInternal_bounds_finish a b hA hB
  obtain ⟨hRLt, hR2L, hRMod⟩ :=
    dalekScalarMontReduceSpec_sound (dalekScalarMulInternal a b) hZ (hZVal.symm ▸ hProd)
  obtain ⟨hOutLt, hOutEq⟩ := dalekScalarSubLSpec_sound _ hRLt
  have hMod : scalar29Val out % edL =
      scalar29Val (dalekScalarMontReduceSpec (dalekScalarMulInternal a b)) % edL := by
    dsimp only [out, dalekScalarMontMulSpec]; rw [hOutEq]; split
    · rfl
    · rename_i hge
      have hge' := Nat.le_of_not_lt hge
      have hsub : scalar29Val (dalekScalarMontReduceSpec (dalekScalarMulInternal a b)) =
          (scalar29Val (dalekScalarMontReduceSpec (dalekScalarMulInternal a b)) - edL) + edL :=
        (Nat.sub_add_cancel hge').symm
      conv => rhs; rw [hsub, Nat.add_mod_right]
  refine ⟨hOutLt, ?_, ?_⟩
  · dsimp only [out, dalekScalarMontMulSpec]; rw [hOutEq]; split
    · assumption
    · rename_i hge
      have h2L : 2 * edL = edL + edL := Nat.two_mul edL
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (h2L ▸ hR2L)
  · rw [Nat.mul_mod, hMod, ← Nat.mul_mod, hRMod, hZVal]

/-! ## 3. Phase 1 of `Scalar29::montgomery_mul` (`0x6000_e164..0x6000_e548`, 303 insns) -/

private noncomputable def tr_sp1_1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e164#32, 2, .ADDI .sp .sp (.int64 (-480))),
  (0x6000e166#32, 4, .SW .ra ⟨.sp, (.int64 476)⟩), (0x6000e16a#32, 4, .SW .s0 ⟨.sp, (.int64 472)⟩),
  (0x6000e16e#32, 4, .SW .s1 ⟨.sp, (.int64 468)⟩), (0x6000e172#32, 4, .SW .s2 ⟨.sp, (.int64 464)⟩),
  (0x6000e176#32, 4, .SW .s3 ⟨.sp, (.int64 460)⟩), (0x6000e17a#32, 4, .SW .s4 ⟨.sp, (.int64 456)⟩),
  (0x6000e17e#32, 4, .SW .s5 ⟨.sp, (.int64 452)⟩), (0x6000e182#32, 4, .SW .s6 ⟨.sp, (.int64 448)⟩),
  (0x6000e186#32, 4, .SW .s7 ⟨.sp, (.int64 444)⟩), (0x6000e18a#32, 4, .SW .s8 ⟨.sp, (.int64 440)⟩),
  (0x6000e18e#32, 4, .SW .s9 ⟨.sp, (.int64 436)⟩), (0x6000e192#32, 4, .SW .s10 ⟨.sp, (.int64 432)⟩),
  (0x6000e196#32, 4, .SW .s11 ⟨.sp, (.int64 428)⟩), (0x6000e19a#32, 2, .ADD .t1 .x0 .a1),
  (0x6000e19c#32, 4, .SW .a0 ⟨.sp, (.int64 352)⟩), (0x6000e1a0#32, 4, .LW .s11 ⟨.a2, (.int64 0)⟩),
  (0x6000e1a4#32, 4, .LW .t0 ⟨.a2, (.int64 4)⟩), (0x6000e1a8#32, 4, .LW .a7 ⟨.a2, (.int64 8)⟩),
  (0x6000e1ac#32, 4, .LW .t5 ⟨.a2, (.int64 12)⟩), (0x6000e1b0#32, 4, .LW .a6 ⟨.a1, (.int64 0)⟩),
  (0x6000e1b4#32, 4, .LW .s3 ⟨.a1, (.int64 4)⟩), (0x6000e1b8#32, 2, .LW .a3 ⟨.a1, (.int64 8)⟩),
  (0x6000e1ba#32, 4, .LW .t3 ⟨.a1, (.int64 12)⟩), (0x6000e1be#32, 2, .LW .a4 ⟨.a2, (.int64 16)⟩),
  (0x6000e1c0#32, 4, .LW .s10 ⟨.a2, (.int64 20)⟩), (0x6000e1c4#32, 2, .LW .s1 ⟨.a2, (.int64 24)⟩),
  (0x6000e1c6#32, 2, .LW .a5 ⟨.a2, (.int64 28)⟩), (0x6000e1c8#32, 4, .LW .s8 ⟨.a1, (.int64 16)⟩),
  (0x6000e1cc#32, 4, .LW .s2 ⟨.a1, (.int64 20)⟩), (0x6000e1d0#32, 2, .LW .a0 ⟨.a1, (.int64 24)⟩),
  (0x6000e1d2#32, 4, .LW .t6 ⟨.a1, (.int64 28)⟩), (0x6000e1d6#32, 4, .MULHU .t4 .t0 .a6),
  (0x6000e1da#32, 4, .MULHU .s0 .s3 .s11), (0x6000e1de#32, 4, .MULHU .t2 .a7 .a6),
  (0x6000e1e2#32, 4, .MULHU .a1 .s3 .t0), (0x6000e1e6#32, 4, .MULHU .s4 .a7 .s3),
  (0x6000e1ea#32, 4, .MULHU .s5 .a3 .t0), (0x6000e1ee#32, 4, .MULHU .s6 .t5 .s3),
  (0x6000e1f2#32, 4, .MULHU .s7 .a3 .a7), (0x6000e1f6#32, 4, .MULHU .s9 .t5 .a3),
  (0x6000e1fa#32, 2, .ADD .t4 .t4 .s0), (0x6000e1fc#32, 4, .SW .t4 ⟨.sp, (.int64 376)⟩),
  (0x6000e200#32, 4, .MULHU .s0 .t3 .a7), (0x6000e204#32, 2, .ADD .a1 .a1 .t2),
  (0x6000e206#32, 2, .SW .a1 ⟨.sp, (.int64 20)⟩), (0x6000e208#32, 4, .MULHU .t2 .a4 .a3),
  (0x6000e20c#32, 2, .ADD .s4 .s4 .s5), (0x6000e20e#32, 2, .SW .s4 ⟨.sp, (.int64 16)⟩),
  (0x6000e210#32, 4, .MULHU .t4 .t3 .t5), (0x6000e214#32, 2, .ADD .s6 .s6 .s7),
  (0x6000e216#32, 2, .SW .s6 ⟨.sp, (.int64 12)⟩), (0x6000e218#32, 4, .MULHU .a1 .s1 .s2),
  (0x6000e21c#32, 2, .ADD .s0 .s0 .s9), (0x6000e21e#32, 2, .SW .s0 ⟨.sp, (.int64 8)⟩),
  (0x6000e220#32, 4, .MULHU .s0 .a0 .s10), (0x6000e224#32, 2, .ADD .a1 .a1 .s0),
  (0x6000e226#32, 4, .SW .a1 ⟨.sp, (.int64 380)⟩), (0x6000e22a#32, 4, .MULHU .s6 .a0 .s1),
  (0x6000e22e#32, 2, .ADD .t2 .t2 .t4), (0x6000e230#32, 2, .SW .t2 ⟨.sp, (.int64 4)⟩),
  (0x6000e232#32, 4, .MULHU .a1 .a5 .s2), (0x6000e236#32, 2, .ADD .s6 .s6 .a1),
  (0x6000e238#32, 4, .MULHU .a1 .a4 .t3), (0x6000e23c#32, 4, .MULHU .s0 .s8 .t5),
  (0x6000e240#32, 2, .ADD .a1 .a1 .s0), (0x6000e242#32, 4, .SW .a1 ⟨.sp, (.int64 372)⟩),
  (0x6000e246#32, 2, .LW .a1 ⟨.a2, (.int64 32)⟩), (0x6000e248#32, 4, .MULHU .s5 .a5 .a0),
  (0x6000e24c#32, 4, .MULHU .a2 .t6 .s1), (0x6000e250#32, 2, .ADD .s5 .s5 .a2),
  (0x6000e252#32, 4, .LW .ra ⟨.t1, (.int64 32)⟩), (0x6000e256#32, 4, .MULHU .s4 .a1 .a0),
  (0x6000e25a#32, 4, .MULHU .a2 .t6 .a5), (0x6000e25e#32, 2, .ADD .s4 .s4 .a2),
  (0x6000e260#32, 4, .MULHU .a2 .a1 .t6)
] -- 76 insns

private noncomputable def tr_sp1_2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e264#32, 4, .MULHU .s0 .ra .a5), (0x6000e268#32, 2, .ADD .a2 .a2 .s0),
  (0x6000e26a#32, 2, .SW .a2 ⟨.sp, (.int64 180)⟩), (0x6000e26c#32, 4, .MUL .a2 .s11 .a6),
  (0x6000e270#32, 2, .SW .a2 ⟨.sp, (.int64 240)⟩), (0x6000e272#32, 4, .MULHU .a2 .s11 .a6),
  (0x6000e276#32, 4, .SW .a2 ⟨.sp, (.int64 300)⟩), (0x6000e27a#32, 4, .MUL .a2 .t0 .a6),
  (0x6000e27e#32, 2, .SW .a2 ⟨.sp, (.int64 140)⟩), (0x6000e280#32, 4, .MUL .a2 .a7 .a6),
  (0x6000e284#32, 4, .SW .a2 ⟨.sp, (.int64 356)⟩), (0x6000e288#32, 4, .MULHU .s9 .t5 .a6),
  (0x6000e28c#32, 4, .MUL .a2 .t5 .a6), (0x6000e290#32, 2, .SW .a2 ⟨.sp, (.int64 188)⟩),
  (0x6000e292#32, 4, .MUL .a2 .a4 .a6), (0x6000e296#32, 4, .SW .a2 ⟨.sp, (.int64 368)⟩),
  (0x6000e29a#32, 4, .MULHU .a2 .a4 .a6), (0x6000e29e#32, 4, .SW .a2 ⟨.sp, (.int64 364)⟩),
  (0x6000e2a2#32, 2, .ADD .a6 .a6 .s2), (0x6000e2a4#32, 4, .MUL .a2 .s10 .s2),
  (0x6000e2a8#32, 2, .SW .a2 ⟨.sp, (.int64 176)⟩), (0x6000e2aa#32, 4, .MULHU .a2 .s10 .s2),
  (0x6000e2ae#32, 2, .SW .a2 ⟨.sp, (.int64 244)⟩), (0x6000e2b0#32, 4, .MUL .a2 .s1 .s2),
  (0x6000e2b4#32, 2, .SW .a2 ⟨.sp, (.int64 132)⟩), (0x6000e2b6#32, 4, .MUL .a2 .a5 .s2),
  (0x6000e2ba#32, 4, .SW .a2 ⟨.sp, (.int64 360)⟩), (0x6000e2be#32, 4, .MULHU .s0 .a1 .s2),
  (0x6000e2c2#32, 4, .MUL .a2 .a1 .s2), (0x6000e2c6#32, 2, .SW .a2 ⟨.sp, (.int64 184)⟩),
  (0x6000e2c8#32, 4, .MUL .a2 .s3 .s11), (0x6000e2cc#32, 2, .SW .a2 ⟨.sp, (.int64 92)⟩),
  (0x6000e2ce#32, 4, .MULHU .t4 .a3 .s11), (0x6000e2d2#32, 4, .MUL .a2 .a3 .s11),
  (0x6000e2d6#32, 2, .SW .a2 ⟨.sp, (.int64 168)⟩), (0x6000e2d8#32, 4, .MUL .a2 .t3 .s11),
  (0x6000e2dc#32, 4, .SW .a2 ⟨.sp, (.int64 264)⟩), (0x6000e2e0#32, 4, .MULHU .a2 .t3 .s11),
  (0x6000e2e4#32, 2, .SW .a2 ⟨.sp, (.int64 216)⟩), (0x6000e2e6#32, 4, .MUL .a2 .s8 .s11),
  (0x6000e2ea#32, 4, .SW .a2 ⟨.sp, (.int64 304)⟩), (0x6000e2ee#32, 4, .MULHU .a2 .s8 .s11),
  (0x6000e2f2#32, 2, .SW .a2 ⟨.sp, (.int64 220)⟩), (0x6000e2f4#32, 4, .ADD .s7 .s10 .s11),
  (0x6000e2f8#32, 4, .MUL .a2 .a0 .s10), (0x6000e2fc#32, 2, .SW .a2 ⟨.sp, (.int64 112)⟩),
  (0x6000e2fe#32, 4, .MULHU .t1 .t6 .s10), (0x6000e302#32, 4, .MUL .a2 .t6 .s10),
  (0x6000e306#32, 2, .SW .a2 ⟨.sp, (.int64 128)⟩), (0x6000e308#32, 4, .MUL .a2 .ra .s10),
  (0x6000e30c#32, 2, .SW .a2 ⟨.sp, (.int64 252)⟩), (0x6000e30e#32, 4, .MULHU .a2 .ra .s10),
  (0x6000e312#32, 2, .SW .a2 ⟨.sp, (.int64 212)⟩), (0x6000e314#32, 4, .MUL .a2 .s3 .t0),
  (0x6000e318#32, 2, .SW .a2 ⟨.sp, (.int64 64)⟩), (0x6000e31a#32, 4, .MUL .a2 .a7 .s3),
  (0x6000e31e#32, 2, .SW .a2 ⟨.sp, (.int64 68)⟩), (0x6000e320#32, 4, .MUL .a2 .t5 .s3),
  (0x6000e324#32, 2, .SW .a2 ⟨.sp, (.int64 72)⟩), (0x6000e326#32, 4, .MULHU .s11 .a4 .s3),
  (0x6000e32a#32, 4, .MUL .a2 .a4 .s3), (0x6000e32e#32, 2, .SW .a2 ⟨.sp, (.int64 156)⟩),
  (0x6000e330#32, 4, .ADD .t2 .a0 .s3), (0x6000e334#32, 4, .MUL .a2 .a0 .s1),
  (0x6000e338#32, 2, .SW .a2 ⟨.sp, (.int64 104)⟩), (0x6000e33a#32, 4, .MUL .a2 .a5 .a0),
  (0x6000e33e#32, 2, .SW .a2 ⟨.sp, (.int64 120)⟩), (0x6000e340#32, 4, .MUL .a0 .a1 .a0),
  (0x6000e344#32, 2, .SW .a0 ⟨.sp, (.int64 124)⟩), (0x6000e346#32, 4, .MUL .s2 .a3 .t0),
  (0x6000e34a#32, 4, .MULHU .s10 .t3 .t0), (0x6000e34e#32, 4, .MUL .a0 .t3 .t0),
  (0x6000e352#32, 2, .SW .a0 ⟨.sp, (.int64 144)⟩), (0x6000e354#32, 4, .MUL .a0 .s8 .t0),
  (0x6000e358#32, 2, .SW .a0 ⟨.sp, (.int64 152)⟩), (0x6000e35a#32, 4, .MULHU .a0 .s8 .t0)
] -- 76 insns

private noncomputable def tr_sp1_3 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e35e#32, 2, .SW .a0 ⟨.sp, (.int64 192)⟩), (0x6000e360#32, 2, .ADD .t0 .t0 .s1),
  (0x6000e362#32, 4, .MUL .a0 .t6 .s1), (0x6000e366#32, 2, .SW .a0 ⟨.sp, (.int64 108)⟩),
  (0x6000e368#32, 4, .MULHU .a2 .ra .s1), (0x6000e36c#32, 4, .MUL .a0 .ra .s1),
  (0x6000e370#32, 2, .SW .a0 ⟨.sp, (.int64 160)⟩), (0x6000e372#32, 4, .MUL .a0 .a3 .a7),
  (0x6000e376#32, 2, .SW .a0 ⟨.sp, (.int64 40)⟩), (0x6000e378#32, 4, .MUL .a0 .t5 .a3),
  (0x6000e37c#32, 2, .SW .a0 ⟨.sp, (.int64 48)⟩), (0x6000e37e#32, 4, .MUL .s3 .a4 .a3),
  (0x6000e382#32, 2, .ADD .a3 .a3 .t6), (0x6000e384#32, 4, .MUL .a0 .t6 .a5),
  (0x6000e388#32, 2, .SW .a0 ⟨.sp, (.int64 96)⟩), (0x6000e38a#32, 4, .MUL .a0 .a1 .t6),
  (0x6000e38e#32, 2, .SW .a0 ⟨.sp, (.int64 100)⟩), (0x6000e390#32, 4, .MUL .t6 .t3 .a7),
  (0x6000e394#32, 4, .MULHU .s1 .s8 .a7), (0x6000e398#32, 4, .MUL .a0 .s8 .a7),
  (0x6000e39c#32, 2, .SW .a0 ⟨.sp, (.int64 52)⟩), (0x6000e39e#32, 2, .ADD .a7 .a7 .a5),
  (0x6000e3a0#32, 4, .MUL .a0 .ra .a5), (0x6000e3a4#32, 2, .SW .a0 ⟨.sp, (.int64 88)⟩),
  (0x6000e3a6#32, 4, .MUL .a0 .t3 .t5), (0x6000e3aa#32, 2, .SW .a0 ⟨.sp, (.int64 36)⟩),
  (0x6000e3ac#32, 4, .MUL .a0 .a4 .t3), (0x6000e3b0#32, 2, .SW .a0 ⟨.sp, (.int64 56)⟩),
  (0x6000e3b2#32, 4, .ADD .a0 .ra .t3), (0x6000e3b6#32, 4, .MULHU .a5 .ra .a1),
  (0x6000e3ba#32, 4, .SW .a5 ⟨.sp, (.int64 384)⟩), (0x6000e3be#32, 4, .MUL .a5 .ra .a1),
  (0x6000e3c2#32, 4, .SW .a5 ⟨.sp, (.int64 388)⟩), (0x6000e3c6#32, 2, .ADD .a1 .a1 .t5),
  (0x6000e3c8#32, 4, .MUL .t3 .s8 .t5), (0x6000e3cc#32, 4, .MUL .a5 .s7 .a6),
  (0x6000e3d0#32, 4, .SW .a5 ⟨.sp, (.int64 320)⟩), (0x6000e3d4#32, 4, .MULHU .a5 .s7 .a6),
  (0x6000e3d8#32, 4, .SW .a5 ⟨.sp, (.int64 292)⟩), (0x6000e3dc#32, 4, .MULHU .a5 .t0 .a6),
  (0x6000e3e0#32, 2, .SW .a5 ⟨.sp, (.int64 60)⟩), (0x6000e3e2#32, 4, .MUL .t5 .t0 .a6),
  (0x6000e3e6#32, 2, .SW .t5 ⟨.sp, (.int64 0)⟩), (0x6000e3e8#32, 4, .MULHU .a5 .a7 .a6),
  (0x6000e3ec#32, 2, .SW .a5 ⟨.sp, (.int64 228)⟩), (0x6000e3ee#32, 4, .MUL .a5 .a7 .a6),
  (0x6000e3f2#32, 2, .SW .a5 ⟨.sp, (.int64 224)⟩), (0x6000e3f4#32, 4, .MUL .a5 .a1 .a6),
  (0x6000e3f8#32, 4, .SW .a5 ⟨.sp, (.int64 324)⟩), (0x6000e3fc#32, 4, .MULHU .a5 .a1 .a6),
  (0x6000e400#32, 4, .SW .a5 ⟨.sp, (.int64 312)⟩), (0x6000e404#32, 4, .MUL .a5 .a6 .a4),
  (0x6000e408#32, 2, .SW .a5 ⟨.sp, (.int64 116)⟩), (0x6000e40a#32, 4, .MULHU .ra .a6 .a4),
  (0x6000e40e#32, 4, .MULHU .a5 .t2 .s7), (0x6000e412#32, 2, .SW .a5 ⟨.sp, (.int64 148)⟩),
  (0x6000e414#32, 4, .MUL .a5 .t2 .s7), (0x6000e418#32, 2, .SW .a5 ⟨.sp, (.int64 200)⟩),
  (0x6000e41a#32, 4, .MUL .a5 .a3 .s7), (0x6000e41e#32, 4, .SW .a5 ⟨.sp, (.int64 260)⟩),
  (0x6000e422#32, 4, .MULHU .a5 .a3 .s7), (0x6000e426#32, 2, .SW .a5 ⟨.sp, (.int64 204)⟩),
  (0x6000e428#32, 4, .MUL .a5 .a0 .s7), (0x6000e42c#32, 4, .SW .a5 ⟨.sp, (.int64 316)⟩),
  (0x6000e430#32, 4, .MULHU .a5 .a0 .s7), (0x6000e434#32, 4, .SW .a5 ⟨.sp, (.int64 308)⟩),
  (0x6000e438#32, 4, .MUL .a5 .s7 .s8), (0x6000e43c#32, 2, .SW .a5 ⟨.sp, (.int64 84)⟩),
  (0x6000e43e#32, 4, .MULHU .s7 .s7 .s8), (0x6000e442#32, 4, .MUL .a5 .t2 .t0),
  (0x6000e446#32, 2, .SW .a5 ⟨.sp, (.int64 76)⟩), (0x6000e448#32, 4, .MULHU .a5 .t2 .t0),
  (0x6000e44c#32, 2, .SW .a5 ⟨.sp, (.int64 80)⟩), (0x6000e44e#32, 4, .MUL .a5 .a7 .t2),
  (0x6000e452#32, 4, .SW .a5 ⟨.sp, (.int64 276)⟩), (0x6000e456#32, 4, .MULHU .a5 .a7 .t2)
] -- 76 insns

private noncomputable def tr_sp1_4 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e45a#32, 2, .SW .a5 ⟨.sp, (.int64 236)⟩), (0x6000e45c#32, 4, .MUL .a5 .a1 .t2),
  (0x6000e460#32, 4, .SW .a5 ⟨.sp, (.int64 344)⟩), (0x6000e464#32, 4, .MULHU .a5 .a1 .t2),
  (0x6000e468#32, 4, .SW .a5 ⟨.sp, (.int64 340)⟩), (0x6000e46c#32, 4, .MUL .a5 .t2 .a4),
  (0x6000e470#32, 4, .SW .a5 ⟨.sp, (.int64 280)⟩), (0x6000e474#32, 4, .MULHU .a5 .t2 .a4),
  (0x6000e478#32, 2, .SW .a5 ⟨.sp, (.int64 232)⟩), (0x6000e47a#32, 4, .MULHU .a5 .a3 .t0),
  (0x6000e47e#32, 4, .SW .a5 ⟨.sp, (.int64 272)⟩), (0x6000e482#32, 4, .MUL .a5 .a3 .t0),
  (0x6000e486#32, 4, .SW .a5 ⟨.sp, (.int64 296)⟩), (0x6000e48a#32, 4, .MUL .a5 .a0 .t0),
  (0x6000e48e#32, 4, .SW .a5 ⟨.sp, (.int64 348)⟩), (0x6000e492#32, 4, .MULHU .a5 .a0 .t0),
  (0x6000e496#32, 4, .SW .a5 ⟨.sp, (.int64 336)⟩), (0x6000e49a#32, 4, .MUL .a5 .t0 .s8),
  (0x6000e49e#32, 2, .SW .a5 ⟨.sp, (.int64 136)⟩), (0x6000e4a0#32, 4, .MULHU .a5 .t0 .s8),
  (0x6000e4a4#32, 2, .SW .a5 ⟨.sp, (.int64 172)⟩), (0x6000e4a6#32, 4, .MULHU .a5 .a3 .a7),
  (0x6000e4aa#32, 4, .SW .a5 ⟨.sp, (.int64 332)⟩), (0x6000e4ae#32, 4, .MUL .a5 .a3 .a7),
  (0x6000e4b2#32, 4, .SW .a5 ⟨.sp, (.int64 328)⟩), (0x6000e4b6#32, 4, .MUL .a5 .a1 .a3),
  (0x6000e4ba#32, 4, .SW .a5 ⟨.sp, (.int64 284)⟩), (0x6000e4be#32, 4, .MULHU .a5 .a1 .a3),
  (0x6000e4c2#32, 2, .SW .a5 ⟨.sp, (.int64 248)⟩), (0x6000e4c4#32, 4, .MUL .a5 .a3 .a4),
  (0x6000e4c8#32, 2, .SW .a5 ⟨.sp, (.int64 44)⟩), (0x6000e4ca#32, 4, .MULHU .a5 .a3 .a4),
  (0x6000e4ce#32, 4, .MUL .a3 .s8 .a4), (0x6000e4d2#32, 2, .SW .a3 ⟨.sp, (.int64 208)⟩),
  (0x6000e4d4#32, 4, .MULHU .a3 .s8 .a4), (0x6000e4d8#32, 2, .SW .a3 ⟨.sp, (.int64 164)⟩),
  (0x6000e4da#32, 4, .MUL .a3 .a0 .a4), (0x6000e4de#32, 2, .SW .a3 ⟨.sp, (.int64 28)⟩),
  (0x6000e4e0#32, 4, .MULHU .a4 .a0 .a4), (0x6000e4e4#32, 4, .MULHU .a3 .a0 .a7),
  (0x6000e4e8#32, 4, .SW .a3 ⟨.sp, (.int64 268)⟩), (0x6000e4ec#32, 4, .MUL .a3 .a0 .a7),
  (0x6000e4f0#32, 4, .SW .a3 ⟨.sp, (.int64 288)⟩), (0x6000e4f4#32, 4, .MUL .a3 .a0 .a1),
  (0x6000e4f8#32, 4, .SW .a3 ⟨.sp, (.int64 256)⟩), (0x6000e4fc#32, 4, .MULHU .a0 .a0 .a1),
  (0x6000e500#32, 2, .SW .a0 ⟨.sp, (.int64 196)⟩), (0x6000e502#32, 4, .MUL .a0 .a7 .s8),
  (0x6000e506#32, 2, .SW .a0 ⟨.sp, (.int64 32)⟩), (0x6000e508#32, 4, .MULHU .a3 .a7 .s8),
  (0x6000e50c#32, 4, .MUL .a0 .a1 .s8), (0x6000e510#32, 2, .SW .a0 ⟨.sp, (.int64 24)⟩),
  (0x6000e512#32, 4, .MULHU .a1 .a1 .s8), (0x6000e516#32, 2, .LW .s8 ⟨.sp, (.int64 20)⟩),
  (0x6000e518#32, 2, .ADD .s8 .s8 .t4), (0x6000e51a#32, 2, .LW .a0 ⟨.sp, (.int64 16)⟩),
  (0x6000e51c#32, 2, .ADD .s9 .s9 .a0), (0x6000e51e#32, 2, .LW .t4 ⟨.sp, (.int64 12)⟩),
  (0x6000e520#32, 2, .ADD .t4 .t4 .s10), (0x6000e522#32, 2, .LW .a0 ⟨.sp, (.int64 8)⟩),
  (0x6000e524#32, 2, .ADD .s11 .s11 .a0), (0x6000e526#32, 2, .LW .t2 ⟨.sp, (.int64 4)⟩),
  (0x6000e528#32, 2, .ADD .t2 .t2 .s1), (0x6000e52a#32, 2, .ADD .t1 .t1 .s6),
  (0x6000e52c#32, 4, .ADD .t0 .s5 .s0), (0x6000e530#32, 4, .ADD .a7 .s4 .a2),
  (0x6000e534#32, 2, .ADD .a1 .a1 .a4), (0x6000e536#32, 2, .SW .a1 ⟨.sp, (.int64 20)⟩),
  (0x6000e538#32, 2, .ADD .s7 .s7 .ra), (0x6000e53a#32, 2, .SW .s7 ⟨.sp, (.int64 16)⟩),
  (0x6000e53c#32, 2, .ADD .a3 .a3 .a5), (0x6000e53e#32, 2, .SW .a3 ⟨.sp, (.int64 12)⟩),
  (0x6000e540#32, 2, .LW .a0 ⟨.sp, (.int64 140)⟩), (0x6000e542#32, 2, .LW .a1 ⟨.sp, (.int64 92)⟩),
  (0x6000e544#32, 4, .ADD .s6 .a1 .a0)
] -- 75 insns

private theorem chk_sp1_1 : boot0CheckTrace tr_sp1_1 := by decide
private theorem chk_sp1_2 : boot0CheckTrace tr_sp1_2 := by decide
private theorem chk_sp1_3 : boot0CheckTrace tr_sp1_3 := by decide
private theorem chk_sp1_4 : boot0CheckTrace tr_sp1_4 := by decide

private noncomputable def runScalarP1_4 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_sp1_1 cs0 with
  | none => none
  | some cs1 =>
    match cryptoSymTraceV2 tr_sp1_2 cs1 with
    | none => none
    | some cs2 =>
      match cryptoSymTraceV2 tr_sp1_3 cs2 with
      | none => none
      | some cs3 => cryptoSymTraceV2 tr_sp1_4 cs3

private theorem runScalarP1_4_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runScalarP1_4 cs0).map summary = some exp) :
    ∃ (cs4 : CryptoSymStateV2) (st4 : MmioState 32),
      Boot0Steps env 303 st0 st4 ∧ st4.mmioLog = st0.mmioLog ∧
      cs4.Matches frame st4 ∧ summary cs4 = exp := by
  obtain ⟨cs4, hR, hEq⟩ := option_map_some_exists hRun
  unfold runScalarP1_4 at hR
  cases h1 : cryptoSymTraceV2 tr_sp1_1 cs0 with
  | none => rw [h1] at hR; cases hR
  | some cs1 =>
    rw [h1] at hR; dsimp only at hR
    cases h2 : cryptoSymTraceV2 tr_sp1_2 cs1 with
    | none => rw [h2] at hR; cases hR
    | some cs2 =>
      rw [h2] at hR; dsimp only at hR
      cases h3 : cryptoSymTraceV2 tr_sp1_3 cs2 with
      | none => rw [h3] at hR; cases hR
      | some cs3 =>
        rw [h3] at hR; dsimp only at hR
        obtain ⟨st1, hB1, hL1, hM1⟩ := cryptoSymTraceV2_sound env tr_sp1_1 chk_sp1_1 hMatch h1
        obtain ⟨st2, hB2, hL2, hM2⟩ := cryptoSymTraceV2_sound env tr_sp1_2 chk_sp1_2 hM1 h2
        obtain ⟨st3, hB3, hL3, hM3⟩ := cryptoSymTraceV2_sound env tr_sp1_3 chk_sp1_3 hM2 h3
        obtain ⟨st4, hB4, hL4, hM4⟩ := cryptoSymTraceV2_sound env tr_sp1_4 chk_sp1_4 hM3 hR
        exact ⟨cs4, st4, ((hB1.trans hB2).trans hB3).trans hB4,
          by rw [hL4, hL3, hL2, hL1], hM4, hEq⟩

private noncomputable def scalarRawPair65 (a b : Fin 9 → BitVec 32) (k : Fin 65) :
    BitVec 32 × BitVec 32 :=
  match k.val with
  |  0 => (b (f9 0), a (f9 0))
  |  1 => (b (f9 1), a (f9 0))
  |  2 => (b (f9 2), a (f9 0))
  |  3 => (b (f9 3), a (f9 0))
  |  4 => (b (f9 4), a (f9 0))
  |  5 => (a (f9 1), b (f9 0))
  |  6 => (a (f9 1), b (f9 1))
  |  7 => (b (f9 2), a (f9 1))
  |  8 => (b (f9 3), a (f9 1))
  |  9 => (b (f9 4), a (f9 1))
  | 10 => (a (f9 2), b (f9 0))
  | 11 => (a (f9 2), b (f9 1))
  | 12 => (a (f9 2), b (f9 2))
  | 13 => (b (f9 3), a (f9 2))
  | 14 => (b (f9 4), a (f9 2))
  | 15 => (a (f9 3), b (f9 0))
  | 16 => (a (f9 3), b (f9 1))
  | 17 => (a (f9 3), b (f9 2))
  | 18 => (a (f9 3), b (f9 3))
  | 19 => (b (f9 4), a (f9 3))
  | 20 => (a (f9 4), b (f9 0))
  | 21 => (a (f9 4), b (f9 1))
  | 22 => (a (f9 4), b (f9 2))
  | 23 => (a (f9 4), b (f9 3))
  | 24 => (a (f9 4), b (f9 4))
  | 25 => (b (f9 5), a (f9 5))
  | 26 => (b (f9 6), a (f9 5))
  | 27 => (b (f9 7), a (f9 5))
  | 28 => (b (f9 8), a (f9 5))
  | 29 => (a (f9 6), b (f9 5))
  | 30 => (a (f9 6), b (f9 6))
  | 31 => (b (f9 7), a (f9 6))
  | 32 => (b (f9 8), a (f9 6))
  | 33 => (a (f9 7), b (f9 5))
  | 34 => (a (f9 7), b (f9 6))
  | 35 => (a (f9 7), b (f9 7))
  | 36 => (b (f9 8), a (f9 7))
  | 37 => (a (f9 8), b (f9 5))
  | 38 => (a (f9 8), b (f9 6))
  | 39 => (a (f9 8), b (f9 7))
  | 40 => (a (f9 8), b (f9 8))
  | 41 => ((b (f9 5) + b (f9 0)), (a (f9 0) + a (f9 5)))
  | 42 => ((b (f9 1) + b (f9 6)), (a (f9 0) + a (f9 5)))
  | 43 => ((b (f9 2) + b (f9 7)), (a (f9 0) + a (f9 5)))
  | 44 => ((b (f9 8) + b (f9 3)), (a (f9 0) + a (f9 5)))
  | 45 => ((a (f9 0) + a (f9 5)), b (f9 4))
  | 46 => ((a (f9 6) + a (f9 1)), (b (f9 5) + b (f9 0)))
  | 47 => ((a (f9 6) + a (f9 1)), (b (f9 1) + b (f9 6)))
  | 48 => ((b (f9 2) + b (f9 7)), (a (f9 6) + a (f9 1)))
  | 49 => ((b (f9 8) + b (f9 3)), (a (f9 6) + a (f9 1)))
  | 50 => ((a (f9 6) + a (f9 1)), b (f9 4))
  | 51 => ((a (f9 2) + a (f9 7)), (b (f9 5) + b (f9 0)))
  | 52 => ((a (f9 2) + a (f9 7)), (b (f9 1) + b (f9 6)))
  | 53 => ((a (f9 2) + a (f9 7)), (b (f9 2) + b (f9 7)))
  | 54 => ((b (f9 8) + b (f9 3)), (a (f9 2) + a (f9 7)))
  | 55 => ((a (f9 2) + a (f9 7)), b (f9 4))
  | 56 => ((a (f9 8) + a (f9 3)), (b (f9 5) + b (f9 0)))
  | 57 => ((a (f9 8) + a (f9 3)), (b (f9 1) + b (f9 6)))
  | 58 => ((a (f9 8) + a (f9 3)), (b (f9 2) + b (f9 7)))
  | 59 => ((a (f9 8) + a (f9 3)), (b (f9 8) + b (f9 3)))
  | 60 => ((a (f9 8) + a (f9 3)), b (f9 4))
  | 61 => ((b (f9 5) + b (f9 0)), a (f9 4))
  | 62 => ((b (f9 1) + b (f9 6)), a (f9 4))
  | 63 => ((b (f9 2) + b (f9 7)), a (f9 4))
  | _  => ((b (f9 8) + b (f9 3)), a (f9 4))

private theorem scalarRawProd65_eq (a b : Fin 9 → BitVec 32) (k : Fin 65) :
    (scalarRawPair65 a b k).1.zeroExtend 64 * (scalarRawPair65 a b k).2.zeroExtend 64 =
      scalarKaratsubaProd65 a b k := by
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 5, _ | 6, _ | 10, _ | 11, _ | 12, _ | 15, _ | 16, _ | 17, _ | 18, _ | 20, _ | 21, _ | 22, _ |
    23, _ | 24, _ | 29, _ | 30, _ | 33, _ | 34, _ | 35, _ | 37, _ | 38, _ | 39, _ | 40, _ |
    45, _ | 52, _ | 53, _ | 55, _ =>
    rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 7, _ | 8, _ | 9, _ | 13, _ | 14, _ | 19, _ | 25, _ |
    26, _ | 27, _ | 28, _ | 31, _ | 32, _ | 36, _ | 42, _ | 43, _ | 62, _ | 63, _ =>
    exact BitVec.mul_comm _ _
  | 41, _ =>
    change ((b (f9 5) + b (f9 0))).zeroExtend 64 * ((a (f9 0) + a (f9 5))).zeroExtend 64 =
      ((a (f9 0) + a (f9 5))).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    exact BitVec.mul_comm _ _
  | 44, _ =>
    change ((b (f9 8) + b (f9 3))).zeroExtend 64 * ((a (f9 0) + a (f9 5))).zeroExtend 64 =
      ((a (f9 0) + a (f9 5))).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    exact BitVec.mul_comm _ _
  | 46, _ =>
    change ((a (f9 6) + a (f9 1))).zeroExtend 64 * ((b (f9 5) + b (f9 0))).zeroExtend 64 =
      ((a (f9 1) + a (f9 6))).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    conv => lhs; arg 2; arg 2; rw [BitVec.add_comm]
  | 47, _ =>
    change ((a (f9 6) + a (f9 1))).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64 =
      ((a (f9 1) + a (f9 6))).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
  | 48, _ =>
    change ((b (f9 2) + b (f9 7))).zeroExtend 64 * ((a (f9 6) + a (f9 1))).zeroExtend 64 =
      ((a (f9 1) + a (f9 6))).zeroExtend 64 * ((b (f9 2) + b (f9 7))).zeroExtend 64
    conv => lhs; arg 2; arg 2; rw [BitVec.add_comm]
    exact BitVec.mul_comm _ _
  | 49, _ =>
    change ((b (f9 8) + b (f9 3))).zeroExtend 64 * ((a (f9 6) + a (f9 1))).zeroExtend 64 =
      ((a (f9 1) + a (f9 6))).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    conv => lhs; arg 2; arg 2; rw [BitVec.add_comm]
    exact BitVec.mul_comm _ _
  | 50, _ =>
    change ((a (f9 6) + a (f9 1))).zeroExtend 64 * (b (f9 4)).zeroExtend 64 =
      ((a (f9 1) + a (f9 6))).zeroExtend 64 * (b (f9 4)).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
  | 51, _ =>
    change ((a (f9 2) + a (f9 7))).zeroExtend 64 * ((b (f9 5) + b (f9 0))).zeroExtend 64 =
      ((a (f9 2) + a (f9 7))).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
    conv => lhs; arg 2; arg 2; rw [BitVec.add_comm]
  | 54, _ =>
    change ((b (f9 8) + b (f9 3))).zeroExtend 64 * ((a (f9 2) + a (f9 7))).zeroExtend 64 =
      ((a (f9 2) + a (f9 7))).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    exact BitVec.mul_comm _ _
  | 56, _ =>
    change ((a (f9 8) + a (f9 3))).zeroExtend 64 * ((b (f9 5) + b (f9 0))).zeroExtend 64 =
      ((a (f9 3) + a (f9 8))).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    conv => lhs; arg 2; arg 2; rw [BitVec.add_comm]
  | 57, _ =>
    change ((a (f9 8) + a (f9 3))).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64 =
      ((a (f9 3) + a (f9 8))).zeroExtend 64 * ((b (f9 1) + b (f9 6))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
  | 58, _ =>
    change ((a (f9 8) + a (f9 3))).zeroExtend 64 * ((b (f9 2) + b (f9 7))).zeroExtend 64 =
      ((a (f9 3) + a (f9 8))).zeroExtend 64 * ((b (f9 2) + b (f9 7))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
  | 59, _ =>
    change ((a (f9 8) + a (f9 3))).zeroExtend 64 * ((b (f9 8) + b (f9 3))).zeroExtend 64 =
      ((a (f9 3) + a (f9 8))).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    conv => lhs; arg 2; arg 2; rw [BitVec.add_comm]
  | 60, _ =>
    change ((a (f9 8) + a (f9 3))).zeroExtend 64 * (b (f9 4)).zeroExtend 64 =
      ((a (f9 3) + a (f9 8))).zeroExtend 64 * (b (f9 4)).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
  | 61, _ =>
    change ((b (f9 5) + b (f9 0))).zeroExtend 64 * (a (f9 4)).zeroExtend 64 =
      (a (f9 4)).zeroExtend 64 * ((b (f9 0) + b (f9 5))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    exact BitVec.mul_comm _ _
  | 64, _ =>
    change ((b (f9 8) + b (f9 3))).zeroExtend 64 * (a (f9 4)).zeroExtend 64 =
      (a (f9 4)).zeroExtend 64 * ((b (f9 3) + b (f9 8))).zeroExtend 64
    conv => lhs; arg 1; arg 2; rw [BitVec.add_comm]
    exact BitVec.mul_comm _ _
  | _ + 65, h => exact absurd h (by omega)

private noncomputable def scalarRawLo65 (a b : Fin 9 → BitVec 32) (k : Fin 65) : BitVec 32 :=
  let p := scalarRawPair65 a b k; p.1 * p.2

private noncomputable def scalarRawHi65 (a b : Fin 9 → BitVec 32) (k : Fin 65) : BitVec 32 :=
  let p := scalarRawPair65 a b k; rvMulhu p.1 p.2

private theorem scalarRawLo65_eq (a b : Fin 9 → BitVec 32) :
    scalarRawLo65 a b = fun k => s64Lo (scalarKaratsubaProd65 a b k) := by
  funext k; dsimp only [scalarRawLo65, s64Lo]
  rw [← scalarRawProd65_eq a b k]; exact u32_mul_lo _ _

private theorem scalarRawHi65_eq (a b : Fin 9 → BitVec 32) :
    scalarRawHi65 a b = fun k => s64Hi (scalarKaratsubaProd65 a b k) := by
  funext k; dsimp only [scalarRawHi65, s64Hi]
  rw [← scalarRawProd65_eq a b k]; exact u32_mul_hi _ _

@[expose] def scalarTree303_0 (stackW : Nat → BitVec 32) (pOut : BitVec 32) (rf : RegFile 32)
    (lo : Fin 65 → BitVec 32) (hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf (lo (f65 42))) (.leaf (lo (f65 59))) (.leaf (stackW 128)) (.leaf (stackW 192)))
      (.node (.leaf (lo (f65 6))) (.leaf (lo (f65 41))) (.leaf (stackW 144)) (.leaf (stackW 208)))
      (.node (.leaf (lo (f65 33))) (.leaf (hi (f65 40))) (.leaf (stackW 160)) (.leaf (stackW 224)))
      (.node (.leaf (hi (f65 21))) (.leaf (rf.X22)) (.leaf (stackW 176)) (.leaf (stackW 240)))
    )
    (.node
      (.node (.leaf ((hi (f65 61) + hi (f65 45)))) (.leaf (hi (f65 52)))
        (.leaf (stackW 132)) (.leaf (stackW 196)))
      (.node (.leaf (hi (f65 47))) (.leaf (hi (f65 57))) (.leaf (stackW 148)) (.leaf (stackW 212)))
      (.node (.leaf (lo (f65 16))) (.leaf (stackW 100)) (.leaf (stackW 164)) (.leaf (stackW 228)))
      (.node (.leaf (lo (f65 24))) (.leaf (rf.X18)) (.leaf (stackW 180)) (.leaf (stackW 244)))
    )
    (.node
      (.node (.leaf (lo (f65 63))) (.leaf (lo (f65 58))) (.leaf (stackW 136)) (.leaf (stackW 200)))
      (.node (.leaf (lo (f65 35))) (.leaf (pOut)) (.leaf (stackW 152)) (.leaf (stackW 216)))
      (.node (.leaf (lo (f65 38))) (.leaf (stackW 104)) (.leaf (stackW 168)) (.leaf (stackW 232)))
      (.node (.leaf (lo (f65 43))) (.leaf (stackW 120)) (.leaf (stackW 184)) (.leaf (stackW 248)))
    )
    (.node
      (.node (.leaf (lo (f65 13))) (.leaf (lo (f65 20))) (.leaf (stackW 140)) (.leaf (stackW 204)))
      (.node (.leaf (lo (f65 29))) (.leaf (lo (f65 4))) (.leaf (stackW 156)) (.leaf (stackW 220)))
      (.node (.leaf (lo (f65 25))) (.leaf (rf.X26)) (.leaf (stackW 172)) (.leaf (stackW 236)))
      (.node (.leaf (lo (f65 0))) (.leaf (stackW 124)) (.leaf (stackW 188)) (.leaf (stackW 252)))
    )

@[expose] def scalarTree303_1 (stackW : Nat → BitVec 32) (rf : RegFile 32)
    (lo : Fin 65 → BitVec 32) (hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf ((hi (f65 14) + hi (f65 18)))) (.leaf (lo (f65 51)))
        (.leaf (stackW 129)) (.leaf (stackW 193)))
      (.node (.leaf (lo (f65 7))) (.leaf (lo (f65 44))) (.leaf (stackW 145)) (.leaf (stackW 209)))
      (.node (.leaf (lo (f65 26))) (.leaf (lo (f65 40))) (.leaf (stackW 161)) (.leaf (stackW 225)))
      (.node (.leaf (hi (f65 59))) (.leaf (rf.X21)) (.leaf (stackW 177)) (.leaf (stackW 241)))
    )
    (.node
      (.node (.leaf ((hi (f65 64) + hi (f65 60)))) (.leaf (lo (f65 48)))
        (.leaf (stackW 133)) (.leaf (stackW 197)))
      (.node (.leaf (lo (f65 61))) (.leaf (hi (f65 49))) (.leaf (stackW 149)) (.leaf (stackW 213)))
      (.node (.leaf (hi (f65 46))) (.leaf (stackW 101)) (.leaf (stackW 165)) (.leaf (stackW 229)))
      (.node (.leaf (hi (f65 37))) (.leaf (rf.X9)) (.leaf (stackW 181)) (.leaf (stackW 245)))
    )
    (.node
      (.node (.leaf (lo (f65 18))) (.leaf (hi (f65 41))) (.leaf (stackW 137)) (.leaf (stackW 201)))
      (.node (.leaf (lo (f65 36))) (.leaf (lo (f65 2))) (.leaf (stackW 153)) (.leaf (stackW 217)))
      (.node (.leaf (hi (f65 24))) (.leaf (stackW 105)) (.leaf (stackW 169)) (.leaf (stackW 233)))
      (.node (.leaf (hi (f65 43))) (.leaf (stackW 121)) (.leaf (stackW 185)) (.leaf (stackW 249)))
    )
    (.node
      (.node (.leaf (lo (f65 22))) (.leaf (hi (f65 56))) (.leaf (stackW 141)) (.leaf (stackW 205)))
      (.node (.leaf (lo (f65 45))) (.leaf ((hi (f65 19) + hi (f65 23))))
        (.leaf (stackW 157)) (.leaf (stackW 221)))
      (.node (.leaf ((hi (f65 36) + hi (f65 39)))) (.leaf (rf.X25))
        (.leaf (stackW 173)) (.leaf (stackW 237)))
      (.node (.leaf (hi (f65 25))) (.leaf (stackW 125)) (.leaf (stackW 189)) (.leaf (stackW 253)))
    )

@[expose] def scalarTree303_2 (stackW : Nat → BitVec 32) (rf : RegFile 32)
    (lo : Fin 65 → BitVec 32) (hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf ((hi (f65 17) + hi (f65 13)))) (.leaf (lo (f65 15)))
        (.leaf (stackW 130)) (.leaf (stackW 194)))
      (.node (.leaf (lo (f65 8))) (.leaf (lo (f65 53))) (.leaf (stackW 146)) (.leaf (stackW 210)))
      (.node (.leaf (lo (f65 62))) (.leaf (stackW 98)) (.leaf (stackW 162)) (.leaf (stackW 226)))
      (.node (.leaf (lo (f65 46))) (.leaf (rf.X20)) (.leaf (stackW 178)) (.leaf (stackW 242)))
    )
    (.node
      (.node (.leaf (lo (f65 64))) (.leaf (lo (f65 50))) (.leaf (stackW 134)) (.leaf (stackW 198)))
      (.node (.leaf (lo (f65 39))) (.leaf (lo (f65 49))) (.leaf (stackW 150)) (.leaf (stackW 214)))
      (.node (.leaf (lo (f65 21))) (.leaf (stackW 102)) (.leaf (stackW 166)) (.leaf (stackW 230)))
      (.node (.leaf (hi (f65 15))) (.leaf (rf.X8)) (.leaf (stackW 182)) (.leaf (stackW 246)))
    )
    (.node
      (.node (.leaf (lo (f65 12))) (.leaf (lo (f65 52))) (.leaf (stackW 138)) (.leaf (stackW 202)))
      (.node (.leaf (lo (f65 30))) (.leaf (lo (f65 27))) (.leaf (stackW 154)) (.leaf (stackW 218)))
      (.node (.leaf (lo (f65 10))) (.leaf (stackW 106)) (.leaf (stackW 170)) (.leaf (stackW 234)))
      (.node (.leaf (hi (f65 50))) (.leaf (stackW 122)) (.leaf (stackW 186)) (.leaf (stackW 250)))
    )
    (.node
      (.node (.leaf (lo (f65 19))) (.leaf (hi (f65 44))) (.leaf (stackW 142)) (.leaf (stackW 206)))
      (.node (.leaf (lo (f65 31))) (.leaf ((hi (f65 1) + hi (f65 5))))
        (.leaf (stackW 158)) (.leaf (stackW 222)))
      (.node (.leaf (lo (f65 28))) (.leaf (rf.X24)) (.leaf (stackW 174)) (.leaf (stackW 238)))
      (.node (.leaf (hi (f65 54))) (.leaf (stackW 126)) (.leaf (stackW 190)) (.leaf (stackW 254)))
    )

@[expose] def scalarTree303_3 (stackW : Nat → BitVec 32) (ra : BitVec 32) (rf : RegFile 32)
    (lo : Fin 65 → BitVec 32) (hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node
    (.node
      (.node (.leaf ((hi (f65 63) + hi (f65 55)))) (.leaf (hi (f65 58)))
        (.leaf (stackW 131)) (.leaf (stackW 195)))
      (.node (.leaf (lo (f65 47))) (.leaf (hi (f65 53))) (.leaf (stackW 147)) (.leaf (stackW 211)))
      (.node (.leaf (lo (f65 1))) (.leaf (stackW 99)) (.leaf (stackW 163)) (.leaf (stackW 227)))
      (.node (.leaf (hi (f65 51))) (.leaf (rf.X19)) (.leaf (stackW 179)) (.leaf (stackW 243)))
    )
    (.node
      (.node (.leaf (lo (f65 60))) (.leaf (lo (f65 54))) (.leaf (stackW 135)) (.leaf (stackW 199)))
      (.node (.leaf (lo (f65 5))) (.leaf (lo (f65 57))) (.leaf (stackW 151)) (.leaf (stackW 215)))
      (.node (.leaf (lo (f65 9))) (.leaf (stackW 103)) (.leaf (stackW 167)) (.leaf (stackW 231)))
      (.node (.leaf (hi (f65 20))) (.leaf (ra)) (.leaf (stackW 183)) (.leaf (stackW 247)))
    )
    (.node
      (.node (.leaf (lo (f65 55))) (.leaf (hi (f65 0))) (.leaf (stackW 139)) (.leaf (stackW 203)))
      (.node (.leaf (lo (f65 34))) (.leaf (hi (f65 4))) (.leaf (stackW 155)) (.leaf (stackW 219)))
      (.node (.leaf (hi (f65 62))) (.leaf (rf.X27)) (.leaf (stackW 171)) (.leaf (stackW 235)))
      (.node (.leaf (hi (f65 48))) (.leaf (stackW 123)) (.leaf (stackW 187)) (.leaf (stackW 251)))
    )
    (.node
      (.node (.leaf (hi (f65 42))) (.leaf (lo (f65 56))) (.leaf (stackW 143)) (.leaf (stackW 207)))
      (.node (.leaf (lo (f65 32))) (.leaf ((hi (f65 26) + hi (f65 29))))
        (.leaf (stackW 159)) (.leaf (stackW 223)))
      (.node (.leaf (lo (f65 3))) (.leaf (rf.X23)) (.leaf (stackW 175)) (.leaf (stackW 239)))
      (.node (.leaf (lo (f65 37))) (.leaf (stackW 127)) (.leaf (stackW 191)) (.leaf (stackW 255)))
    )

@[expose] def scalarTree303 (stackW : Nat → BitVec 32) (pOut ra : BitVec 32) (rf : RegFile 32)
    (lo hi : Fin 65 → BitVec 32) : WordTree4 :=
  .node (scalarTree303_0 stackW pOut rf lo hi)
        (scalarTree303_1 stackW rf lo hi)
        (scalarTree303_2 stackW rf lo hi)
        (scalarTree303_3 stackW ra rf lo hi)

private structure ScalarP1RegsA where
  pc : BitVec 32
  sp : BitVec 32
  r_a1 : BitVec 32
  r_a7 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s3 : BitVec 32
  r_s6 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32

private structure ScalarP1RegsB where
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t2 : BitVec 32
  r_t3 : BitVec 32
  r_t4 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

private structure ScalarP1Ckpt where
  ra : ScalarP1RegsA
  rb : ScalarP1RegsB
  mem : CryptoMemV2

private noncomputable def scalarP1Summary (cs : CryptoSymStateV2) : ScalarP1Ckpt where
  ra := {
    pc := cs.pc,
    sp := (cs.regs.get .sp).eval,
    r_a1 := (cs.regs.get .a1).eval,
    r_a7 := (cs.regs.get .a7).eval,
    r_s11 := (cs.regs.get .s11).eval,
    r_s2 := (cs.regs.get .s2).eval,
    r_s3 := (cs.regs.get .s3).eval,
    r_s6 := (cs.regs.get .s6).eval,
    r_s8 := (cs.regs.get .s8).eval,
    r_s9 := (cs.regs.get .s9).eval
  }
  rb := {
    r_t0 := (cs.regs.get .t0).eval,
    r_t1 := (cs.regs.get .t1).eval,
    r_t2 := (cs.regs.get .t2).eval,
    r_t3 := (cs.regs.get .t3).eval,
    r_t4 := (cs.regs.get .t4).eval,
    r_t5 := (cs.regs.get .t5).eval,
    r_t6 := (cs.regs.get .t6).eval
  }
  mem := cs.mem

private noncomputable def scalarP1Exp (mulSp pOut pA pB ra : BitVec 32)
    (stackW aW bW : Nat → BitVec 32) (rf : RegFile 32)
    (lo hi : Fin 65 → BitVec 32) : ScalarP1Ckpt where
  ra := {
    pc := 0x6000e548#32,
    sp := mulSp + 0#32,
    r_a1 := lo (f65 5),
    r_a7 := ((hi (f65 32) + hi (f65 35)) + hi (f65 38)),
    r_s11 := (hi (f65 9) + (hi (f65 17) + hi (f65 13))),
    r_s2 := lo (f65 11),
    r_s3 := lo (f65 14),
    r_s6 := (lo (f65 5) + lo (f65 1)),
    r_s8 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)),
    r_s9 := (hi (f65 3) + (hi (f65 7) + hi (f65 11)))
  }
  rb := {
    r_t0 := ((hi (f65 31) + hi (f65 34)) + hi (f65 28)),
    r_t1 := (hi (f65 33) + (hi (f65 30) + hi (f65 27))),
    r_t2 := ((hi (f65 14) + hi (f65 18)) + hi (f65 22)),
    r_t3 := lo (f65 23),
    r_t4 := ((hi (f65 8) + hi (f65 12)) + hi (f65 16)),
    r_t5 := lo (f65 42),
    r_t6 := lo (f65 17)
  }
  mem := CryptoMemV2.mk
    (.wordTree mulSp 4 120 (scalarTree303 stackW pOut ra rf lo hi))
    (.word pA 9 aW) (.word pB 9 bW) .empty .empty .empty

@[expose] def scalarRegsOvs303 (mulSp : BitVec 32)
    (lo hi : Fin 65 → BitVec 32) : List (Reg × RVal) :=
  [ (.sp, .ptr 0 mulSp 0#32)
  , (.a1, .val (lo (f65 5)))
  , (.a7, .val (((hi (f65 32) + hi (f65 35)) + hi (f65 38))))
  , (.s11, .val ((hi (f65 9) + (hi (f65 17) + hi (f65 13)))))
  , (.s2, .val (lo (f65 11)))
  , (.s3, .val (lo (f65 14)))
  , (.s6, .val ((lo (f65 5) + lo (f65 1))))
  , (.s8, .val (((hi (f65 6) + hi (f65 2)) + hi (f65 10))))
  , (.s9, .val ((hi (f65 3) + (hi (f65 7) + hi (f65 11)))))
  , (.t0, .val (((hi (f65 31) + hi (f65 34)) + hi (f65 28))))
  , (.t1, .val ((hi (f65 33) + (hi (f65 30) + hi (f65 27)))))
  , (.t2, .val (((hi (f65 14) + hi (f65 18)) + hi (f65 22))))
  , (.t3, .val (lo (f65 23)))
  , (.t4, .val (((hi (f65 8) + hi (f65 12)) + hi (f65 16))))
  , (.t5, .val (lo (f65 42)))
  , (.t6, .val (lo (f65 17)))
  ]

/-- **Phase 1 Machine-Code Theorem (`scalar29_mmul_phase1_correct`, `303` `Boot0Steps`):**
Executes `0x6000_e164..0x6000_e548` on `bao1x-boot0.img`, computing all `65` Karatsuba 64-bit
products `scalarKaratsubaProd65 a b k` into the `120`-word depth-4 `WordTree4` stack + `15` live
registers and landing cleanly at `0x6000_e548`! -/
theorem scalar29_mmul_phase1_correct (env : MmioEnv 32) (st0 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp pOut pA pB ra : BitVec 32)
    (stackW aW bW : Nat → BitVec 32)
    (hPc : st0.mach.pc = pc64 0x6000_e164#32)
    (hSp : st0.mach.data.regs.get .sp = mulSp + 480#32)
    (hA0 : st0.mach.data.regs.get .a0 = pOut)
    (hA1 : st0.mach.data.regs.get .a1 = pA)
    (hA2 : st0.mach.data.regs.get .a2 = pB)
    (hRa : st0.mach.data.regs.get .ra = ra)
    (hStV : (CryptoRegionV2.word mulSp 120 stackW).Valid)
    (hAV : (CryptoRegionV2.word pA 9 aW).Valid)
    (hBV : (CryptoRegionV2.word pB 9 bW).Valid)
    (hMem : st0.mach.data.dmem =⋆
      (CryptoRegionV2.word mulSp 120 stackW).asSep ⋆
      (CryptoRegionV2.word pA 9 aW).asSep ⋆
      (CryptoRegionV2.word pB 9 bW).asSep ⋆ frame) :
    let a : Fin 9 → BitVec 32 := fun i => aW i.val
    let b : Fin 9 → BitVec 32 := fun i => bW i.val
    let lo : Fin 65 → BitVec 32 := fun k => s64Lo (scalarKaratsubaProd65 a b k)
    let hi : Fin 65 → BitVec 32 := fun k => s64Hi (scalarKaratsubaProd65 a b k)
    ∃ st303, Boot0Steps env 303 st0 st303 ∧ st303.mmioLog = st0.mmioLog ∧
      (CryptoSymStateV2.mk 0x6000_e548#32
        (mkCryptoRegsV2 st303.mach.data.regs (scalarRegsOvs303 mulSp lo hi))
        (CryptoMemV2.mk
          (.wordTree mulSp 4 120 (scalarTree303 stackW pOut ra st0.mach.data.regs lo hi))
          .empty .empty .empty .empty .empty)).Matches
        ((CryptoRegionV2.word pA 9 aW).asSep ⋆ (CryptoRegionV2.word pB 9 bW).asSep ⋆ frame)
        st303 := by
  intro a b lo hi
  have hTreeV : (CryptoRegionV2.wordTree mulSp 4 120 (WordTree4.ofFn 4 stackW)).Valid :=
    ⟨hStV.1, hStV.2, by decide, WordTree4.wf_ofFn 4 stackW⟩
  have hMemT : st0.mach.data.dmem =⋆
      (CryptoRegionV2.wordTree mulSp 4 120 (WordTree4.ofFn 4 stackW)).asSep ⋆
      (CryptoRegionV2.word pA 9 aW).asSep ⋆
      (CryptoRegionV2.word pB 9 bW).asSep ⋆ frame := by
    rwa [← wordRegionV2_eq_wordTree mulSp 4 120 stackW (by decide)]
  let m0 := CryptoMemV2.mk (.wordTree mulSp 4 120 (WordTree4.ofFn 4 stackW))
    (.word pA 9 aW) (.word pB 9 bW) .empty .empty .empty
  have hM0 : m0.Matches frame st0.mach.data.dmem :=
    cryptoMemV2_mk3_matches hTreeV hAV hBV hMemT
  let r0 := mkCryptoRegsV2 st0.mach.data.regs
    [(.sp, .ptr 0 mulSp 480#32), (.a0, .val pOut), (.a1, .ptr 1 pA 0#32),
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
  have hRun : (runScalarP1_4 ⟨0x6000_e164#32, r0, m0⟩).map scalarP1Summary =
      some (scalarP1Exp mulSp pOut pA pB ra stackW aW bW st0.mach.data.regs
        (scalarRawLo65 a b) (scalarRawHi65 a b)) := rfl
  obtain ⟨cs4, st4, hB4, hLog4, ⟨hPc4, hAg, hMem4⟩, hEq⟩ :=
    runScalarP1_4_sound env ⟨0x6000_e164#32, r0, m0⟩ frame st0 scalarP1Summary _
      ⟨hPc, hAg0, hM0⟩ hRun
  rw [scalarRawLo65_eq, scalarRawHi65_eq] at hEq
  have hMemEq : cs4.mem = CryptoMemV2.mk
      (.wordTree mulSp 4 120 (scalarTree303 stackW pOut ra st0.mach.data.regs lo hi))
      (.word pA 9 aW) (.word pB 9 bW) .empty .empty .empty :=
    congrArg ScalarP1Ckpt.mem hEq
  rw [hMemEq] at hMem4
  obtain ⟨hT4V, _, _, hSep4⟩ := cryptoMemV2_mk3_unmatch hMem4
  refine ⟨st4, hB4, hLog4, ?_, ?_,
    cryptoMemV2_mk1_matches hT4V (by simpa only [Std.ExtHashMap.sep_assoc] using hSep4)⟩
  · exact hPc4.trans (congrArg pc64 (congrArg (fun x => x.ra.pc) hEq))
  · apply mkCryptoRegsV2_agrees; intro p hp
    simp only [scalarRegsOvs303, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, (hAg .sp).1.trans (congrArg (fun x => x.ra.sp) hEq), rfl⟩
    · exact ⟨by simp, (hAg .a1).1.trans (congrArg (fun x => x.ra.r_a1) hEq), trivial⟩
    · exact ⟨by simp, (hAg .a7).1.trans (congrArg (fun x => x.ra.r_a7) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s11).1.trans (congrArg (fun x => x.ra.r_s11) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s2).1.trans (congrArg (fun x => x.ra.r_s2) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s3).1.trans (congrArg (fun x => x.ra.r_s3) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s6).1.trans (congrArg (fun x => x.ra.r_s6) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s8).1.trans (congrArg (fun x => x.ra.r_s8) hEq), trivial⟩
    · exact ⟨by simp, (hAg .s9).1.trans (congrArg (fun x => x.ra.r_s9) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t0).1.trans (congrArg (fun x => x.rb.r_t0) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t1).1.trans (congrArg (fun x => x.rb.r_t1) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t2).1.trans (congrArg (fun x => x.rb.r_t2) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t3).1.trans (congrArg (fun x => x.rb.r_t3) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t4).1.trans (congrArg (fun x => x.rb.r_t4) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t5).1.trans (congrArg (fun x => x.rb.r_t5) hEq), trivial⟩
    · exact ⟨by simp, (hAg .t6).1.trans (congrArg (fun x => x.rb.r_t6) hEq), trivial⟩

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.dalekScalarMontMulSpec_mod_L'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dalekScalarMontMulSpec_mod_L

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.scalar29_mmul_phase1_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar29_mmul_phase1_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
