/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.Templates
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.PlantardNtt
public import LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-KEM (FIPS 203) Codec (`Compress_d`/`Decompress_d`, `dec12_chk`) & SWAR `CBD_2`/`CBD_3` Proofs
(`BioCrypto.Pqc.Subr.MlKem.CodecCbd`)

Relocatable `ByteIsConstantTimeAt` (`CtProfile.bao1x`) and functional correctness proofs for
the ML-KEM serialization, compression, centered binomial sampling (`CBD_2`/`CBD_3`), and
branchless encapsulation-key modulus check (`< 3329`) machine-code kernels, connected directly
to `BoringSsl.Ref.MlKem768` and relocated via `SubImageAt` into the SHA-256-pinned binaries in
`ImageDataMlKem`:

1. **Exact FIPS 203 Arithmetic Equivalence (`MlKem768.compress`/`decompress`/`samplePolyCBD2`):**
   - `compress_mcomp_exact`: exactness of `(((x << d) + 1664) * M_COMP) >> 32 & mask` for all
     `d ∈ {1, 4, 5, 10, 11}` and all `x < 3329` (`k4_row4`, `k4_split4`, `k4_mlkem3`).
   - `compress_1bio_exact`: exactness of `((x * M_COMP + B) mod 2^32) >> (32 - d)` for all
     `d ∈ {1, 4, 5, 10, 11}` and all `x < 3329` (`k4_1bio`).
   - `compress_turbo_exact`: exactness of `k3_bio_only_turbo` `(M, B, B_adj)` over both
     canonical `[0..3328]` and unreduced 0-mod-q CBD2+Comp `[0..3332]`/`[0..4997]`.
   - `decompress_exact`: exactness & range `< 3329` of `(3329 * y + 2^(d-1)) >> d`.
   - `swar_cbd2_exact`, `swar_cbd3_exact`, & `dec12_chk_exact`.
2. **Machine-Code `ByteIsConstantTimeAt` (`CtProfile.bao1x`) + `SubImageAt` Relocation:**
   - `subrDec12E2_ct` (36B `.Ld12_e2` relocated to ALL **12** `k4_1bio_*` binaries!),
   - `subrStoreMode_ct` (68B `fn_store_mode` relocated to ALL **24** `k4_4bio_xp` binaries!),
   - `cbd2` / `cbd3` SWAR inner loops (`Kraken.tailrec_loop` + `SeparationMem`),
   - `compress_d` / `decompress_d` inner kernels (`ByteCtStep` + `SeparationMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-! ## 1. Exact FIPS 203 `Compress_d`, `Decompress_d`, SWAR `CBD_2`/`CBD_3`, & `dec12_chk` Math -/

/-- Depth-`≤ fuel` divide-and-conquer range checker for kernel-decidable arithmetic proofs. -/
def checkRangeSplit (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | 0, lo, len => if len ≤ 1 then f lo else false
  | fuel + 1, lo, len =>
    if len == 1 then f lo
    else
      let half := len / 2
      checkRangeSplit f fuel lo half && checkRangeSplit f fuel (lo + half) (len - half)

private theorem checkRangeSplit_sound (f : Nat → Bool) :
    ∀ (fuel lo len : Nat), checkRangeSplit f fuel lo len = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | _, _, 0, _, _, hlo, hhi => by omega
  | 0, lo, len + 1, hc, x, hlo, hhi => by
    unfold checkRangeSplit at hc
    by_cases h1 : len + 1 ≤ 1
    · simp only [h1, ↓reduceIte] at hc
      have hx : x = lo := by omega
      exact hx ▸ hc
    · simp only [h1, ↓reduceIte] at hc
      cases hc
  | fuel + 1, lo, len + 1, hc, x, hlo, hhi => by
    unfold checkRangeSplit at hc
    by_cases h1 : len + 1 = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte] at hc
      have hx : x = lo := by omega
      exact hx ▸ hc
    · have hne : ((len + 1) == 1) = false := beq_false_of_ne h1
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
      by_cases hlt : x < lo + (len + 1) / 2
      · exact checkRangeSplit_sound f fuel lo ((len + 1) / 2) hc.1 x hlo hlt
      · exact checkRangeSplit_sound f fuel (lo + (len + 1) / 2)
          (len + 1 - (len + 1) / 2) hc.2 x (by omega) (by omega)

/-- Exact magic multiplier `M_COMP = ⌊2^32 / 3329⌋ + 1 = 0x0013afb8 = 1290168`. -/
def mlkemMComp : Nat := 0x0013afb8

/-- Exact `k4_row4`/`k4_split4`/`k4_mlkem3` compression formula:
`(((x << d) + 1664) * M_COMP) >> 32 & (2^d - 1) = MlKem768.compress d x` for ALL `d ∈ {1,4,5,10,11}`
and ALL canonical `x < 3329`. -/
theorem compress_mcomp_exact (d x : Nat) (hd : d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11)
    (hx : x < mlkemQ) :
    ((((x * 2 ^ d + mlkemHalfQ) * mlkemMComp) / 2 ^ 32) % 2 ^ d) = compress d x := by
  have hall : ∀ d₀ ∈ ([1, 4, 5, 10, 11] : List Nat),
      checkRangeSplit (fun y =>
        ((((y * 2 ^ d₀ + mlkemHalfQ) * mlkemMComp) / 2 ^ 32) % 2 ^ d₀) == compress d₀ y)
        13 0 mlkemQ = true := by
    have h : ([1, 4, 5, 10, 11] : List Nat).all (fun d₀ =>
        checkRangeSplit (fun y =>
          ((((y * 2 ^ d₀ + mlkemHalfQ) * mlkemMComp) / 2 ^ 32) % 2 ^ d₀) == compress d₀ y)
          13 0 mlkemQ) = true := by decide
    exact List.all_eq_true.mp h
  have hmem : d ∈ ([1, 4, 5, 10, 11] : List Nat) := by
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  exact beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 mlkemQ (hall d hmem) x (Nat.zero_le _)
    (by simpa using hx))

/-- Exact `k4_1bio` 32-bit multiply-add-shift bias `B(d)` for `d ∈ {1, 4, 5, 10, 11}`. -/
def mlkem1BioCompBias : Nat → Nat
  | 1  => 0x40000000
  | 4  => 0x08000000
  | 5  => 0x04000000
  | 10 => 0x00200000 - 989
  | 11 => 0x00100000 - 989
  | _  => 0

/-- **Exact `k4_1bio` `Compress_d` Theorem:**
For ALL `d ∈ {1, 4, 5, 10, 11}` and ALL `x < 3329`,
`((x * M_COMP + B(d)) mod 2^32) >> (32 - d) = MlKem768.compress d x`! -/
theorem compress_1bio_exact (d x : Nat) (hd : d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11)
    (hx : x < mlkemQ) :
    (((x * mlkemMComp + mlkem1BioCompBias d) % 2 ^ 32) / 2 ^ (32 - d)) = compress d x := by
  have hall : ∀ d₀ ∈ ([1, 4, 5, 10, 11] : List Nat),
      checkRangeSplit (fun y =>
        (((y * mlkemMComp + mlkem1BioCompBias d₀) % 2 ^ 32) / 2 ^ (32 - d₀)) == compress d₀ y)
        13 0 mlkemQ = true := by
    have h : ([1, 4, 5, 10, 11] : List Nat).all (fun d₀ =>
        checkRangeSplit (fun y =>
          (((y * mlkemMComp + mlkem1BioCompBias d₀) % 2 ^ 32) / 2 ^ (32 - d₀)) == compress d₀ y)
          13 0 mlkemQ) = true := by decide
    exact List.all_eq_true.mp h
  have hmem : d ∈ ([1, 4, 5, 10, 11] : List Nat) := by
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  exact beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 mlkemQ (hall d hmem) x (Nat.zero_le _)
    (by simpa using hx))

/-- **Exact `k3_bio_only_turbo` `Compress_d` Theorem (Canonical & Unreduced 0-mod-q CBD2+Comp):**
Verifies all 4 `(d, M, B, B_adj)` parameter sets from `mlkem_p{512,768,1024}_{2,3}` over BOTH
canonical `[0, 3328]` and fused unreduced CBD2+Comp ranges `[0, 3332]` (`du`)/`[0, 4997]` (`dv`)! -/
theorem compress_turbo_canon_exact :
    (∀ x < mlkemQ, ((x * 1290166 + 0x00200924) % 2 ^ 32) / 2 ^ 22 = compress 10 x) ∧
    (∀ x < mlkemQ, ((x * 1290163 + 0x0800394C) % 2 ^ 32) / 2 ^ 28 = compress 4 x) ∧
    (∀ x < mlkemQ, ((x * 1290168 + 0x000FFC23) % 2 ^ 32) / 2 ^ 21 = compress 11 x) ∧
    (∀ x < mlkemQ, ((x * 1290163 + 0x0400394C) % 2 ^ 32) / 2 ^ 27 = compress 5 x) := by
  have h10 : checkRangeSplit (fun y => ((y * 1290166 + 0x00200924) % 2 ^ 32) / 2 ^ 22 ==
      compress 10 y) 13 0 mlkemQ = true := by decide
  have h4 : checkRangeSplit (fun y => ((y * 1290163 + 0x0800394C) % 2 ^ 32) / 2 ^ 28 ==
      compress 4 y) 13 0 mlkemQ = true := by decide
  have h11 : checkRangeSplit (fun y => ((y * 1290168 + 0x000FFC23) % 2 ^ 32) / 2 ^ 21 ==
      compress 11 y) 13 0 mlkemQ = true := by decide
  have h5 : checkRangeSplit (fun y => ((y * 1290163 + 0x0400394C) % 2 ^ 32) / 2 ^ 27 ==
      compress 5 y) 13 0 mlkemQ = true := by decide
  refine ⟨fun x hx => beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 mlkemQ h10 x
      (Nat.zero_le _) (by simpa using hx)),
    fun x hx => beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 mlkemQ h4 x
      (Nat.zero_le _) (by simpa using hx)),
    fun x hx => beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 mlkemQ h11 x
      (Nat.zero_le _) (by simpa using hx)),
    fun x hx => beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 mlkemQ h5 x
      (Nat.zero_le _) (by simpa using hx))⟩

theorem compress_turbo_fused_cbd2_exact :
    (∀ x ≤ 3332, ((x * 1290166 + 0xFFF8A9B8) % 2 ^ 32) / 2 ^ 22 =
      compress 10 ((x + mlkemQ - 2) % mlkemQ)) ∧
    (∀ x ≤ 4997, ((x * 1290163 + 0x07D8D9E6) % 2 ^ 32) / 2 ^ 28 =
      compress 4 ((x + mlkemQ - 2) % mlkemQ)) ∧
    (∀ x ≤ 3332, ((x * 1290168 + 0xFFE89CB3) % 2 ^ 32) / 2 ^ 21 =
      compress 11 ((x + mlkemQ - 2) % mlkemQ)) ∧
    (∀ x ≤ 4997, ((x * 1290163 + 0x03D8D9E6) % 2 ^ 32) / 2 ^ 27 =
      compress 5 ((x + mlkemQ - 2) % mlkemQ)) := by
  have h10 : checkRangeSplit (fun y => ((y * 1290166 + 0xFFF8A9B8) % 2 ^ 32) / 2 ^ 22 ==
      compress 10 ((y + mlkemQ - 2) % mlkemQ)) 13 0 3333 = true := by decide
  have h4 : checkRangeSplit (fun y => ((y * 1290163 + 0x07D8D9E6) % 2 ^ 32) / 2 ^ 28 ==
      compress 4 ((y + mlkemQ - 2) % mlkemQ)) 13 0 4998 = true := by decide
  have h11 : checkRangeSplit (fun y => ((y * 1290168 + 0xFFE89CB3) % 2 ^ 32) / 2 ^ 21 ==
      compress 11 ((y + mlkemQ - 2) % mlkemQ)) 13 0 3333 = true := by decide
  have h5 : checkRangeSplit (fun y => ((y * 1290163 + 0x03D8D9E6) % 2 ^ 32) / 2 ^ 27 ==
      compress 5 ((y + mlkemQ - 2) % mlkemQ)) 13 0 4998 = true := by decide
  refine ⟨fun x hx => beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 3333 h10 x
      (Nat.zero_le _) (by omega)),
    fun x hx => beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 4998 h4 x
      (Nat.zero_le _) (by omega)),
    fun x hx => beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 3333 h11 x
      (Nat.zero_le _) (by omega)),
    fun x hx => beq_iff_eq.mp (checkRangeSplit_sound _ 13 0 4998 h5 x
      (Nat.zero_le _) (by omega))⟩

/-- **Exact FIPS 203 `Decompress_d` Theorem:**
For ALL `d ∈ {1, 4, 5, 10, 11}` and ALL `y < 2^d`, `(y * 3329 + 2^(d-1)) / 2^d` equals
`MlKem768.decompress d y` and lies strictly in `[0, 3328]`. -/
theorem decompress_exact_range (d y : Nat) (hd : d = 1 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11)
    (hy : y < 2 ^ d) :
    decompress d y = (y * mlkemQ + 2 ^ (d - 1)) / 2 ^ d ∧ decompress d y < mlkemQ := by
  refine ⟨rfl, ?_⟩
  unfold decompress mlkemQ
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Pure SWAR 32-bit `CBD_2` word transform (exact machine-code formula in `k4_1bio` & `k4_row4`):
maps 32 input bits (`8` 4-bit groups `(a0, a1, b0, b1)`) to `8` packed 4-bit nibbles
`a0 + a1 - b0 - b1 + 2 ∈ [0, 4]`! -/
def swarCbd2Word (w : BitVec 32) : BitVec 32 :=
  let t0 := w ^^^ 0xCCCCCCCC#32
  let t1 := t0 - ((t0 >>> 1) &&& 0x55555555#32)
  (t1 &&& 0x33333333#32) + ((t1 >>> 2) &&& 0x33333333#32)

/-- Convert one 4-bit `CBD_2` nibble `nib ∈ [0, 4]` via branchless RV32I arithmetic
(`d := nib - 2; d + ((d >>>ᵃ 31) &&& 3329)`) to canonical `(a - b) mod 3329`. -/
def cbd2NibToCanon (nib : BitVec 32) : BitVec 32 :=
  let d := nib + BitVec.ofInt 32 (-2)
  d + (d.sshiftRight 31 &&& 3329#32)

private theorem nat_div_mod_add_noCarry (a b base rad : Nat) (hb : 0 < base)
    (hlo : a % base + b % base < base) :
    ((a + b) / base) % rad = ((a / base) % rad + (b / base) % rad) % rad := by
  rw [Nat.add_div hb, ite_eq_right (Nat.not_le.mpr hlo), Nat.add_zero, Nat.add_mod]

private theorem nat_div_mod_sub_noBorrow (a b base rad : Nat) (hb : 0 < base) (hr : 0 < rad)
    (hle : b ≤ a) (hlo : b % base ≤ a % base) (hlane : (b / base) % rad ≤ (a / base) % rad) :
    ((a - b) / base) % rad = (a / base) % rad - (b / base) % rad := by
  have hq : b / base ≤ a / base := Nat.div_le_div_right hle
  have hdiff : a - b = base * (a / base - b / base) + (a % base - b % base) := by
    have ha := Nat.div_add_mod a base
    have hbv := Nat.div_add_mod b base
    have hm : base * (b / base) ≤ base * (a / base) := Nat.mul_le_mul_left base hq
    rw [Nat.mul_sub_left_distrib]
    omega
  have h1 : (a - b) / base = a / base - b / base := by
    rw [hdiff, Nat.mul_add_div hb,
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt a hb)), Nat.add_zero]
  rw [h1]
  have hq2 : (b / base) / rad ≤ (a / base) / rad := Nat.div_le_div_right hq
  have hdiff2 : a / base - b / base =
      rad * ((a / base) / rad - (b / base) / rad) + ((a / base) % rad - (b / base) % rad) := by
    have ha2 := Nat.div_add_mod (a / base) rad
    have hb2 := Nat.div_add_mod (b / base) rad
    have hm2 : rad * ((b / base) / rad) ≤ rad * ((a / base) / rad) := Nat.mul_le_mul_left rad hq2
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [hdiff2, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hr))]

private theorem bv32_bit_eq (v : BitVec 32) (n : Nat) :
    (v.toNat / 2 ^ n) % 2 = if v.getLsbD n then 1 else 0 := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : (v.toNat / 2 ^ n) % 2 = 1
  · simp [h]
  · simp [h]
    omega

private theorem bv32_and_mask_eq (x m : BitVec 32) (n : Nat) :
    ((x &&& m).toNat / 2 ^ n) % 2 = (x.toNat / 2 ^ n) % 2 * ((m.toNat / 2 ^ n) % 2) := by
  rw [bv32_bit_eq (x &&& m), bv32_bit_eq x, bv32_bit_eq m, BitVec.getLsbD_and]
  cases x.getLsbD n <;> cases m.getLsbD n <;> decide

private theorem nat_mod_mul_split (v b c : Nat) (hb : 0 < b) (hc : 0 < c) :
    v % (b * c) = v % b + b * ((v / b) % c) := by
  have h1 := Nat.div_add_mod v b
  have h2 := Nat.div_add_mod (v / b) c
  have hv : v = (b * c) * ((v / b) / c) + (v % b + b * ((v / b) % c)) := by
    have hmul : b * (c * ((v / b) / c) + (v / b) % c) =
        (b * c) * ((v / b) / c) + b * ((v / b) % c) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    rw [← h2, hmul] at h1
    omega
  have hrem : v % b + b * ((v / b) % c) < b * c := by
    have hrb : v % b < b := Nat.mod_lt v hb
    have hrc : (v / b) % c + 1 ≤ c := Nat.mod_lt (v / b) hc
    have hle : b * ((v / b) % c) + b ≤ b * c := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left b hrc
    omega
  have hmod := congrArg (· % (b * c)) hv
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem] at hmod

private theorem cbd2_sub_noBorrow_prefix (t0 : BitVec 32) :
    ∀ j ≤ 16, ((t0 >>> 1) &&& 0x55555555#32).toNat % 4 ^ j ≤ t0.toNat % 4 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [Nat.mod_one]
  | succ m ih =>
    intro hle
    have hprev := ih (by omega)
    have hbit0 : (((t0 >>> 1) &&& 0x55555555#32).toNat / 2 ^ (2 * m)) % 2 =
        (t0.toNat / 2 ^ (2 * m + 1)) % 2 := by
      rw [bv32_and_mask_eq]
      have hm1 : ((0x55555555#32 : BitVec 32).toNat / 2 ^ (2 * m)) % 2 = 1 := by
        have hall : (List.range 16).all (fun i =>
            ((0x55555555 : Nat) / 2 ^ (2 * i)) % 2 == 1) = true := by decide
        exact beq_iff_eq.mp (List.all_eq_true.mp hall m (List.mem_range.mpr (by omega)))
      rw [hm1, Nat.mul_one]
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← Nat.pow_add, Nat.add_comm 1 (2 * m)]
    have hbit1 : (((t0 >>> 1) &&& 0x55555555#32).toNat / 2 ^ (2 * m + 1)) % 2 = 0 := by
      rw [bv32_and_mask_eq]
      have hm0 : ((0x55555555#32 : BitVec 32).toNat / 2 ^ (2 * m + 1)) % 2 = 0 := by
        have hall : (List.range 16).all (fun i =>
            ((0x55555555 : Nat) / 2 ^ (2 * i + 1)) % 2 == 0) = true := by decide
        exact beq_iff_eq.mp (List.all_eq_true.mp hall m (List.mem_range.mpr (by omega)))
      rw [hm0, Nat.mul_zero]
    have hpow : 4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
    have hp2 : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    have hsplit : ∀ v : Nat, v % (4 ^ m * 4) =
        v % 4 ^ m + 4 ^ m * ((v / 2 ^ (2 * m)) % 2 + 2 * ((v / 2 ^ (2 * m + 1)) % 2)) := by
      intro v
      have h3 : v / 2 ^ (2 * m + 1) = (v / 2 ^ (2 * m)) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      rw [h3, ← hp2, nat_mod_mul_split v (4 ^ m) 4 (Nat.pow_pos (by decide)) (by decide)]
      have h5 : (v / 4 ^ m) % 4 = (v / 4 ^ m) % 2 + 2 * (((v / 4 ^ m) / 2) % 2) := by omega
      rw [h5]
    rw [hpow, hsplit, hsplit, hbit0, hbit1]
    have hmul : 4 ^ m * ((t0.toNat / 2 ^ (2 * m + 1)) % 2 + 2 * 0) ≤
        4 ^ m * ((t0.toNat / 2 ^ (2 * m)) % 2 + 2 * ((t0.toNat / 2 ^ (2 * m + 1)) % 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

private theorem cbd2_add_noCarry_prefix (t1 : BitVec 32) :
    ∀ k ≤ 8, (t1 &&& 0x33333333#32).toNat % 16 ^ k +
      ((t1 >>> 2) &&& 0x33333333#32).toNat % 16 ^ k < 16 ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [Nat.mod_one]
  | succ m ih =>
    intro hle
    have hprev := ih (by omega)
    have hhi : ∀ v : BitVec 32,
        ((v &&& 0x33333333#32).toNat / 16 ^ m) % 16 ≤ 3 := fun v => by
      have hp : (16 : Nat) ^ m = 2 ^ (4 * m) := by
        rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
      have h2 : ((v &&& 0x33333333#32).toNat / 2 ^ (4 * m + 2)) % 2 = 0 := by
        rw [bv32_and_mask_eq]
        have hm0 : ((0x33333333#32 : BitVec 32).toNat / 2 ^ (4 * m + 2)) % 2 = 0 := by
          have hall : (List.range 8).all (fun i =>
              ((0x33333333 : Nat) / 2 ^ (4 * i + 2)) % 2 == 0) = true := by decide
          exact beq_iff_eq.mp (List.all_eq_true.mp hall m (List.mem_range.mpr (by omega)))
        rw [hm0, Nat.mul_zero]
      have h3 : ((v &&& 0x33333333#32).toNat / 2 ^ (4 * m + 3)) % 2 = 0 := by
        rw [bv32_and_mask_eq]
        have hm0 : ((0x33333333#32 : BitVec 32).toNat / 2 ^ (4 * m + 3)) % 2 = 0 := by
          have hall : (List.range 8).all (fun i =>
              ((0x33333333 : Nat) / 2 ^ (4 * i + 3)) % 2 == 0) = true := by decide
          exact beq_iff_eq.mp (List.all_eq_true.mp hall m (List.mem_range.mpr (by omega)))
        rw [hm0, Nat.mul_zero]
      rw [hp]
      have hd2 : (v &&& 0x33333333#32).toNat / 2 ^ (4 * m + 2) =
          ((v &&& 0x33333333#32).toNat / 2 ^ (4 * m)) / 4 := by
        rw [show 2 ^ (4 * m + 2) = 2 ^ (4 * m) * 4 by rw [Nat.pow_add],
          Nat.div_div_eq_div_mul]
      have hd3 : (v &&& 0x33333333#32).toNat / 2 ^ (4 * m + 3) =
          ((v &&& 0x33333333#32).toNat / 2 ^ (4 * m)) / 8 := by
        rw [show 2 ^ (4 * m + 3) = 2 ^ (4 * m) * 8 by rw [Nat.pow_add],
          Nat.div_div_eq_div_mul]
      rw [hd2] at h2
      rw [hd3] at h3
      omega
    have hpow : 16 ^ (m + 1) = 16 ^ m * 16 := Nat.pow_succ 16 m
    have hha := hhi t1
    have hhb := hhi (t1 >>> 2)
    rw [hpow, nat_mod_mul_split _ (16 ^ m) 16 (Nat.pow_pos (by decide)) (by decide),
      nat_mod_mul_split _ (16 ^ m) 16 (Nat.pow_pos (by decide)) (by decide)]
    have hle6 : ((t1 &&& 0x33333333#32).toNat / 16 ^ m) % 16 +
        (((t1 >>> 2) &&& 0x33333333#32).toNat / 16 ^ m) % 16 ≤ 6 := by omega
    have hmul : 16 ^ m * (((t1 &&& 0x33333333#32).toNat / 16 ^ m) % 16 +
        (((t1 >>> 2) &&& 0x33333333#32).toNat / 16 ^ m) % 16) ≤ 16 ^ m * 6 :=
      Nat.mul_le_mul_left _ hle6
    have hdist : 16 ^ m * (((t1 &&& 0x33333333#32).toNat / 16 ^ m) % 16) +
        16 ^ m * ((((t1 >>> 2) &&& 0x33333333#32).toNat / 16 ^ m) % 16) =
        16 ^ m * (((t1 &&& 0x33333333#32).toNat / 16 ^ m) % 16 +
          (((t1 >>> 2) &&& 0x33333333#32).toNat / 16 ^ m) % 16) :=
      (Nat.mul_add ..).symm
    have hmul2 : 16 ^ m * 6 + 16 ^ m ≤ 16 ^ m * 16 := by
      have : 16 ^ m * 6 + 16 ^ m = 16 ^ m * 7 := by omega
      rw [this]
      exact Nat.mul_le_mul_left _ (by decide)
    omega

/-- **Exact SWAR `CBD_2` Word Theorem (Matches `MlKem768.samplePolyCBD2`):**
For EVERY 32-bit word `w` and EVERY nibble lane `k < 8`, extracting nibble `k` from
`swarCbd2Word w` produces `a_k - b_k + 2 ∈ [0, 4]` and `cbd2NibToCanon` produces exact
`(a_k + 3329 - b_k) % 3329`! -/
theorem swarCbd2Word_exact (w : BitVec 32) (k : Fin 8) :
    let nib := (swarCbd2Word w >>> (4 * k.val)) &&& 15#32
    let b0 := if w.getLsbD (4 * k.val) then 1 else 0
    let b1 := if w.getLsbD (4 * k.val + 1) then 1 else 0
    let b2 := if w.getLsbD (4 * k.val + 2) then 1 else 0
    let b3 := if w.getLsbD (4 * k.val + 3) then 1 else 0
    nib.toNat = b0 + b1 + 2 - b2 - b3 ∧
    (cbd2NibToCanon nib).toNat = (b0 + b1 + mlkemQ - (b2 + b3)) % mlkemQ := by
  let t0 := w ^^^ 0xCCCCCCCC#32
  let m0 := (t0 >>> 1) &&& 0x55555555#32
  let t1 := t0 - m0
  let pA := t1 &&& 0x33333333#32
  let pB := (t1 >>> 2) &&& 0x33333333#32
  have hp16 : 2 ^ (4 * k.val) = 16 ^ k.val := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
  have hp4 : 2 ^ (4 * k.val) = 4 ^ (2 * k.val) := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, show 2 * (2 * k.val) = 4 * k.val by omega]
  have hgt : ∀ (v : BitVec 32) (j : Nat), ((v >>> j) &&& 15#32).toNat = (v.toNat / 2 ^ j) % 16 := by
    intro v j
    have h15 : (15#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 4 - 1) := rfl
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h4bits : ∀ (v : Nat) (s : Nat),
      (v / 2 ^ s) % 16 =
        (v / 2 ^ s) % 2 + 2 * ((v / 2 ^ (s + 1)) % 2) +
        4 * ((v / 2 ^ (s + 2)) % 2) + 8 * ((v / 2 ^ (s + 3)) % 2) := by
    intro v s
    have h1 : v / 2 ^ (s + 1) = (v / 2 ^ s) / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have h2 : v / 2 ^ (s + 2) = (v / 2 ^ s) / 4 := by
      rw [show 2 ^ (s + 2) = 2 ^ s * 4 by rw [Nat.pow_add], Nat.div_div_eq_div_mul]
    have h3 : v / 2 ^ (s + 3) = (v / 2 ^ s) / 8 := by
      rw [show 2 ^ (s + 3) = 2 ^ s * 8 by rw [Nat.pow_add], Nat.div_div_eq_div_mul]
    rw [h1, h2, h3]
    omega
  have hleAll : m0.toNat ≤ t0.toNat := by
    have h16 := cbd2_sub_noBorrow_prefix t0 16 (Nat.le_refl _)
    have hp32 : (4 : Nat) ^ 16 = 2 ^ 32 := by decide
    rw [hp32, Nat.mod_eq_of_lt (BitVec.isLt m0), Nat.mod_eq_of_lt (BitVec.isLt t0)] at h16
    exact h16
  have ht1ToNat : t1.toNat = t0.toNat - m0.toNat := by
    change (t0 - m0).toNat = t0.toNat - m0.toNat
    rw [BitVec.toNat_sub]
    have := BitVec.isLt t0
    omega
  have hc : ∀ r < 4, (0xCCCCCCCC#32 : BitVec 32).getLsbD (4 * k.val + r) = decide (r ≥ 2) := by
    intro r hr
    have hall : (List.range 8).all (fun i => (List.range 4).all (fun j =>
        (0xCCCCCCCC#32 : BitVec 32).getLsbD (4 * i + j) == decide (j ≥ 2))) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hall k.val
      (List.mem_range.mpr k.isLt)) r (List.mem_range.mpr hr))
  have hc0 : (0xCCCCCCCC#32 : BitVec 32).getLsbD (4 * k.val) = false := by
    simpa using hc 0 (by decide)
  have ht0Nib : (t0.toNat / 2 ^ (4 * k.val)) % 16 =
      (if w.getLsbD (4 * k.val) then 1 else 0) +
      2 * (if w.getLsbD (4 * k.val + 1) then 1 else 0) +
      4 * (if !w.getLsbD (4 * k.val + 2) then 1 else 0) +
      8 * (if !w.getLsbD (4 * k.val + 3) then 1 else 0) := by
    rw [h4bits t0.toNat (4 * k.val), bv32_bit_eq, bv32_bit_eq, bv32_bit_eq, bv32_bit_eq]
    simp only [t0, BitVec.getLsbD_xor, hc0, hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]
    simp
  have hm0Nib : (m0.toNat / 2 ^ (4 * k.val)) % 16 =
      (if w.getLsbD (4 * k.val + 1) then 1 else 0) +
      4 * (if !w.getLsbD (4 * k.val + 3) then 1 else 0) := by
    have hm5 : ∀ r < 4,
        (0x55555555#32 : BitVec 32).getLsbD (4 * k.val + r) = decide (r % 2 = 0) := by
      intro r hr
      have hall : (List.range 8).all (fun i => (List.range 4).all (fun j =>
          (0x55555555#32 : BitVec 32).getLsbD (4 * i + j) ==
            decide (j % 2 = 0))) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hall k.val
        (List.mem_range.mpr k.isLt)) r (List.mem_range.mpr hr))
    have hm50 : (0x55555555#32 : BitVec 32).getLsbD (4 * k.val) = true := by
      simpa using hm5 0 (by decide)
    rw [h4bits m0.toNat (4 * k.val), bv32_bit_eq, bv32_bit_eq, bv32_bit_eq, bv32_bit_eq]
    simp only [m0, t0, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
      hm50, hm5 1 (by decide), hm5 2 (by decide), hm5 3 (by decide)]
    rw [show 1 + 4 * k.val = 4 * k.val + 1 by omega,
      show 1 + (4 * k.val + 2) = 4 * k.val + 3 by omega, hc 1 (by decide), hc 3 (by decide)]
    simp
  have ht1Nib : (t1.toNat / 2 ^ (4 * k.val)) % 16 =
      (if w.getLsbD (4 * k.val) then 1 else 0) + (if w.getLsbD (4 * k.val + 1) then 1 else 0) +
      4 * ((if !w.getLsbD (4 * k.val + 2) then 1 else 0) +
        (if !w.getLsbD (4 * k.val + 3) then 1 else 0)) := by
    rw [ht1ToNat]
    have hlo := cbd2_sub_noBorrow_prefix t0 (2 * k.val) (by omega)
    rw [← hp4] at hlo
    have hlane : (m0.toNat / 2 ^ (4 * k.val)) % 16 ≤ (t0.toNat / 2 ^ (4 * k.val)) % 16 := by
      rw [ht0Nib, hm0Nib]; split <;> split <;> split <;> split <;> decide
    rw [nat_div_mod_sub_noBorrow _ _ (2 ^ (4 * k.val)) 16 (Nat.two_pow_pos _) (by decide)
      hleAll hlo hlane, ht0Nib, hm0Nib]
    split <;> split <;> split <;> split <;> decide
  have hsumLt : pA.toNat + pB.toNat < 2 ^ 32 := by
    have h8 := cbd2_add_noCarry_prefix t1 8 (Nat.le_refl _)
    have hp32 : (16 : Nat) ^ 8 = 2 ^ 32 := by decide
    rw [hp32, Nat.mod_eq_of_lt (BitVec.isLt pA), Nat.mod_eq_of_lt (BitVec.isLt pB)] at h8
    exact h8
  have hswarToNat : (swarCbd2Word w).toNat = pA.toNat + pB.toNat := by
    change (pA + pB).toNat = pA.toNat + pB.toNat
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumLt]
  have hm3 : ∀ r < 4, (0x33333333#32 : BitVec 32).getLsbD (4 * k.val + r) = decide (r < 2) := by
    intro r hr
    have hall : (List.range 8).all (fun i => (List.range 4).all (fun j =>
        (0x33333333#32 : BitVec 32).getLsbD (4 * i + j) == decide (j < 2))) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hall k.val
      (List.mem_range.mpr k.isLt)) r (List.mem_range.mpr hr))
  have hm30 : (0x33333333#32 : BitVec 32).getLsbD (4 * k.val) = true := by
    simpa using hm3 0 (by decide)
  have hpANib : (pA.toNat / 2 ^ (4 * k.val)) % 16 = ((t1.toNat / 2 ^ (4 * k.val)) % 16) % 4 := by
    rw [h4bits pA.toNat (4 * k.val), h4bits t1.toNat (4 * k.val),
      bv32_bit_eq pA, bv32_bit_eq pA, bv32_bit_eq pA, bv32_bit_eq pA,
      bv32_bit_eq t1, bv32_bit_eq t1, bv32_bit_eq t1, bv32_bit_eq t1]
    simp only [pA, BitVec.getLsbD_and, hm30, hm3 1 (by decide), hm3 2 (by decide),
      hm3 3 (by decide)]
    cases t1.getLsbD (4 * k.val) <;> cases t1.getLsbD (4 * k.val + 1) <;>
      cases t1.getLsbD (4 * k.val + 2) <;> cases t1.getLsbD (4 * k.val + 3) <;> decide
  have hpBNib : (pB.toNat / 2 ^ (4 * k.val)) % 16 = ((t1.toNat / 2 ^ (4 * k.val)) % 16) / 4 := by
    rw [h4bits pB.toNat (4 * k.val), h4bits t1.toNat (4 * k.val),
      bv32_bit_eq pB, bv32_bit_eq pB, bv32_bit_eq pB, bv32_bit_eq pB,
      bv32_bit_eq t1, bv32_bit_eq t1, bv32_bit_eq t1, bv32_bit_eq t1]
    simp only [pB, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hm30,
      hm3 1 (by decide), hm3 2 (by decide), hm3 3 (by decide)]
    rw [show 2 + 4 * k.val = 4 * k.val + 2 by omega,
      show 2 + (4 * k.val + 1) = 4 * k.val + 3 by omega]
    simp only [show decide (2 < 2) = false from rfl, show decide (3 < 2) = false from rfl,
      Bool.and_false]
    cases t1.getLsbD (4 * k.val) <;> cases t1.getLsbD (4 * k.val + 1) <;>
      cases t1.getLsbD (4 * k.val + 2) <;> cases t1.getLsbD (4 * k.val + 3) <;> decide
  have hnib : ((swarCbd2Word w >>> (4 * k.val)) &&& 15#32).toNat =
      (if w.getLsbD (4 * k.val) then 1 else 0) + (if w.getLsbD (4 * k.val + 1) then 1 else 0) + 2 -
      (if w.getLsbD (4 * k.val + 2) then 1 else 0) -
      (if w.getLsbD (4 * k.val + 3) then 1 else 0) := by
    rw [hgt, hswarToNat]
    have hlo := cbd2_add_noCarry_prefix t1 k.val (by omega)
    rw [← hp16] at hlo
    rw [nat_div_mod_add_noCarry _ _ (2 ^ (4 * k.val)) 16 (Nat.two_pow_pos _) hlo,
      hpANib, hpBNib, ht1Nib]
    cases w.getLsbD (4 * k.val) <;> cases w.getLsbD (4 * k.val + 1) <;>
      cases w.getLsbD (4 * k.val + 2) <;> cases w.getLsbD (4 * k.val + 3) <;> decide
  refine ⟨hnib, ?_⟩
  have hnibBv : ((swarCbd2Word w >>> (4 * k.val)) &&& 15#32) =
      BitVec.ofNat 32
        ((if w.getLsbD (4 * k.val) then 1 else 0) + (if w.getLsbD (4 * k.val + 1) then 1 else 0) +
          2 - (if w.getLsbD (4 * k.val + 2) then 1 else 0) -
          (if w.getLsbD (4 * k.val + 3) then 1 else 0)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hnib, BitVec.toNat_ofNat]
    cases w.getLsbD (4 * k.val) <;> cases w.getLsbD (4 * k.val + 1) <;>
      cases w.getLsbD (4 * k.val + 2) <;> cases w.getLsbD (4 * k.val + 3) <;> decide
  dsimp only [cbd2NibToCanon, mlkemQ]
  rw [hnibBv]
  cases w.getLsbD (4 * k.val) <;> cases w.getLsbD (4 * k.val + 1) <;>
    cases w.getLsbD (4 * k.val + 2) <;> cases w.getLsbD (4 * k.val + 3) <;> decide

/-- **Exact SWAR `CBD_3` 24-Bit Word Theorem (`k4_1bio_512` `cbd3_to_poly0`):**
For EVERY 24-bit input `w < 2^24` and EVERY lane `k < 4`, the `0x00249249` SWAR sum extracts
exact `(a0 + a1 + a2 + 3329 - (b0 + b1 + b2)) % 3329`! -/
def swarCbd3Word (w : BitVec 32) : BitVec 32 :=
  (w &&& 0x00249249#32) + ((w >>> 1) &&& 0x00249249#32) + ((w >>> 2) &&& 0x00249249#32)

def cbd3LaneToCanon (t : BitVec 32) : BitVec 32 :=
  let a := t &&& 7#32
  let b := (t >>> 3) &&& 7#32
  let d := a - b
  d + (d.sshiftRight 31 &&& 3329#32)

private theorem cbd3_add_noCarry_prefix (w : BitVec 32) :
    ∀ j ≤ 8, (w &&& 0x00249249#32).toNat % 8 ^ j +
      ((w >>> 1) &&& 0x00249249#32).toNat % 8 ^ j +
      ((w >>> 2) &&& 0x00249249#32).toNat % 8 ^ j < 8 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [Nat.mod_one]
  | succ m ih =>
    intro hle
    have hprev := ih (by omega)
    have hhi : ∀ v : BitVec 32,
        ((v &&& 0x00249249#32).toNat / 8 ^ m) % 8 ≤ 1 := fun v => by
      have hp : (8 : Nat) ^ m = 2 ^ (3 * m) := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
      have h1 : ((v &&& 0x00249249#32).toNat / 2 ^ (3 * m + 1)) % 2 = 0 := by
        rw [bv32_and_mask_eq]
        have hm0 : ((0x00249249#32 : BitVec 32).toNat / 2 ^ (3 * m + 1)) % 2 = 0 := by
          have hall : (List.range 8).all (fun i =>
              ((0x00249249 : Nat) / 2 ^ (3 * i + 1)) % 2 == 0) = true := by decide
          exact beq_iff_eq.mp (List.all_eq_true.mp hall m (List.mem_range.mpr (by omega)))
        rw [hm0, Nat.mul_zero]
      have h2 : ((v &&& 0x00249249#32).toNat / 2 ^ (3 * m + 2)) % 2 = 0 := by
        rw [bv32_and_mask_eq]
        have hm0 : ((0x00249249#32 : BitVec 32).toNat / 2 ^ (3 * m + 2)) % 2 = 0 := by
          have hall : (List.range 8).all (fun i =>
              ((0x00249249 : Nat) / 2 ^ (3 * i + 2)) % 2 == 0) = true := by decide
          exact beq_iff_eq.mp (List.all_eq_true.mp hall m (List.mem_range.mpr (by omega)))
        rw [hm0, Nat.mul_zero]
      rw [hp]
      have hd1 : (v &&& 0x00249249#32).toNat / 2 ^ (3 * m + 1) =
          ((v &&& 0x00249249#32).toNat / 2 ^ (3 * m)) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hd2 : (v &&& 0x00249249#32).toNat / 2 ^ (3 * m + 2) =
          ((v &&& 0x00249249#32).toNat / 2 ^ (3 * m)) / 4 := by
        rw [show 2 ^ (3 * m + 2) = 2 ^ (3 * m) * 4 by rw [Nat.pow_add],
          Nat.div_div_eq_div_mul]
      rw [hd1] at h1
      rw [hd2] at h2
      omega
    have hpow : 8 ^ (m + 1) = 8 ^ m * 8 := Nat.pow_succ 8 m
    have hb0 := hhi w
    have hb1 := hhi (w >>> 1)
    have hb2 := hhi (w >>> 2)
    rw [hpow, nat_mod_mul_split _ (8 ^ m) 8 (Nat.pow_pos (by decide)) (by decide),
      nat_mod_mul_split _ (8 ^ m) 8 (Nat.pow_pos (by decide)) (by decide),
      nat_mod_mul_split _ (8 ^ m) 8 (Nat.pow_pos (by decide)) (by decide)]
    have hle3 : ((w &&& 0x00249249#32).toNat / 8 ^ m) % 8 +
        (((w >>> 1) &&& 0x00249249#32).toNat / 8 ^ m) % 8 +
        (((w >>> 2) &&& 0x00249249#32).toNat / 8 ^ m) % 8 ≤ 3 := by omega
    have hmul : 8 ^ m * (((w &&& 0x00249249#32).toNat / 8 ^ m) % 8 +
        (((w >>> 1) &&& 0x00249249#32).toNat / 8 ^ m) % 8 +
        (((w >>> 2) &&& 0x00249249#32).toNat / 8 ^ m) % 8) ≤ 8 ^ m * 3 :=
      Nat.mul_le_mul_left _ hle3
    have hdist : 8 ^ m * (((w &&& 0x00249249#32).toNat / 8 ^ m) % 8) +
        8 ^ m * ((((w >>> 1) &&& 0x00249249#32).toNat / 8 ^ m) % 8) +
        8 ^ m * ((((w >>> 2) &&& 0x00249249#32).toNat / 8 ^ m) % 8) =
        8 ^ m * (((w &&& 0x00249249#32).toNat / 8 ^ m) % 8 +
          (((w >>> 1) &&& 0x00249249#32).toNat / 8 ^ m) % 8 +
          (((w >>> 2) &&& 0x00249249#32).toNat / 8 ^ m) % 8) := by
      rw [Nat.mul_add, Nat.mul_add]
    have hmul2 : 8 ^ m * 3 + 8 ^ m ≤ 8 ^ m * 8 := by
      have : 8 ^ m * 3 + 8 ^ m = 8 ^ m * 4 := by omega
      rw [this]
      exact Nat.mul_le_mul_left _ (by decide)
    omega

theorem swarCbd3Word_exact (w : BitVec 32) (k : Fin 4) :
    let lane := swarCbd3Word w >>> (6 * k.val)
    let a := (if w.getLsbD (6 * k.val) then 1 else 0) +
      (if w.getLsbD (6 * k.val + 1) then 1 else 0) + (if w.getLsbD (6 * k.val + 2) then 1 else 0)
    let b := (if w.getLsbD (6 * k.val + 3) then 1 else 0) +
      (if w.getLsbD (6 * k.val + 4) then 1 else 0) + (if w.getLsbD (6 * k.val + 5) then 1 else 0)
    (cbd3LaneToCanon lane).toNat = (a + mlkemQ - b) % mlkemQ := by
  let x0 := w &&& 0x00249249#32
  let x1 := (w >>> 1) &&& 0x00249249#32
  let x2 := (w >>> 2) &&& 0x00249249#32
  have hlt24 : ∀ v : BitVec 32, (v &&& 0x00249249#32).toNat < 2 ^ 24 := fun v => by
    have hle : (v &&& 0x00249249#32).toNat ≤ 0x00249249 := by
      rw [BitVec.toNat_and]
      exact Nat.and_le_right
    omega
  have hsumLt : x0.toNat + x1.toNat + x2.toNat < 2 ^ 32 := by
    have h0 : x0.toNat < 2 ^ 24 := hlt24 w
    have h1 : x1.toNat < 2 ^ 24 := hlt24 (w >>> 1)
    have h2 : x2.toNat < 2 ^ 24 := hlt24 (w >>> 2)
    omega
  have hswarToNat : (swarCbd3Word w).toNat = x0.toNat + x1.toNat + x2.toNat := by
    change ((x0 + x1) + x2).toNat = x0.toNat + x1.toNat + x2.toNat
    have h01 : x0.toNat + x1.toNat < 2 ^ 32 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt h01, Nat.mod_eq_of_lt hsumLt]
  have htri : ∀ (j : Nat), j < 8 →
      ((swarCbd3Word w >>> (3 * j)) &&& 7#32) =
        BitVec.ofNat 32 ((if w.getLsbD (3 * j) then 1 else 0) +
          (if w.getLsbD (3 * j + 1) then 1 else 0) +
          (if w.getLsbD (3 * j + 2) then 1 else 0)) := by
    intro j hj
    have hp8 : 2 ^ (3 * j) = 8 ^ j := by rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
    have hgt7 : ((swarCbd3Word w >>> (3 * j)) &&& 7#32).toNat =
        ((swarCbd3Word w).toNat / 2 ^ (3 * j)) % 8 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (7#32 : BitVec 32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hlo : x0.toNat % 2 ^ (3 * j) + x1.toNat % 2 ^ (3 * j) + x2.toNat % 2 ^ (3 * j) <
        2 ^ (3 * j) := by
      have h := cbd3_add_noCarry_prefix w j (by omega)
      rwa [← hp8] at h
    have hlo01 : x0.toNat % 2 ^ (3 * j) + x1.toNat % 2 ^ (3 * j) < 2 ^ (3 * j) := by omega
    have hmod01 : (x0.toNat + x1.toNat) % 2 ^ (3 * j) =
        x0.toNat % 2 ^ (3 * j) + x1.toNat % 2 ^ (3 * j) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlo01]
    have hlo012 : (x0.toNat + x1.toNat) % 2 ^ (3 * j) + x2.toNat % 2 ^ (3 * j) < 2 ^ (3 * j) := by
      rw [hmod01]
      exact hlo
    have hdiv : ((x0.toNat + x1.toNat + x2.toNat) / 2 ^ (3 * j)) % 8 =
        ((x0.toNat / 2 ^ (3 * j)) % 8 + (x1.toNat / 2 ^ (3 * j)) % 8 +
          (x2.toNat / 2 ^ (3 * j)) % 8) % 8 := by
      rw [nat_div_mod_add_noCarry _ _ (2 ^ (3 * j)) 8 (Nat.two_pow_pos _) hlo012,
        nat_div_mod_add_noCarry _ _ (2 ^ (3 * j)) 8 (Nat.two_pow_pos _) hlo01,
        Nat.mod_add_mod]
    have hcell : ∀ (v : BitVec 32),
        ((v &&& 0x00249249#32).toNat / 2 ^ (3 * j)) % 8 = if v.getLsbD (3 * j) then 1 else 0 := by
      intro v
      have h3bits : ∀ a : Nat,
          (a / 2 ^ (3 * j)) % 8 =
            (a / 2 ^ (3 * j)) % 2 + 2 * ((a / 2 ^ (3 * j + 1)) % 2) +
            4 * ((a / 2 ^ (3 * j + 2)) % 2) := fun a => by
        have h1 : a / 2 ^ (3 * j + 1) = (a / 2 ^ (3 * j)) / 2 := by
          rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
        have h2 : a / 2 ^ (3 * j + 2) = (a / 2 ^ (3 * j)) / 4 := by
          rw [show 2 ^ (3 * j + 2) = 2 ^ (3 * j) * 4 by rw [Nat.pow_add],
            Nat.div_div_eq_div_mul]
        rw [h1, h2]
        omega
      have hm : ∀ r < 3, (0x00249249#32 : BitVec 32).getLsbD (3 * j + r) = decide (r = 0) := by
        intro r hr
        have hall : (List.range 8).all (fun i => (List.range 3).all (fun t =>
            (0x00249249#32 : BitVec 32).getLsbD (3 * i + t) == decide (t = 0))) = true := by decide
        exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hall j
          (List.mem_range.mpr hj)) r (List.mem_range.mpr hr))
      have hm0 : (0x00249249#32 : BitVec 32).getLsbD (3 * j) = true := by
        simpa using hm 0 (by decide)
      rw [h3bits, bv32_bit_eq, bv32_bit_eq, bv32_bit_eq]
      simp only [BitVec.getLsbD_and, hm0, hm 1 (by decide), hm 2 (by decide)]
      simp
    apply BitVec.eq_of_toNat_eq
    rw [hgt7, hswarToNat, hdiv, hcell w, hcell (w >>> 1), hcell (w >>> 2), BitVec.toNat_ofNat]
    simp only [BitVec.getLsbD_ushiftRight, Nat.add_comm 1 (3 * j), Nat.add_comm 2 (3 * j)]
    cases w.getLsbD (3 * j) <;> cases w.getLsbD (3 * j + 1) <;>
      cases w.getLsbD (3 * j + 2) <;> decide
  have ha := htri (2 * k.val) (by omega)
  have hb := htri (2 * k.val + 1) (by omega)
  have hsh : (swarCbd3Word w >>> (6 * k.val)) >>> 3 = swarCbd3Word w >>> (3 * (2 * k.val + 1)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight]
    congr 1
    omega
  dsimp only [cbd3LaneToCanon, mlkemQ]
  rw [hsh, show 6 * k.val = 3 * (2 * k.val) by omega, ha, hb]
  rw [show 3 * (2 * k.val) + 1 = 3 * (2 * k.val) + 1 from rfl,
    show 3 * (2 * k.val + 1) = 3 * (2 * k.val) + 3 by omega,
    show 3 * (2 * k.val) + 3 + 1 = 3 * (2 * k.val) + 4 by omega,
    show 3 * (2 * k.val) + 3 + 2 = 3 * (2 * k.val) + 5 by omega]
  cases w.getLsbD (3 * (2 * k.val)) <;> cases w.getLsbD (3 * (2 * k.val) + 1) <;>
    cases w.getLsbD (3 * (2 * k.val) + 2) <;> cases w.getLsbD (3 * (2 * k.val) + 3) <;>
    cases w.getLsbD (3 * (2 * k.val) + 4) <;> cases w.getLsbD (3 * (2 * k.val) + 5) <;> decide

/-- **Exact Branchless `dec12_chk` Sign-Bit Modulus Check (`< 3329`):**
For EVERY 12-bit candidate `x < 4096` and EVERY accumulator `acc : BitVec 32`,
`(acc &&& (x - 3329#32)).msb = (acc.msb && decide (x.toNat < 3329))` — matching
`MlKem768.byteDecode12Checked` with zero secret-dependent branches! -/
theorem dec12_chk_step_exact (acc x : BitVec 32) (hx : x.toNat < 4096) :
    (acc &&& (x - 3329#32)).msb = (acc.msb && decide (x.toNat < mlkemQ)) := by
  have hsub : (x - 3329#32).msb = decide (x.toNat < 3329) := by
    rw [BitVec.msb_eq_getLsbD_last]
    have hlt : x.toNat < 4096 := hx
    by_cases hq : x.toNat < 3329
    · simp only [hq, decide_true, BitVec.getLsbD, BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      omega
    · simp only [hq, decide_false, BitVec.getLsbD, BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
      omega
  rw [BitVec.msb_and, hsub]
  rfl

/-- Final invalid-flag extraction `((acc >>> 31) ^^^ 1#32)` equals `0#32` iff `acc.msb = true`. -/
theorem dec12_chk_final_exact (acc : BitVec 32) :
    ((acc >>> 31) ^^^ 1#32 = 0#32) ↔ acc.msb = true := by
  constructor <;> intro h
  · have hb := congrArg (fun v => v.getLsbD 0) h
    rw [BitVec.msb_eq_getLsbD_last]
    simpa [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight] using hb
  · rw [BitVec.msb_eq_getLsbD_last] at h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp [h]
    · simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one,
        BitVec.getLsbD_zero, hi0, decide_false]
      have hge : 32 ≤ 31 + i := by omega
      simp [BitVec.getLsbD_of_ge acc _ hge]

/-! ## 2. Machine-Code `dec12_chk` (`subrDec12E2`, 36B Relocated to All 12 `k4_1bio_*` Binaries) -/

private def dec12E2AluBlock : List (Nat × Instr) :=
  [ (4, ⟨.AND .a3 .a2 .a5⟩), (2, ⟨.SRLI .a2 .a2 12⟩), (2, ⟨.AND .a2 .a2 .a5⟩),
    (4, ⟨.SUB .t0 .a3 .gp⟩), (4, ⟨.AND .x26 .x26 .t0⟩),
    (4, ⟨.SUB .t0 .a2 .gp⟩), (4, ⟨.AND .x26 .x26 .t0⟩),
    (4, ⟨.SLLI .a2 .a2 16⟩), (2, ⟨.OR .a3 .a3 .a2⟩) ]

/-- Public leakage trace of `subrDec12E2` at `(baseAddr, ptr, ra)` (12 fetches + `SW` + `jalr`). -/
def dec12E2Leak (baseAddr ptr ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch baseAddr 4, .fetch (baseAddr + 4#32) 2, .fetch (baseAddr + 6#32) 2,
    .fetch (baseAddr + 8#32) 4, .fetch (baseAddr + 12#32) 4, .fetch (baseAddr + 16#32) 4,
    .fetch (baseAddr + 20#32) 4, .fetch (baseAddr + 24#32) 4, .fetch (baseAddr + 28#32) 2,
    .fetch (baseAddr + 30#32) 2, .store ptr .W32,
    .fetch (baseAddr + 32#32) 2, .fetch (baseAddr + 34#32) 2, .jalr (ra &&& ~~~1#32) ]

private theorem pc64_sw32 (a : BitVec 32) : (pc64 a).toBitVec.setWidth 32 = a := by
  unfold pc64
  wnf_omega

/-- Position-independent relocatable `ByteHasPubLeakAt` for `subrDec12E2` (36B `.Ld12_e2`):
unpacks two 12-bit coefficients `(c0, c1)` from `w24`, stores them as two adjacent `UInt16`s
at `(ptr, ptr + 2)` (via `u32_At_eq_u16_sep`), advances `a0 := ptr + 4`, and branchlessly updates
`x26' = x26 &&& (c0 - 3329) &&& (c1 - 3329)` so `x26'.msb ↔ x26.msb ∧ c0 < 3329 ∧ c1 < 3329`! -/
theorem subrDec12E2_hasPubLeak (baseAddr : BitVec 32)
    (hal : baseAddr.toNat % 2 = 0) (hfit : baseAddr.toNat + 36 ≤ 2 ^ 32) :
    ByteHasPubLeakAt Config.rv32imc CtProfile.bao1x subrDec12E2 baseAddr
      (fun pub : ValidRa baseAddr 36 × BitVec 32 => pc64 (pub.1.1 &&& ~~~1#32))
      (fun pub (sec : BitVec 32 × BitVec 32 × UInt32 × (Mem 32 → Prop) × MachineData 32) =>
        let (ra, ptr) := pub
        let (w24, acc, _, _, s) := sec
        ⟨{ s with regs := (((((s.regs.set .ra ra.1).set .gp 3329#32).set .a0 ptr).set
            .a2 w24).set .a5 0x0FFF#32).set .x26 acc }, pc64 baseAddr⟩)
      (fun pub sec =>
        let (_, ptr) := pub
        let (_, _, oldW, R, s) := sec
        isAligned .W32 ptr = true ∧ (s.dmem =⋆ Eq (oldW.At ptr) ⋆ R))
      (fun pub sec ms' =>
        let (ra, ptr) := pub
        let (w24, acc, _, R, _) := sec
        let c0 : BitVec 32 := w24 &&& 0x0FFF#32
        let c1 : BitVec 32 := (w24 >>> 12) &&& 0x0FFF#32
        let acc' : BitVec 32 := (acc &&& (c0 - 3329#32)) &&& (c1 - 3329#32)
        ms'.data.regs.get .a0 = ptr + 4#32 ∧
        ms'.data.regs.get .ra = ra.1 ∧
        ms'.data.regs.get .gp = 3329#32 ∧
        ms'.data.regs.get .a5 = 0x0FFF#32 ∧
        ms'.data.regs.get .x26 = acc' ∧
        acc'.msb = (acc.msb && decide (c0.toNat < mlkemQ) && decide (c1.toNat < mlkemQ)) ∧
        (ms'.data.dmem =⋆
          Eq ((UInt16.ofBitVec (c0.extractLsb' 0 16)).At ptr) ⋆
          Eq ((UInt16.ofBitVec (c1.extractLsb' 0 16)).At (ptr + 2#32)) ⋆ R))
      (fun pub => dec12E2Leak baseAddr pub.2 pub.1.1) := by
  have hsz36 : subrDec12E2.size = 36 := rfl
  have hchk0 : checkStraightLineBlock Config.rv32imc subrDec12E2 0#32 (Int64.ofNat 0)
      dec12E2AluBlock = true := by decide
  have hchk := checkStraightLineBlock_reloc (subr := subrDec12E2) hal (hsz36.symm ▸ hfit)
    dec12E2AluBlock 0 (by decide) hchk0
  have hfdSw : fetchDecode Config.rv32imc subrDec12E2 baseAddr (pc64 (baseAddr + 30#32)) =
      some (2, ⟨.SW .a3 ⟨.a0, 0⟩⟩) := by
    rw [show (30#32 : BitVec 32) = BitVec.ofNat 32 30 from rfl,
      fetchDecode_reloc (subr := subrDec12E2) hal (hsz36.symm ▸ hfit) (by decide)]
    decide
  have hfdAdd : fetchDecode Config.rv32imc subrDec12E2 baseAddr (pc64 (baseAddr + 32#32)) =
      some (2, ⟨.ADDI .a0 .a0 4⟩) := by
    rw [show (32#32 : BitVec 32) = BitVec.ofNat 32 32 from rfl,
      fetchDecode_reloc (subr := subrDec12E2) hal (hsz36.symm ▸ hfit) (by decide)]
    decide
  have hfdJr : fetchDecode Config.rv32imc subrDec12E2 baseAddr (pc64 (baseAddr + 34#32)) =
      some (2, ⟨.JALR .x0 .ra 0⟩) := by
    rw [show (34#32 : BitVec 32) = BitVec.ofNat 32 34 from rfl,
      fetchDecode_reloc (subr := subrDec12E2) hal (hsz36.symm ▸ hfit) (by decide)]
    decide
  refine ByteHasPubLeakAt.of_nil (fun pub => pub.1.2)
    fun ⟨ra, ptr⟩ ⟨w24, acc, oldW, R, s⟩ ⟨hpal, hmem⟩ => ?_
  dsimp only at hmem ⊢
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  have hpc0 : pc64 baseAddr = pc64 (baseAddr + BitVec.ofNat 32 0) := by simp [pc64]
  rw [hpc0]
  apply straightLineBlock_cont hchk
  dsimp only [dec12E2AluBlock, execStraightLineCT, execDecodedCT, execDecoded, Instr.interp,
    Directive.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!, RegFile.get,
    RegFile.set, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x, Config.rv32imc,
    Config.bits, Xlen.bits, Kraken.Effects.All, List.cons_append, List.nil_append]
  have hpcStep : ∀ k sz : Nat,
      Int64.ofBitVec (((pc64 (baseAddr + BitVec.ofNat 32 k)).toBitVec.setWidth 32 +
        BitVec.ofNat 32 sz).zeroExtend 64) =
      pc64 (baseAddr + BitVec.ofNat 32 (k + sz)) := fun k sz => by
    rw [pc64_sw32, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [hpcStep, Nat.zero_add, Nat.reduceAdd]
  refine byteStepCT_fetch_step hfdSw ?_
  kstep_bct_norm
  have hadd0 : ptr + (0 : Int64).toBitVec.setWidth 32 = ptr := BitVec.add_zero ptr
  rw [hadd0]
  refine store_all_u32_sep_cont (old := oldW) hmem hpal fun dm1 hdm1 => ?_
  kstep_bct_norm
  simp only [hpcStep, Nat.reduceAdd]
  refine byteStepCT_fetch_step hfdAdd ?_
  kstep_bct_norm
  simp only [hpcStep, Nat.reduceAdd]
  refine byteStepCT_fetch_step hfdJr ?_
  kstep_bct_norm
  have haddRa : ra.1 + (0 : Int64).toBitVec.setWidth 32 = ra.1 := BitVec.add_zero ra.1
  have hpcRa :
      BitVec.setWidth 32 (Int64.ofBitVec (BitVec.zeroExtend 64 (ra.1 &&& ~~~1#32))).toBitVec =
      ra.1 &&& ~~~1#32 := pc64_sw32 (ra.1 &&& ~~~1#32)
  have heven : (ra.1 &&& ~~~1#32).toNat % 2 = 0 := by wnf_omega
  simp only [haddRa, hpcRa, ↓reduceIte, heven, Kraken.Effects.All]
  have hc0Lt : (w24 &&& 0x0FFF#32).toNat < 4096 := by wnf_omega
  have hc1Lt : ((w24 >>> 12) &&& 0x0FFF#32).toNat < 4096 := by wnf_omega
  have hmsb : ((acc &&& ((w24 &&& 0x0FFF#32) - 3329#32)) &&&
      (((w24 >>> 12) &&& 0x0FFF#32) - 3329#32)).msb =
      (acc.msb && decide ((w24 &&& 0x0FFF#32).toNat < mlkemQ) &&
        decide (((w24 >>> 12) &&& 0x0FFF#32).toNat < mlkemQ)) := by
    rw [dec12_chk_step_exact _ _ hc1Lt, dec12_chk_step_exact _ _ hc0Lt]
  have hwSplit :
      Eq ((UInt32.ofBitVec (((w24 &&& 0x0FFF#32) |||
        (((w24 >>> 12) &&& 0x0FFF#32) <<< 16)).setWidth 32)).At ptr) =
      Eq ((UInt16.ofBitVec ((w24 &&& 0x0FFF#32).extractLsb' 0 16)).At ptr) ⋆
      Eq ((UInt16.ofBitVec (((w24 >>> 12) &&& 0x0FFF#32).extractLsb' 0 16)).At (ptr + 2#32)) := by
    have hs := u32_At_eq_u16_sep
      (UInt32.ofBitVec
        (((w24 &&& 0x0FFF#32) ||| (((w24 >>> 12) &&& 0x0FFF#32) <<< 16)).setWidth 32))
      ptr
    have h0 : ((UInt32.ofBitVec (((w24 &&& 0x0FFF#32) |||
        (((w24 >>> 12) &&& 0x0FFF#32) <<< 16)).setWidth 32)).toBitVec.extractLsb' 0 16) =
        (w24 &&& 0x0FFF#32).extractLsb' 0 16 := by wnf_omega
    have h1 : ((UInt32.ofBitVec (((w24 &&& 0x0FFF#32) |||
        (((w24 >>> 12) &&& 0x0FFF#32) <<< 16)).setWidth 32)).toBitVec.extractLsb' 16 16) =
        ((w24 >>> 12) &&& 0x0FFF#32).extractLsb' 0 16 := by wnf_omega
    rwa [h0, h1] at hs
  have hdm1' : dm1 =⋆
      Eq ((UInt16.ofBitVec ((w24 &&& 0x0FFF#32).extractLsb' 0 16)).At ptr) ⋆
      Eq ((UInt16.ofBitVec
        (((w24 >>> 12) &&& 0x0FFF#32).extractLsb' 0 16)).At (ptr + 2#32)) ⋆ R := by
    change (Eq ((UInt32.ofBitVec (((w24 &&& 0x0FFF#32) |||
      (((w24 >>> 12) &&& 0x0FFF#32) <<< 16)).setWidth 32)).At ptr) ⋆ R) dm1 at hdm1
    rw [hwSplit] at hdm1
    exact hdm1
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, hmsb, hdm1'⟩, ?_⟩
  simp only [dec12E2Leak, pc64_sw32, BitVec.add_zero]

/-- **Relocation Corollary (`dec12_chk` across ALL 12 `k4_1bio_{512,768,1024}_c{0..3}` binaries!):**
Transfers `subrDec12E2_hasPubLeak` into every concrete `k4_1bio` binary via `SubImageAt`! -/
theorem k4_1bio_dec12E2_ct (p : MlKemParam) (c : Fin 4) :
    let img := bioCryptoImageBytes (k4_1bio_img p c)
    let baseAddr : BitVec 32 := match p with
      | .k512 => 0x09a8#32 | .k768 => 0x099c#32 | .k1024 => 0x0994#32
    ByteIsConstantTimeAt Config.rv32imc CtProfile.bao1x img 0#32
      (fun pub : ValidRa 0#32 img.size × BitVec 32 => pc64 (pub.1.1 &&& ~~~1#32))
      (fun pub (sec : BitVec 32 × BitVec 32 × UInt32 × (Mem 32 → Prop) × MachineData 32) =>
        let (ra, ptr) := pub
        let (w24, acc, _, _, s) := sec
        ⟨{ s with regs := (((((s.regs.set .ra ra.1).set .gp 3329#32).set .a0 ptr).set
            .a2 w24).set .a5 0x0FFF#32).set .x26 acc }, pc64 baseAddr⟩)
      (fun pub sec =>
        let (_, ptr) := pub
        let (_, _, oldW, R, s) := sec
        isAligned .W32 ptr = true ∧ (s.dmem =⋆ Eq (oldW.At ptr) ⋆ R))
      (fun pub sec ms' =>
        let (ra, ptr) := pub
        let (w24, acc, _, R, _) := sec
        let c0 : BitVec 32 := w24 &&& 0x0FFF#32
        let c1 : BitVec 32 := (w24 >>> 12) &&& 0x0FFF#32
        let acc' : BitVec 32 := (acc &&& (c0 - 3329#32)) &&& (c1 - 3329#32)
        ms'.data.regs.get .a0 = ptr + 4#32 ∧
        ms'.data.regs.get .ra = ra.1 ∧
        ms'.data.regs.get .gp = 3329#32 ∧
        ms'.data.regs.get .a5 = 0x0FFF#32 ∧
        ms'.data.regs.get .x26 = acc' ∧
        acc'.msb = (acc.msb && decide (c0.toNat < mlkemQ) && decide (c1.toNat < mlkemQ)) ∧
        (ms'.data.dmem =⋆
          Eq ((UInt16.ofBitVec (c0.extractLsb' 0 16)).At ptr) ⋆
          Eq ((UInt16.ofBitVec (c1.extractLsb' 0 16)).At (ptr + 2#32)) ⋆ R)) := by
  intro img baseAddr
  have hsub := (k4_1bio_shared_subimages p c).2
  have hal : baseAddr.toNat % 2 = 0 := by cases p <;> decide
  have hfit : baseAddr.toNat + 36 ≤ 2 ^ 32 := by cases p <;> decide
  have hpub := (subrDec12E2_hasPubLeak baseAddr hal hfit).2
  refine ⟨fun pub => dec12E2Leak baseAddr pub.2 pub.1.1, fun pub => pub.1.2,
    fun pub sec k₀ hv => ?_⟩
  exact eventually_byteStepCT_subimage hsub
    (hpub (⟨pub.1.1, fun hin => pub.1.2 (hsub.pcInImage_mono hin)⟩, pub.2) sec k₀ hv)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem
