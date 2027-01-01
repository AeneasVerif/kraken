/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.LimbGrind
public import LeanQbe.T.Logic.LimbGrindSyntax
public import Kraken.RISCV.Semantics
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.FeMulWin4Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384Math
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec

/-!
# Shared 32-Bit RV32IM Hardware Arithmetic & `@[fc_limb]` Bridge (`BioCrypto.LimbGrindExt`)

Centralizes the canonical 32-bit unsigned RV32IM carry/borrow/widening-multiply/MAC arithmetic
lemmas and wires `BioCrypto`'s 32-bit limb evaluators (`evalWords32`, `evalLimbs32`,
`P384.fe12Val`, `P384.limbsVal`) and cryptographic moduli (`p256`, `n256`, `p256Delta`, `kN`,
`p384`, `n384`, `R384`, `p25519`, `edL`) into `LeanQbe.T.LimbGrind`'s `@[fc_limb]` + `c0_limb`
automation:

1. **32-Bit Widening Multiply & Carry/Borrow Primitives:** `bv32_mulhu_exact`, `bv32_mul_exact`,
   `bv32_mulhu_le`, `bv32_add_toNat_of_lt`, `bv32_sub_toNat_of_le`, `bv32_add_carry_nat`,
   `bv32_add_carry_nat_left`, `bv32_adc_carry_nat`, `bv32_sub_borrow_nat`, `bv32_sbb_borrow_nat`.
2. **32-Bit MAC & 3-Limb Comba Accumulator Primitives:** `bv32_wmac0_exact`, `bv32_wmac_exact`,
   `bv32_wmac_lo_first_exact`, `bv32_mac3_exact`.
3. **`@[fc_limb]` Evaluator & Modulus Registrations:** `evalWords32_*`, `bio_evalLimbs32_*`,
   `p384_limbsVal_*`, `fe12Val_eq_evalRadix`, `fe12Val_eq_evalWords32`, plus `scoped fc_limb base`
   moduli.
4. **Compact `c0_limb` Self-Tests:** 1-line proofs closing multi-limb 32-bit carry, schoolbook
   WMAC, Comba 3-limb MAC, P-256 lazy-fold, and P-384 `fe12Val` obligations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.LimbGrindExt

open Kraken.RISCV
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.P384Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
open LeanQbe.T.Examples.Crypto.Ed25519

@[expose] public section

/-! ## 1. 32-Bit Unsigned Add / Sub / Multiply Primitives -/

theorem bv32_add_toNat_of_lt {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  omega

private theorem bv32_add3_toNat_of_lt {a b c : BitVec 32}
    (h : a.toNat + b.toNat + c.toNat < 2 ^ 32) :
    (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
  have h1 := bv32_add_toNat_of_lt (a := a) (b := b) (by omega)
  have h2 : (a + b).toNat + c.toNat < 2 ^ 32 := by
    rw [h1]
    omega
  rw [bv32_add_toNat_of_lt h2, h1]

theorem bv32_sub_toNat_of_le {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt
  rw [BitVec.toNat_sub]
  omega

theorem bv32_prod_le (a b : BitVec 32) :
    a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (Nat.le_sub_one_of_lt a.isLt) (Nat.le_sub_one_of_lt b.isLt)

/-- Exact quotient semantics of RV32M `mulhu`:
`(rvMulhu a b).toNat = (a.toNat * b.toNat) / 2^32`. -/
theorem bv32_mulhu_exact (a b : BitVec 32) :
    (rvMulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
  unfold rvMulhu
  have ha := a.isLt
  have hb := b.isLt
  have hprod := bv32_prod_le a b
  have h64 : a.toNat * b.toNat < 2 ^ 64 := by omega
  have hdiv : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  change (((a.setWidth 64).toNat * (b.setWidth 64).toNat % 2 ^ 64) >>> 32) % 2 ^ 32 =
    a.toNat * b.toNat / 2 ^ 32
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt h64, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]

/-- Exact 64-bit widening multiply identity for RV32M `mul` + `mulhu`. -/
theorem bv32_mul_exact (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, bv32_mulhu_exact, Nat.mod_add_div]

theorem bv32_mulhu_le (a b : BitVec 32) : (rvMulhu a b).toNat ≤ 2 ^ 32 - 2 := by
  rw [bv32_mulhu_exact]
  have hprod := bv32_prod_le a b
  omega

/-- RV32I carry-producing addition (`add s, a, b; sltu c, s, b`). -/
theorem bv32_add_carry_nat (a b : BitVec 32) :
    let s := a + b
    let c : BitVec 32 := cond (s.ult b) 1#32 0#32
    s.toNat + 2 ^ 32 * c.toNat = a.toNat + b.toNat ∧ c.toNat ≤ 1 := by
  have h := u32_add_carry_spec b a
  rw [BitVec.add_comm, Nat.add_comm b.toNat] at h
  simpa only [Bool.cond_eq_ite] using h

/-- RV32I carry-producing addition comparing against the left operand (`sltu c, s, a`). -/
theorem bv32_add_carry_nat_left (a b : BitVec 32) :
    let s := a + b
    let c : BitVec 32 := cond (s.ult a) 1#32 0#32
    s.toNat + 2 ^ 32 * c.toNat = a.toNat + b.toNat ∧ c.toNat ≤ 1 := by
  simpa only [Bool.cond_eq_ite] using u32_add_carry_spec a b

/-- RV32I add-with-carry (`cin ≤ 1`) producing exact sum and carry-out `cout ≤ 1`. -/
theorem bv32_adc_carry_nat (a b cin : BitVec 32) (hcin : cin.toNat ≤ 1) :
    let t := a + b
    let c1 : BitVec 32 := cond (t.ult a) 1#32 0#32
    let s := t + cin
    let c2 : BitVec 32 := cond (s.ult t) 1#32 0#32
    let cout := c1 + c2
    s.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + cin.toNat ∧ cout.toNat ≤ 1 := by
  simpa only [Bool.cond_eq_ite] using u32_adc_carry_spec a b cin hcin

/-- RV32I borrow-producing subtraction (`sub d, a, b; sltu bor, a, b`). -/
theorem bv32_sub_borrow_nat (a b : BitVec 32) :
    let d := a - b
    let bor : BitVec 32 := cond (a.ult b) 1#32 0#32
    d.toNat + b.toNat = a.toNat + 2 ^ 32 * bor.toNat ∧ bor.toNat ≤ 1 := by
  simpa only [Bool.cond_eq_ite] using u32_sub_borrow_spec a b

/-- RV32I subtract-with-borrow (`bin ≤ 1`) producing exact difference and borrow-out `bout ≤ 1`. -/
theorem bv32_sbb_borrow_nat (a b bin : BitVec 32) (hbin : bin.toNat ≤ 1) :
    let t := a - b
    let b1 : BitVec 32 := cond (a.ult b) 1#32 0#32
    let d := t - bin
    let b2 : BitVec 32 := cond (t.ult bin) 1#32 0#32
    let bout := b1 + b2
    d.toNat + b.toNat + bin.toNat = a.toNat + 2 ^ 32 * bout.toNat ∧ bout.toNat ≤ 1 := by
  have ⟨h1, hb1⟩ := bv32_sub_borrow_nat a b
  have ⟨h2, hb2⟩ := bv32_sub_borrow_nat (a - b) bin
  have ha := a.isLt
  have hb := b.isLt
  have hd := (a - b - bin).isLt
  have hbout := bv32_add_toNat_of_lt (a := cond (a.ult b) 1#32 0#32)
    (b := cond ((a - b).ult bin) 1#32 0#32) (by omega)
  dsimp only
  rw [hbout]
  constructor
  · omega
  · omega

/-! ## 2. 32-Bit Widening Multiply-Accumulate (`wmac0`, `wmac`, `mac3`) -/

/-- Zero-carry-in widening MAC (`w + ai * y`): exact 64-bit identity with zero carry overflow. -/
theorem bv32_wmac0_exact (w ai y : BitVec 32) :
    let pLo := ai * y
    let pHi := rvMulhu ai y
    let w' := w + pLo
    let cOut := pHi + cond (w'.ult pLo) 1#32 0#32
    w'.toNat + 2 ^ 32 * cOut.toNat = w.toNat + ai.toNat * y.toNat := by
  have hm := bv32_mul_exact ai y
  have hhi := bv32_mulhu_le ai y
  have ⟨hc, hcb⟩ := bv32_add_carry_nat w (ai * y)
  have hcOut := bv32_add_toNat_of_lt (a := rvMulhu ai y)
    (b := cond ((w + ai * y).ult (ai * y)) 1#32 0#32) (by omega)
  dsimp only at hc hcb ⊢
  rw [hcOut]
  omega

/-- Full RV32M widening MAC (`w + ai * y + cin`, adding `cin` to `pLo` first): exact 64-bit
identity with zero carry overflow (`pHi + k1 + k2 < 2^32`). -/
theorem bv32_wmac_exact (w ai y cin : BitVec 32) :
    let pLo := ai * y
    let pHi := rvMulhu ai y
    let s1 := pLo + cin
    let w' := w + s1
    let k1 := cond (s1.ult cin) 1#32 0#32
    let k2 := cond (w'.ult s1) 1#32 0#32
    let cOut := pHi + k1 + k2
    w'.toNat + 2 ^ 32 * cOut.toNat = ai.toNat * y.toNat + w.toNat + cin.toNat := by
  have hm := bv32_mul_exact ai y
  have hhi := bv32_mulhu_le ai y
  have ⟨hc1, hcb1⟩ := bv32_add_carry_nat (ai * y) cin
  have ⟨hc2, hcb2⟩ := bv32_add_carry_nat w (ai * y + cin)
  dsimp only at hc1 hcb1 hc2 hcb2 ⊢
  have hw := w.isLt
  have hcin := cin.isLt
  have hprod := bv32_prod_le ai y
  have hcOut := bv32_add3_toNat_of_lt (a := rvMulhu ai y)
    (b := cond ((ai * y + cin).ult cin) 1#32 0#32)
    (c := cond ((w + (ai * y + cin)).ult (ai * y + cin)) 1#32 0#32) (by omega)
  rw [hcOut]
  omega

/-- Full RV32M widening MAC adding `w + pLo` first then `+ cin`: exact 64-bit identity. -/
theorem bv32_wmac_lo_first_exact (w ai y cin : BitVec 32) :
    let pLo := ai * y
    let pHi := rvMulhu ai y
    let w1 := w + pLo
    let k1 := cond (w1.ult pLo) 1#32 0#32
    let w2 := w1 + cin
    let k2 := cond (w2.ult cin) 1#32 0#32
    let cOut := pHi + k1 + k2
    w2.toNat + 2 ^ 32 * cOut.toNat = w.toNat + ai.toNat * y.toNat + cin.toNat := by
  have hm := bv32_mul_exact ai y
  have hhi := bv32_mulhu_le ai y
  have ⟨hc1, hcb1⟩ := bv32_add_carry_nat w (ai * y)
  have ⟨hc2, hcb2⟩ := bv32_add_carry_nat (w + ai * y) cin
  dsimp only at hc1 hcb1 hc2 hcb2 ⊢
  have hw := w.isLt
  have hcin := cin.isLt
  have hprod := bv32_prod_le ai y
  have hcOut := bv32_add3_toNat_of_lt (a := rvMulhu ai y)
    (b := cond ((w + ai * y).ult (ai * y)) 1#32 0#32)
    (c := cond ((w + ai * y + cin).ult cin) 1#32 0#32) (by omega)
  rw [hcOut]
  omega

/-- 3-limb Comba 96-bit RV32M accumulator MAC (`(c0, c1, c2) + a * b`):
exact 96-bit identity and top-limb increment bound `s2.toNat ≤ c2.toNat + 1`. -/
theorem bv32_mac3_exact (c0 c1 c2 a b : BitVec 32) (hc2 : c2.toNat + 1 < 2 ^ 32) :
    let pLo := a * b
    let pHi := rvMulhu a b
    let s0 := c0 + pLo
    let k0 := cond (s0.ult pLo) 1#32 0#32
    let t1 := c1 + pHi
    let k1a := cond (t1.ult pHi) 1#32 0#32
    let s1 := t1 + k0
    let k1b := cond (s1.ult k0) 1#32 0#32
    let s2 := c2 + k1a + k1b
    s0.toNat + 2 ^ 32 * s1.toNat + 2 ^ 64 * s2.toNat =
      c0.toNat + 2 ^ 32 * c1.toNat + 2 ^ 64 * c2.toNat + a.toNat * b.toNat ∧
    s2.toNat ≤ c2.toNat + 1 := by
  have hm := bv32_mul_exact a b
  have hhi := bv32_mulhu_le a b
  have ⟨h0, hk0⟩ := bv32_add_carry_nat c0 (a * b)
  have ⟨h1a, hk1a⟩ := bv32_add_carry_nat c1 (rvMulhu a b)
  have ⟨h1b, hk1b⟩ :=
    bv32_add_carry_nat (c1 + rvMulhu a b) (cond ((c0 + a * b).ult (a * b)) 1#32 0#32)
  dsimp only at h0 hk0 h1a hk1a h1b hk1b ⊢
  have hc1 := c1.isLt
  have hs1 := (c1 + rvMulhu a b + cond ((c0 + a * b).ult (a * b)) 1#32 0#32).isLt
  have hs2 := bv32_add3_toNat_of_lt (a := c2)
    (b := cond ((c1 + rvMulhu a b).ult (rvMulhu a b)) 1#32 0#32)
    (c := cond ((c1 + rvMulhu a b + cond ((c0 + a * b).ult (a * b)) 1#32 0#32).ult
      (cond ((c0 + a * b).ult (a * b)) 1#32 0#32)) 1#32 0#32) (by omega)
  rw [hs2]
  exact ⟨by omega, by omega⟩

/-! ## 3. `@[fc_limb]` Registrations for `BioCrypto` Limb Evaluators & Moduli -/

@[fc_limb rw] theorem evalWords32_nil : evalWords32 [] = 0 := rfl

@[fc_limb rw] theorem evalWords32_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    evalWords32 (w :: ws) = w.toNat + 2 ^ 32 * evalWords32 ws := rfl

@[fc_limb rw] theorem evalWords32_singleton (w : BitVec 32) :
    evalWords32 [w] = w.toNat := by
  simp [evalWords32_cons, evalWords32_nil]

@[fc_limb rw] theorem evalWords32_append (xs ys : List (BitVec 32)) :
    evalWords32 (xs ++ ys) = evalWords32 xs + 2 ^ (32 * xs.length) * evalWords32 ys :=
  KrakenKit.evalWords32_append xs ys

@[fc_limb rw] theorem evalWords32_snoc (xs : List (BitVec 32)) (x : BitVec 32) :
    evalWords32 (xs ++ [x]) = evalWords32 xs + 2 ^ (32 * xs.length) * x.toNat := by
  rw [evalWords32_append, evalWords32_singleton]

theorem evalWords32_eq_evalRadix (ws : List (BitVec 32)) :
    evalWords32 ws = evalRadix (2 ^ 32) (ws.map BitVec.toNat) := rfl

@[fc_limb rw] theorem bio_evalLimbs32_nil : evalLimbs32 [] = 0 := rfl

@[fc_limb rw] theorem bio_evalLimbs32_cons (x : Nat) (xs : List Nat) :
    evalLimbs32 (x :: xs) = x + 2 ^ 32 * evalLimbs32 xs := rfl

@[fc_limb rw] theorem bio_evalLimbs32_singleton (x : Nat) :
    evalLimbs32 [x] = x := by
  simp [bio_evalLimbs32_cons, bio_evalLimbs32_nil]

@[fc_limb rw] theorem bio_evalLimbs32_append (xs ys : List Nat) :
    evalLimbs32 (xs ++ ys) = evalLimbs32 xs + 2 ^ (32 * xs.length) * evalLimbs32 ys :=
  BioCrypto.evalLimbs32_append xs ys

@[fc_limb rw] theorem bio_evalLimbs32_snoc (xs : List Nat) (x : Nat) :
    evalLimbs32 (xs ++ [x]) = evalLimbs32 xs + 2 ^ (32 * xs.length) * x := by
  rw [bio_evalLimbs32_append, bio_evalLimbs32_singleton]

@[fc_limb rw] theorem bio_evalLimbs32_eq_evalRadix : ∀ xs : List Nat,
    evalLimbs32 xs = evalRadix (2 ^ 32) xs
  | [] => rfl
  | x :: xs => by
    simp only [evalLimbs32, evalRadix, bio_evalLimbs32_eq_evalRadix xs]

@[fc_limb rw] theorem p384_limbsVal_zero (f : Nat → BitVec 32) :
    P384.limbsVal f 0 = 0 := rfl

@[fc_limb rw] theorem p384_limbsVal_succ (f : Nat → BitVec 32) (k : Nat) :
    P384.limbsVal f (k + 1) = P384.limbsVal f k + (f k).toNat * 2 ^ (32 * k) := rfl

theorem p384_limbsVal_eq_evalWords32 (f : Nat → BitVec 32) :
    ∀ k, P384.limbsVal f k = evalWords32 ((List.range k).map f)
  | 0 => rfl
  | k + 1 => by
    rw [P384.limbsVal, List.range_succ, List.map_append, List.map_singleton,
      evalWords32_snoc, List.length_map, List.length_range,
      p384_limbsVal_eq_evalWords32 f k, Nat.mul_comm]

theorem fe12Val_eq_evalWords32 (a : P384.Fe12) :
    P384.fe12Val a =
      evalWords32 [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11] := by
  rw [P384.fe12Val, p384_limbsVal_eq_evalWords32]
  rfl

@[fc_limb rw] theorem fe12Val_eq_evalRadix (a : P384.Fe12) :
    P384.fe12Val a =
      evalRadix (2 ^ 32)
        [(a 0).toNat, (a 1).toNat, (a 2).toNat, (a 3).toNat,
         (a 4).toNat, (a 5).toNat, (a 6).toNat, (a 7).toNat,
         (a 8).toNat, (a 9).toNat, (a 10).toNat, (a 11).toNat] := by
  rw [fe12Val_eq_evalWords32, evalWords32_eq_evalRadix]
  rfl

attribute [scoped fc_limb base]
  P256.p256 P256.n256 P256.p256Delta P256.kN P256.p256R P256.p256RInv P256.n256RInv
  FiatCrypto.P384Ecc.p384 FiatCrypto.P384Ecc.n384 FiatCrypto.P384Ecc.R384
  FiatCrypto.P384Ecc.p384RInv P384.n384RInv
  p25519 edL

/-! ## 4. Compact `c0_limb` Self-Tests (1-Line Closures) -/

/-- 4-limb 32-bit ripple-carry addition over `evalWords32` closed in 1 line by `c0_limb`. -/
theorem selftest_add4_evalWords32
    {a0 a1 a2 a3 b0 b1 b2 b3 s0 s1 s2 s3 c1 c2 c3 c4 : BitVec 32}
    (h0 : s0.toNat + 2 ^ 32 * c1.toNat = a0.toNat + b0.toNat)
    (h1 : s1.toNat + 2 ^ 32 * c2.toNat = a1.toNat + b1.toNat + c1.toNat)
    (h2 : s2.toNat + 2 ^ 32 * c3.toNat = a2.toNat + b2.toNat + c2.toNat)
    (h3 : s3.toNat + 2 ^ 32 * c4.toNat = a3.toNat + b3.toNat + c3.toNat) :
    evalWords32 [s0, s1, s2, s3] + 2 ^ 128 * c4.toNat =
      evalWords32 [a0, a1, a2, a3] + evalWords32 [b0, b1, b2, b3] := by
  c0_limb

/-- 4-limb schoolbook WMAC row (`evalWords32 [a0..a3] * y + evalWords32 [w0..w3]`) closed in 1 line
by `c0_limb`. -/
theorem selftest_wmac4_row_evalWords32
    {a0 a1 a2 a3 w0 w1 w2 w3 r0 r1 r2 r3 c1 c2 c3 c4 y : BitVec 32}
    (h0 : r0.toNat + 2 ^ 32 * c1.toNat = w0.toNat + a0.toNat * y.toNat)
    (h1 : r1.toNat + 2 ^ 32 * c2.toNat = a1.toNat * y.toNat + w1.toNat + c1.toNat)
    (h2 : r2.toNat + 2 ^ 32 * c3.toNat = a2.toNat * y.toNat + w2.toNat + c2.toNat)
    (h3 : r3.toNat + 2 ^ 32 * c4.toNat = a3.toNat * y.toNat + w3.toNat + c3.toNat) :
    evalWords32 [r0, r1, r2, r3] + 2 ^ 128 * c4.toNat =
      evalWords32 [w0, w1, w2, w3] + evalWords32 [a0, a1, a2, a3] * y.toNat := by
  c0_limb

/-- 2-step Comba 96-bit MAC column (`bv32_mac3_exact`) closed in 1 line by `c0_limb`. -/
theorem selftest_mac3_two_steps
    {c0 c1 c2 d0 d1 d2 e0 e1 e2 a0 b0 a1 b1 : BitVec 32}
    (h1 : d0.toNat + 2 ^ 32 * d1.toNat + 2 ^ 64 * d2.toNat =
      c0.toNat + 2 ^ 32 * c1.toNat + 2 ^ 64 * c2.toNat + a0.toNat * b0.toNat)
    (h2 : e0.toNat + 2 ^ 32 * e1.toNat + 2 ^ 64 * e2.toNat =
      d0.toNat + 2 ^ 32 * d1.toNat + 2 ^ 64 * d2.toNat + a1.toNat * b1.toNat) :
    evalWords32 [e0, e1, e2] =
      evalWords32 [c0, c1, c2] + a0.toNat * b0.toNat + a1.toNat * b1.toNat := by
  c0_limb

/-- P-256 lazy-fold identity (`U + 2^256 * k = A + B` with `p256 + p256Delta = 2^256`) closed in
1 line by `c0_limb`. -/
theorem selftest_p256_lazy_fold {u a b k : Nat}
    (hfold : u + 2 ^ 256 * k = a + b)
    (hp : P256.p256 + P256.p256Delta = 2 ^ 256) :
    u + P256.p256Delta * k + P256.p256 * k = a + b := by
  c0_limb

/-- P-384 `fe12Val` 12-limb split at the low/high 6-limb boundary closed in 1 line by `c0_limb`. -/
theorem selftest_p384_fe12Val_split (a : P384.Fe12) :
    P384.fe12Val a =
      evalWords32 [a 0, a 1, a 2, a 3, a 4, a 5] +
        2 ^ 192 * evalWords32 [a 6, a 7, a 8, a 9, a 10, a 11] := by
  c0_limb

/-- 4-limb `win4Step` multiply-accumulate row over `BioCrypto.evalLimbs32` closed in 1 line by
`c0_limb`. -/
theorem selftest_win4Step_evalLimbs32
    {a0 a1 a2 a3 w0 w1 w2 w3 u0 u1 u2 u3 out c0 c1 c2 bj prev : Nat}
    (h0 : out + 2 ^ 32 * c0 = a0 * bj + prev + w0)
    (h1 : u0 + 2 ^ 32 * c1 = a1 * bj + w1 + c0)
    (h2 : u1 + 2 ^ 32 * c2 = a2 * bj + w2 + c1)
    (h3 : u2 + 2 ^ 32 * u3 = a3 * bj + w3 + c2) :
    out + 2 ^ 32 * evalLimbs32 [u0, u1, u2, u3] =
      evalLimbs32 [a0, a1, a2, a3] * bj + prev + evalLimbs32 [w0, w1, w2, w3] := by
  c0_limb

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.LimbGrindExt
