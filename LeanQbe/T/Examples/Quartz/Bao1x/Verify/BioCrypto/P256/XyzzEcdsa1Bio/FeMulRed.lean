/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FeMulPass
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared 4-Limb P-256 Montgomery Reduction `.Le14_mont_red4` (`P256.XyzzEcdsa1Bio.FeMulRed`)

Exact `XyzzRun` contract and radix-`2^32` algebraic correctness for `.Le14_mont_red4`
(`0x02d4..0x03cc`, `84` steps) in `p256_1core_xyzz_ecdsa`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. 7-Chunk Instruction Blocks & Certificates (`0x02d4..0x03cc`, `84` steps) -/

noncomputable def montRed4S1Steps : List (Nat × XyzzFastOp) :=
  [ (2, .fifoPop .x8 0), (2, .fifoPop .x9 0), (4, .fifoPop .x3 0)
  , (4, .addFifoPop .x4 .x8 0), (4, .sltu .x1 .x4 .x8)
  , (4, .addFifoPop .x13 .x9 0), (4, .sltu .x14 .x13 .x9)
  , (2, .add .x13 .x13 .x1), (2, .fifoPush 0 .x13)
  , (4, .sltu .x1 .x13 .x1), (4, .add .x1 .x1 .x14) ]

noncomputable def montRed4S2Steps : List (Nat × XyzzFastOp) :=
  [ (4, .addFifoPop .x13 .x3 0), (4, .sltu .x14 .x13 .x3)
  , (2, .add .x13 .x13 .x1), (2, .fifoPush 0 .x13)
  , (4, .sltu .x1 .x13 .x1), (4, .add .x1 .x1 .x14)
  , (4, .addFifoPop .x13 .x4 0), (4, .sltu .x14 .x13 .x4)
  , (4, .add .x13 .x13 .x8), (4, .sltu .x15 .x13 .x8)
  , (2, .add .x14 .x14 .x15), (2, .add .x13 .x13 .x1)
  , (4, .sltu .x1 .x13 .x1), (2, .fifoPush 0 .x13), (2, .add .x1 .x1 .x14) ]

noncomputable def montRed4S3Steps : List (Nat × XyzzFastOp) :=
  [ (4, .fifoPop .x13 0), (4, .sub .x10 .x13 .x8), (4, .sltu .x15 .x13 .x8)
  , (4, .xori .x15 .x15 1#32), (4, .add .x10 .x10 .x9), (4, .sltu .x14 .x10 .x9)
  , (2, .add .x15 .x15 .x14), (2, .add .x10 .x10 .x1), (4, .sltu .x1 .x10 .x1)
  , (4, .xori .x13 .x9 0xffffffff#32), (2, .add .x1 .x1 .x15), (2, .add .x1 .x1 .x27)
  , (2, .fifoPush 0 .x10) ]

noncomputable def montRed4S4Steps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x5 .x5 .x1), (4, .sltu .x1 .x5 .x1)
  , (4, .add .x5 .x5 .x13), (4, .sltu .x14 .x5 .x13), (2, .add .x1 .x1 .x14)
  , (2, .add .x5 .x5 .x3), (4, .sltu .x14 .x5 .x3), (2, .add .x1 .x1 .x14)
  , (2, .add .x5 .x5 .x8), (4, .sltu .x14 .x5 .x8), (4, .xori .x13 .x3 0xffffffff#32)
  , (2, .add .x1 .x1 .x14), (2, .add .x6 .x6 .x1) ]

noncomputable def montRed4S5Steps : List (Nat × XyzzFastOp) :=
  [ (4, .sltu .x1 .x6 .x1), (2, .fifoPush 0 .x5), (2, .add .x6 .x6 .x13)
  , (4, .sltu .x14 .x6 .x13), (2, .add .x1 .x1 .x14), (2, .add .x6 .x6 .x4)
  , (4, .sltu .x14 .x6 .x4), (2, .add .x1 .x1 .x14), (2, .add .x6 .x6 .x9)
  , (4, .sltu .x14 .x6 .x9), (4, .xori .x13 .x4 0xffffffff#32), (2, .add .x1 .x1 .x14)
  , (2, .add .x7 .x7 .x1) ]

noncomputable def montRed4S6Steps : List (Nat × XyzzFastOp) :=
  [ (4, .sltu .x1 .x7 .x1), (2, .fifoPush 0 .x6)
  , (2, .add .x7 .x7 .x13), (4, .sltu .x14 .x7 .x13), (2, .add .x1 .x1 .x14)
  , (2, .add .x7 .x7 .x3), (4, .sltu .x14 .x7 .x3), (2, .add .x1 .x1 .x14)
  , (2, .add .x26 .x26 .x1) ]

noncomputable def montRed4S7Steps : List (Nat × XyzzFastOp) :=
  [ (4, .sltu .x1 .x26 .x1), (2, .fifoPush 0 .x7)
  , (2, .add .x26 .x26 .x4), (4, .sltu .x14 .x26 .x4), (4, .sltiu .x15 .x26 1#32)
  , (2, .add .x1 .x1 .x14), (2, .addi .x26 .x26 0xffffffff#32), (2, .fifoPush 0 .x26)
  , (2, .lw .x11 .x2 8#32), (4, .sub .x27 .x1 .x15) ]

private theorem montRed4S1_chk : checkXyzzBlock 0x02d4 montRed4S1Steps = true := by decide +kernel
private theorem montRed4S2_chk : checkXyzzBlock 0x02f8 montRed4S2Steps = true := by decide +kernel
private theorem montRed4S3_chk : checkXyzzBlock 0x0328 montRed4S3Steps = true := by decide +kernel
private theorem montRed4S4_chk : checkXyzzBlock 0x0352 montRed4S4Steps = true := by decide +kernel
private theorem montRed4S5_chk : checkXyzzBlock 0x0378 montRed4S5Steps = true := by decide +kernel
private theorem montRed4S6_chk : checkXyzzBlock 0x039c montRed4S6Steps = true := by decide +kernel
private theorem montRed4S7_chk : checkXyzzBlock 0x03b4 montRed4S7Steps = true := by decide +kernel

noncomputable def montRed4Pcs : List (BitVec 32) :=
  blockPcs 0x02d4 montRed4S1Steps ++ blockPcs 0x02f8 montRed4S2Steps ++
  blockPcs 0x0328 montRed4S3Steps ++ blockPcs 0x0352 montRed4S4Steps ++
  blockPcs 0x0378 montRed4S5Steps ++ blockPcs 0x039c montRed4S6Steps ++
  blockPcs 0x03b4 montRed4S7Steps

noncomputable def montRed4Obs (sp : BitVec 32) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  (blockPcs 0x02d4 montRed4S1Steps).map ns ++ (blockPcs 0x02f8 montRed4S2Steps).map ns ++
  (blockPcs 0x0328 montRed4S3Steps).map ns ++ (blockPcs 0x0352 montRed4S4Steps).map ns ++
  (blockPcs 0x0378 montRed4S5Steps).map ns ++ (blockPcs 0x039c montRed4S6Steps).map ns ++
  ((blockPcs 0x03b4 montRed4S7Steps).take 8).map ns ++
  [ { pc := 0x03ca#32
      memClass := classifyXyzzMemAccess (some (false, sp + 8#32, 4))
      status := some .stepped }
  , ns 0x03cc#32 ]

/-! ## 2. Pure Algebraic Model & Exact `montRed4` Identity -/

private theorem bv32_xori1_sub (x y : BitVec 32) :
    (x - y).toNat + ((if x < y then (1#32 : BitVec 32) else 0#32) ^^^ 1#32).toNat * 2 ^ 32 =
      x.toNat + 2 ^ 32 - y.toNat ∧
    ((if x < y then (1#32 : BitVec 32) else 0#32) ^^^ 1#32).toNat ≤ 1 := by
  have h := bv32_sub_borrow x y
  by_cases hlt : x < y
  · simp only [hlt, ↓reduceIte] at h ⊢
    have h0 : ((1#32 : BitVec 32) ^^^ 1#32).toNat = 0 := by decide
    rw [h0]; omega
  · simp only [hlt, ↓reduceIte] at h ⊢
    have h1 : ((0#32 : BitVec 32) ^^^ 1#32).toNat = 1 := by decide
    rw [h1]; omega

private theorem bv32_dec1_sltiu (x : BitVec 32) :
    (x + 0xffffffff#32).toNat + 1 =
      x.toNat + (if x < 1#32 then (1#32 : BitVec 32) else 0#32).toNat * 2 ^ 32 ∧
    (if x < 1#32 then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
  have hx := x.isLt
  have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by simp only [BitVec.toNat_ofNat]
  have h1 : (1#32 : BitVec 32).toNat = 1 := by simp only [BitVec.toNat_ofNat]
  have h0n : (0#32 : BitVec 32).toNat = 0 := by simp only [BitVec.toNat_ofNat]
  by_cases h0 : x.toNat = 0
  · have hlt : x < 1#32 := by rw [BitVec.lt_def, h0, h1]; omega
    have hite : (if x < 1#32 then (1#32 : BitVec 32) else 0#32) = 1#32 :=
      ite_eq_left_iff.mpr fun h => absurd hlt h
    rw [hite, BitVec.toNat_add, h0, hff, h1]
    omega
  · have hnlt : ¬ (x < 1#32) := by rw [BitVec.lt_def, h1]; omega
    have hite : (if x < 1#32 then (1#32 : BitVec 32) else 0#32) = 0#32 :=
      ite_eq_right_iff.mpr fun h => absurd h hnlt
    rw [hite, BitVec.toNat_add, hff, h0n]
    omega

private theorem bv32_sum_small2 {a b : BitVec 32} (ha : a.toNat ≤ 8) (hb : b.toNat ≤ 8) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Relational Algebraic Identity for `.Le14_mont_red4` -/

private theorem montRed4_poly_int
    {s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 w8 q3 rc3 w0 rc4 w1 rc5 w2 rc6 w3 rc7 w4 rc8 w5 rc9
      w6 rc10 w7 c11 b11 : Int}
    (hL3 : q3 + rc3 * 2 ^ 32 = s0 + s3)
    (hL4 : w0 + rc4 * 2 ^ 32 = s1 + s4 + rc3)
    (hL5 : w1 + rc5 * 2 ^ 32 = s2 + s5 + rc4)
    (hL6 : w2 + rc6 * 2 ^ 32 = q3 + s6 + s0 + rc5)
    (hL7 : w3 + rc7 * 2 ^ 32 = s7 + 2 ^ 32 - s0 + s1 + rc6 + w8 * 2 ^ 32)
    (hL8 : w4 + rc8 * 2 ^ 32 = t0 + rc7 + (2 ^ 32 - 1 - s1) + s2 + s0)
    (hL9 : w5 + rc9 * 2 ^ 32 = t1 + rc8 + (2 ^ 32 - 1 - s2) + q3 + s1)
    (hL10 : w6 + rc10 * 2 ^ 32 = t2 + rc9 + (2 ^ 32 - 1 - q3) + s2)
    (hL11 : w7 + c11 * 2 ^ 32 + 1 = t3 + rc10 + q3 + b11 * 2 ^ 32) :
    2 ^ 128 * (w0 + 2 ^ 32 * (w1 + 2 ^ 32 * (w2 + 2 ^ 32 * (w3 + 2 ^ 32 * (w4 + 2 ^ 32 *
      (w5 + 2 ^ 32 * (w6 + 2 ^ 32 * w7)))))) + c11 * 2 ^ 256) =
      (s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * (s3 + 2 ^ 32 * (s4 + 2 ^ 32 * (s5 + 2 ^ 32 *
        (s6 + 2 ^ 32 * s7))))))) +
        2 ^ 256 * ((t0 + 2 ^ 32 * (t1 + 2 ^ 32 * (t2 + 2 ^ 32 * t3))) + w8) +
        (s0 + 2 ^ 32 * (s1 + 2 ^ 32 * (s2 + 2 ^ 32 * q3))) *
          (2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1) +
        b11 * (2 ^ 128 * 2 ^ 256) := by
  have h0 : w0 = s1 + s4 + rc3 - rc4 * 2 ^ 32 := by omega
  have h1 : w1 = s2 + s5 + rc4 - rc5 * 2 ^ 32 := by omega
  have h2 : w2 = q3 + s6 + s0 + rc5 - rc6 * 2 ^ 32 := by omega
  have h3 : w3 = s7 + 2 ^ 32 - s0 + s1 + rc6 + w8 * 2 ^ 32 - rc7 * 2 ^ 32 := by omega
  have h4 : w4 = t0 + rc7 + (2 ^ 32 - 1 - s1) + s2 + s0 - rc8 * 2 ^ 32 := by omega
  have h5 : w5 = t1 + rc8 + (2 ^ 32 - 1 - s2) + q3 + s1 - rc9 * 2 ^ 32 := by omega
  have h6 : w6 = t2 + rc9 + (2 ^ 32 - 1 - q3) + s2 - rc10 * 2 ^ 32 := by omega
  have h7 : w7 = t3 + rc10 + q3 + b11 * 2 ^ 32 - c11 * 2 ^ 32 - 1 := by omega
  have hq : s3 = q3 + rc3 * 2 ^ 32 - s0 := by omega
  rw [h0, h1, h2, h3, h4, h5, h6, h7, hq]
  lia

private theorem bv32_l3_int (a b : BitVec 32) :
    ((a + b).toNat : Int) + ((if a + b < a then (1#32 : BitVec 32) else 0#32).toNat : Int) *
      2 ^ 32 =
      a.toNat + b.toNat := by
  have h := bv32_add_toNat_carryL a b; omega

private theorem bv32_l4_int (a b c : BitVec 32) :
    ((a + b + c).toNat : Int) +
      (((if a + b + c < c then (1#32 : BitVec 32) else 0#32) +
        if a + b < a then 1#32 else 0#32).toNat : Int) * 2 ^ 32 =
      a.toNat + b.toNat + c.toNat := by
  have h1 := bv32_add_toNat_carryL a b
  have h2 := bv32_add_toNat_carry (a + b) c
  have hs := bv32_sum_small2 (a := if a + b + c < c then 1#32 else 0#32)
    (b := if a + b < a then 1#32 else 0#32) (by split <;> decide) (by split <;> decide)
  omega

private theorem bv32_l6_int (a b c d : BitVec 32) :
    ((a + b + c + d).toNat : Int) +
      (((if a + b + c + d < d then (1#32 : BitVec 32) else 0#32) +
        ((if a + b < a then 1#32 else 0#32) +
         if a + b + c < c then 1#32 else 0#32)).toNat : Int) * 2 ^ 32 =
      a.toNat + b.toNat + c.toNat + d.toNat := by
  have h1 := bv32_add_toNat_carryL a b
  have h2 := bv32_add_toNat_carry (a + b) c
  have h3 := bv32_add_toNat_carry (a + b + c) d
  have hs1 := bv32_sum_small2 (a := if a + b < a then 1#32 else 0#32)
    (b := if a + b + c < c then 1#32 else 0#32) (by split <;> decide) (by split <;> decide)
  have hs2 := bv32_sum_small2 (a := if a + b + c + d < d then 1#32 else 0#32)
    (b := (if a + b < a then 1#32 else 0#32) + if a + b + c < c then 1#32 else 0#32)
    (by split <;> decide) (by rw [hs1]; split <;> split <;> decide)
  omega

private theorem bv32_l7_int (s7 s0 s1 rc6 w8 : BitVec 32) (hw8 : w8.toNat ≤ 1) :
    let w3 := s7 - s0 + s1 + rc6
    let rc7 := ((if w3 < rc6 then 1#32 else 0#32) +
      (((if s7 < s0 then 1#32 else 0#32) ^^^ 1#32) + if s7 - s0 + s1 < s1 then 1#32 else 0#32)) + w8
    (w3.toNat : Int) + (rc7.toNat : Int) * 2 ^ 32 =
      s7.toNat + 2 ^ 32 - s0.toNat + s1.toNat + rc6.toNat + w8.toNat * 2 ^ 32 := by
  dsimp only
  have h1 := bv32_xori1_sub s7 s0
  have h2 := bv32_add_toNat_carry (s7 - s0) s1
  have h3 := bv32_add_toNat_carry (s7 - s0 + s1) rc6
  have hle01 : ∀ (p : Prop) [Decidable p], (if p then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    intro p _; split <;> decide
  have hs1 := bv32_sum_small2 (a := (if s7 < s0 then 1#32 else 0#32) ^^^ 1#32)
    (b := if s7 - s0 + s1 < s1 then 1#32 else 0#32) (by omega) (by split <;> decide)
  have hs2 := bv32_sum_small2 (a := if s7 - s0 + s1 + rc6 < rc6 then 1#32 else 0#32)
    (b := ((if s7 < s0 then 1#32 else 0#32) ^^^ 1#32) + if s7 - s0 + s1 < s1 then 1#32 else 0#32)
    (by split <;> decide) (by rw [hs1]; have := hle01 (s7 - s0 + s1 < s1); omega)
  have hs3 := bv32_sum_small2
    (a := (if s7 - s0 + s1 + rc6 < rc6 then 1#32 else 0#32) +
      (((if s7 < s0 then 1#32 else 0#32) ^^^ 1#32) + if s7 - s0 + s1 < s1 then 1#32 else 0#32))
    (b := w8)
    (by rw [hs2, hs1]; have := hle01 (s7 - s0 + s1 + rc6 < rc6)
        have := hle01 (s7 - s0 + s1 < s1); omega)
    (by omega)
  omega

private theorem bv32_l8_int (t rc nq a b : BitVec 32) :
    let w := t + rc + (nq ^^^ 0xffffffff#32) + a + b
    let c := (((if t + rc < rc then 1#32 else 0#32) +
      if t + rc + (nq ^^^ 0xffffffff#32) < nq ^^^ 0xffffffff#32 then 1#32 else 0#32) +
      if t + rc + (nq ^^^ 0xffffffff#32) + a < a then 1#32 else 0#32) +
      if w < b then 1#32 else 0#32
    (w.toNat : Int) + (c.toNat : Int) * 2 ^ 32 =
      t.toNat + rc.toNat + (2 ^ 32 - 1 - nq.toNat) + a.toNat + b.toNat := by
  dsimp only
  have h1 := bv32_add_toNat_carry t rc
  have h2 := bv32_add_toNat_carry (t + rc) (nq ^^^ 0xffffffff#32)
  have h3 := bv32_add_toNat_carry (t + rc + (nq ^^^ 0xffffffff#32)) a
  have h4 := bv32_add_toNat_carry (t + rc + (nq ^^^ 0xffffffff#32) + a) b
  have hn := bv32_not_toNat nq
  have hs1 := bv32_sum_small2 (a := if t + rc < rc then 1#32 else 0#32)
    (b := if t + rc + (nq ^^^ 0xffffffff#32) < nq ^^^ 0xffffffff#32 then 1#32 else 0#32)
    (by split <;> decide) (by split <;> decide)
  have hs2 := bv32_sum_small2
    (a := (if t + rc < rc then 1#32 else 0#32) +
      if t + rc + (nq ^^^ 0xffffffff#32) < nq ^^^ 0xffffffff#32 then 1#32 else 0#32)
    (b := if t + rc + (nq ^^^ 0xffffffff#32) + a < a then 1#32 else 0#32)
    (by rw [hs1]; split <;> split <;> decide) (by split <;> decide)
  have hs3 := bv32_sum_small2
    (a := ((if t + rc < rc then 1#32 else 0#32) +
      if t + rc + (nq ^^^ 0xffffffff#32) < nq ^^^ 0xffffffff#32 then 1#32 else 0#32) +
      if t + rc + (nq ^^^ 0xffffffff#32) + a < a then 1#32 else 0#32)
    (b := if t + rc + (nq ^^^ 0xffffffff#32) + a + b < b then 1#32 else 0#32)
    (by rw [hs2, hs1]; split <;> split <;> split <;> decide) (by split <;> decide)
  omega

private theorem bv32_l10_int (t rc nq a : BitVec 32) :
    let w := t + rc + (nq ^^^ 0xffffffff#32) + a
    let c := ((if t + rc < rc then 1#32 else 0#32) +
      if t + rc + (nq ^^^ 0xffffffff#32) < nq ^^^ 0xffffffff#32 then 1#32 else 0#32) +
      if w < a then 1#32 else 0#32
    (w.toNat : Int) + (c.toNat : Int) * 2 ^ 32 =
      t.toNat + rc.toNat + (2 ^ 32 - 1 - nq.toNat) + a.toNat := by
  dsimp only
  have h1 := bv32_add_toNat_carry t rc
  have h2 := bv32_add_toNat_carry (t + rc) (nq ^^^ 0xffffffff#32)
  have h3 := bv32_add_toNat_carry (t + rc + (nq ^^^ 0xffffffff#32)) a
  have hn := bv32_not_toNat nq
  have hs1 := bv32_sum_small2 (a := if t + rc < rc then 1#32 else 0#32)
    (b := if t + rc + (nq ^^^ 0xffffffff#32) < nq ^^^ 0xffffffff#32 then 1#32 else 0#32)
    (by split <;> decide) (by split <;> decide)
  have hs2 := bv32_sum_small2
    (a := (if t + rc < rc then 1#32 else 0#32) +
      if t + rc + (nq ^^^ 0xffffffff#32) < nq ^^^ 0xffffffff#32 then 1#32 else 0#32)
    (b := if t + rc + (nq ^^^ 0xffffffff#32) + a < a then 1#32 else 0#32)
    (by rw [hs1]; split <;> split <;> decide) (by split <;> decide)
  omega

private theorem bv32_l11_int (t rc q : BitVec 32) :
    let u := t + rc + q
    let w := u + 0xffffffff#32
    let c := (if t + rc < rc then 1#32 else 0#32) + if u < q then 1#32 else 0#32
    let b : BitVec 32 := if u < 1#32 then 1#32 else 0#32
    c.toNat ≤ 2 ∧
    (w.toNat : Int) + (c.toNat : Int) * 2 ^ 32 + 1 =
      t.toNat + rc.toNat + q.toNat + (b.toNat : Int) * 2 ^ 32 := by
  dsimp only
  have h1 := bv32_add_toNat_carry t rc
  have h2 := bv32_add_toNat_carry (t + rc) q
  have h3 := bv32_dec1_sltiu (t + rc + q)
  have hs := bv32_sum_small2 (a := if t + rc < rc then 1#32 else 0#32)
    (b := if t + rc + q < q then 1#32 else 0#32) (by split <;> decide) (by split <;> decide)
  exact ⟨by rw [hs]; split <;> split <;> decide, by omega⟩

private theorem bv32_sub_toNat_of_le {a b : BitVec 32} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; have ha := a.isLt; have hb := b.isLt; omega

theorem montRed4_relational_exact
    {s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 w8
      q3 rc3 w0 rc4 w1 rc5 w2 rc6 w3 rc7 w4 rc8 w5 rc9 w6 rc10 : BitVec 32}
    (hw8 : w8.toNat ≤ 1)
    (hq3 : s0 + s3 = q3)
    (hrc3 : (if q3 < s0 then (1#32 : BitVec 32) else 0#32) = rc3)
    (hw0 : s1 + s4 + rc3 = w0)
    (hrc4 : ((if w0 < rc3 then (1#32 : BitVec 32) else 0#32) +
      if s1 + s4 < s1 then 1#32 else 0#32) = rc4)
    (hw1 : s2 + s5 + rc4 = w1)
    (hrc5 : ((if w1 < rc4 then (1#32 : BitVec 32) else 0#32) +
      if s2 + s5 < s2 then 1#32 else 0#32) = rc5)
    (hw2 : q3 + s6 + s0 + rc5 = w2)
    (hrc6 : ((if w2 < rc5 then (1#32 : BitVec 32) else 0#32) +
      ((if q3 + s6 < q3 then 1#32 else 0#32) + if q3 + s6 + s0 < s0 then 1#32 else 0#32)) = rc6)
    (hw3 : s7 - s0 + s1 + rc6 = w3)
    (hrc7 : (((if w3 < rc6 then (1#32 : BitVec 32) else 0#32) +
      (((if s7 < s0 then 1#32 else 0#32) ^^^ 1#32) +
        if s7 - s0 + s1 < s1 then 1#32 else 0#32)) + w8) = rc7)
    (hw4 : t0 + rc7 + (s1 ^^^ 0xffffffff#32) + s2 + s0 = w4)
    (hrc8 : ((((if t0 + rc7 < rc7 then (1#32 : BitVec 32) else 0#32) +
      if t0 + rc7 + (s1 ^^^ 0xffffffff#32) < s1 ^^^ 0xffffffff#32 then 1#32 else 0#32) +
      if t0 + rc7 + (s1 ^^^ 0xffffffff#32) + s2 < s2 then 1#32 else 0#32) +
      if w4 < s0 then 1#32 else 0#32) = rc8)
    (hw5 : t1 + rc8 + (s2 ^^^ 0xffffffff#32) + q3 + s1 = w5)
    (hrc9 : ((((if t1 + rc8 < rc8 then (1#32 : BitVec 32) else 0#32) +
      if t1 + rc8 + (s2 ^^^ 0xffffffff#32) < s2 ^^^ 0xffffffff#32 then 1#32 else 0#32) +
      if t1 + rc8 + (s2 ^^^ 0xffffffff#32) + q3 < q3 then 1#32 else 0#32) +
      if w5 < s1 then 1#32 else 0#32) = rc9)
    (hw6 : t2 + rc9 + (q3 ^^^ 0xffffffff#32) + s2 = w6)
    (hrc10 : (((if t2 + rc9 < rc9 then (1#32 : BitVec 32) else 0#32) +
      if t2 + rc9 + (q3 ^^^ 0xffffffff#32) < q3 ^^^ 0xffffffff#32 then 1#32 else 0#32) +
      if w6 < s2 then 1#32 else 0#32) = rc10) :
    let w7 := t3 + rc10 + q3 + 0xffffffff#32
    let c8 := ((if t3 + rc10 < rc10 then 1#32 else 0#32) +
      if t3 + rc10 + q3 < q3 then 1#32 else 0#32) -
      (if t3 + rc10 + q3 < 1#32 then 1#32 else 0#32)
    let S := xyzzWordsVal [s0, s1, s2, s3, s4, s5, s6, s7] +
      2 ^ 256 * (xyzzWordsVal [t0, t1, t2, t3] + w8.toNat)
    ([w0, w1, w2, w3, w4, w5, w6, w7] : List (BitVec 32)).length = 8 ∧
    xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + c8.toNat * 2 ^ 256 = montRed4 S ∧
    c8.toNat ≤ 2 := by
  intro w7 c8 S
  let c11sum :=
    (if t3 + rc10 < rc10 then 1#32 else 0#32) + if t3 + rc10 + q3 < q3 then 1#32 else 0#32
  let b11 : BitVec 32 := if t3 + rc10 + q3 < 1#32 then 1#32 else 0#32
  have ⟨hc11Le, hL11z⟩ := bv32_l11_int t3 rc10 q3
  have hL3z : (q3.toNat : Int) + (rc3.toNat : Int) * 2 ^ 32 = s0.toNat + s3.toNat := by
    rw [← hrc3, ← hq3]; exact bv32_l3_int s0 s3
  have hL4z : (w0.toNat : Int) + (rc4.toNat : Int) * 2 ^ 32 = s1.toNat + s4.toNat + rc3.toNat := by
    rw [← hrc4, ← hw0]; exact bv32_l4_int s1 s4 rc3
  have hL5z : (w1.toNat : Int) + (rc5.toNat : Int) * 2 ^ 32 = s2.toNat + s5.toNat + rc4.toNat := by
    rw [← hrc5, ← hw1]; exact bv32_l4_int s2 s5 rc4
  have hL6z : (w2.toNat : Int) + (rc6.toNat : Int) * 2 ^ 32 =
      q3.toNat + s6.toNat + s0.toNat + rc5.toNat := by
    rw [← hrc6, ← hw2]; exact bv32_l6_int q3 s6 s0 rc5
  have hL7z : (w3.toNat : Int) + (rc7.toNat : Int) * 2 ^ 32 =
      s7.toNat + 2 ^ 32 - s0.toNat + s1.toNat + rc6.toNat + w8.toNat * 2 ^ 32 := by
    rw [← hrc7, ← hw3]; exact bv32_l7_int s7 s0 s1 rc6 w8 hw8
  have hL8z : (w4.toNat : Int) + (rc8.toNat : Int) * 2 ^ 32 =
      t0.toNat + rc7.toNat + (2 ^ 32 - 1 - s1.toNat) + s2.toNat + s0.toNat := by
    rw [← hrc8, ← hw4]; exact bv32_l8_int t0 rc7 s1 s2 s0
  have hL9z : (w5.toNat : Int) + (rc9.toNat : Int) * 2 ^ 32 =
      t1.toNat + rc8.toNat + (2 ^ 32 - 1 - s2.toNat) + q3.toNat + s1.toNat := by
    rw [← hrc9, ← hw5]; exact bv32_l8_int t1 rc8 s2 q3 s1
  have hL10z : (w6.toNat : Int) + (rc10.toNat : Int) * 2 ^ 32 =
      t2.toNat + rc9.toNat + (2 ^ 32 - 1 - q3.toNat) + s2.toNat := by
    rw [← hrc10, ← hw6]; exact bv32_l10_int t2 rc9 q3 s2
  have hq4 : montQ4 S = xyzzWordsVal [s0, s1, s2, q3] := by
    have hSmod : S % 2 ^ 128 = evalRadix (2 ^ 32) [s0.toNat, s1.toNat, s2.toNat, s3.toNat] := by
      have hlo : xyzzWordsVal [s0, s1, s2, s3] < 2 ^ 128 := by
        simpa using xyzzWordsVal_lt [s0, s1, s2, s3]
      have hsplitS : S = xyzzWordsVal [s0, s1, s2, s3] +
          2 ^ 128 * (xyzzWordsVal [s4, s5, s6, s7] +
            2 ^ 128 * (xyzzWordsVal [t0, t1, t2, t3] + w8.toNat)) := by
        have h1 := xyzzWordsVal_append [s0, s1, s2, s3] [s4, s5, s6, s7]
        dsimp only [S]
        change xyzzWordsVal ([s0, s1, s2, s3] ++ [s4, s5, s6, s7]) + _ = _
        rw [h1, show ([s0, s1, s2, s3] : List (BitVec 32)).length = 4 from rfl,
          show 32 * 4 = 128 from rfl, Nat.add_assoc,
          ← show 2 ^ 128 * 2 ^ 128 = 2 ^ 256 by rw [← Nat.pow_add],
          Nat.mul_assoc, ← Nat.mul_add]
      rw [hsplitS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
      simp [xyzzWordsVal, evalRadix]
    have hmod : montQ4 S = montQ4 (S % 2 ^ 128) := by simp [montQ4]
    have hq3Mod : (s3.toNat + s0.toNat) % 2 ^ 32 = q3.toNat := by
      rw [← hq3, BitVec.toNat_add, Nat.add_comm]
    rw [hmod, hSmod, montQ4_limbs s0.isLt s1.isLt s2.isLt s3.isLt, hq3Mod]
    simp [xyzzWordsVal, evalRadix]
  have hred := montRed4_exact S
  rw [hq4] at hred
  have hcomb : 2 ^ 128 * (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] +
        c11sum.toNat * 2 ^ 256) =
      S + xyzzWordsVal [s0, s1, s2, q3] * p256 + b11.toNat * (2 ^ 128 * 2 ^ 256) := by
    apply Int.ofNat.inj
    have hp : (p256 : Int) = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by decide
    have hpoly := montRed4_poly_int hL3z hL4z hL5z hL6z hL7z hL8z hL9z hL10z hL11z
    rw [← hp] at hpoly
    dsimp only [S, xyzzWordsVal]
    repeat (rw [Nat.mul_zero, Nat.add_zero])
    push_cast
    exact hpoly
  have h0 : 2 ^ 128 * (xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + c11sum.toNat * 2 ^ 256) =
      2 ^ 128 * montRed4 S + b11.toNat * (2 ^ 128 * 2 ^ 256) := by rw [hcomb, hred]
  have hdiv : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + c11sum.toNat * 2 ^ 256 =
      montRed4 S + b11.toNat * 2 ^ 256 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := 128))
    rw [h0, Nat.mul_add, Nat.mul_left_comm b11.toNat (2 ^ 128) (2 ^ 256)]
  have hwLt : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] < 2 ^ 256 := by
    simpa using xyzzWordsVal_lt [w0, w1, w2, w3, w4, w5, w6, w7]
  have hb11le : b11.toNat ≤ c11sum.toNat := by
    by_cases h : b11.toNat ≤ c11sum.toNat
    · exact h
    · exfalso
      have hlt : c11sum.toNat + 1 ≤ b11.toNat := Nat.lt_of_not_ge h
      have hge : (c11sum.toNat + 1) * 2 ^ 256 ≤ b11.toNat * 2 ^ 256 :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hge
      have hlt2 : xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + c11sum.toNat * 2 ^ 256 <
          b11.toNat * 2 ^ 256 :=
        Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left hwLt _) hge
      have hle2 : b11.toNat * 2 ^ 256 ≤ montRed4 S + b11.toNat * 2 ^ 256 := Nat.le_add_left _ _
      rw [← hdiv] at hle2
      exact Nat.not_lt_of_ge hle2 hlt2
  change c11sum.toNat ≤ 2 at hc11Le
  have hc8Eq : (c11sum - b11).toNat = c11sum.toNat - b11.toNat := bv32_sub_toNat_of_le hb11le
  refine ⟨rfl, ?_, by
    change (c11sum - b11).toNat ≤ 2; rw [hc8Eq]; exact Nat.le_trans (Nat.sub_le _ _) hc11Le⟩
  change xyzzWordsVal [w0, w1, w2, w3, w4, w5, w6, w7] + (c11sum - b11).toNat * 2 ^ 256 =
    montRed4 S
  rw [hc8Eq]
  have hmul : (c11sum.toNat - b11.toNat) * 2 ^ 256 + b11.toNat * 2 ^ 256 =
      c11sum.toNat * 2 ^ 256 := by rw [← Nat.add_mul, Nat.sub_add_cancel hb11le]
  exact Nat.add_right_cancel (m := b11.toNat * 2 ^ 256) (by rw [Nat.add_assoc, hmul, hdiv])

/-! ## 3. 7 Fast Chunk Specs & Full `xyzz_montRed4_spec` -/

private theorem montRed4_s1_spec {fs : XyzzFastState} {s0 s1 s2 s3 s4 s5 s6 s7 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x02d4#32) (hf0 : fs.f0.entries = [s0, s1, s2, s3, s4, s5, s6, s7])
    (hclks : clks.length = 11) :
    let q3 := s0 + s3
    let rc3 : BitVec 32 := if q3 < s0 then 1#32 else 0#32
    let w0 := s1 + s4 + rc3
    let rc4 := (if w0 < rc3 then 1#32 else 0#32) + if s1 + s4 < s1 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x02d4 montRed4S1Steps)
        ((blockPcs 0x02d4 montRed4S1Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x02f8#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = s0 ∧ fs1.getR .x9 = s1 ∧ fs1.getR .x3 = s2 ∧ fs1.getR .x4 = q3 ∧
      fs1.getR .x1 = rc4 ∧ fs1.getR .x5 = fs.getR .x5 ∧ fs1.getR .x6 = fs.getR .x6 ∧
      fs1.getR .x7 = fs.getR .x7 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      fs1.f0.entries = [s5, s6, s7, w0] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x02d4 montRed4S1Steps clks fs hpc
    (by simp [montRed4S1Steps, hclks]) rfl montRed4S1_chk
  have hpc1 := execXyzzBlock0_pc montRed4S1Steps 0x02d4 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 montRed4S1Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x02d4 montRed4S1Steps fs =
        (blockPcs 0x02d4 montRed4S1Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, montRed4S1Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rw [← hObs]; apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [blockReady0, blockReady, montRed4S1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.setR, fastOpReady, getFifo_0, setFifo_0,
      BioFifo.pop, BioFifo.readable, BioFifo.writable, bioFifoDepth, List.isEmpty]
    simp
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [execXyzzBlock0, execXyzzBlock, montRed4S1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop, BioFifo.push, BioFifo.writable,
      bioFifoDepth, F123Eq]
    repeat (first | constructor | rfl | trivial)

private theorem montRed4_s2_spec {fs : XyzzFastState}
    {s0 s2 q3 rc4 s5 s6 s7 w0 : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x02f8#32)
    (hr8 : fs.getR .x8 = s0) (hr3 : fs.getR .x3 = s2) (hr4 : fs.getR .x4 = q3)
    (hr1 : fs.getR .x1 = rc4) (hf0 : fs.f0.entries = [s5, s6, s7, w0])
    (hclks : clks.length = 15) :
    let w1 := s2 + s5 + rc4
    let rc5 := (if w1 < rc4 then 1#32 else 0#32) + if s2 + s5 < s2 then 1#32 else 0#32
    let w2 := q3 + s6 + s0 + rc5
    let rc6 := (if w2 < rc5 then 1#32 else 0#32) +
      ((if q3 + s6 < q3 then 1#32 else 0#32) + if q3 + s6 + s0 < s0 then 1#32 else 0#32)
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x02f8 montRed4S2Steps)
        ((blockPcs 0x02f8 montRed4S2Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x0328#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = s0 ∧ fs1.getR .x9 = fs.getR .x9 ∧ fs1.getR .x3 = s2 ∧ fs1.getR .x4 = q3 ∧
      fs1.getR .x1 = rc6 ∧ fs1.getR .x5 = fs.getR .x5 ∧ fs1.getR .x6 = fs.getR .x6 ∧
      fs1.getR .x7 = fs.getR .x7 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x26 = fs.getR .x26 ∧ fs1.getR .x27 = fs.getR .x27 ∧
      fs1.f0.entries = [s7, w0, w1, w2] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x02f8 montRed4S2Steps clks fs hpc
    (by simp [montRed4S2Steps, hclks]) rfl montRed4S2_chk
  have hpc1 := execXyzzBlock0_pc montRed4S2Steps 0x02f8 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 montRed4S2Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x02f8 montRed4S2Steps fs =
        (blockPcs 0x02f8 montRed4S2Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, montRed4S2Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rw [← hObs]; apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [blockReady0, blockReady, montRed4S2Steps, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.replicate, execXyzzOp, XyzzFastState.setR,
      fastOpReady, getFifo_0, setFifo_0, BioFifo.pop, BioFifo.push, BioFifo.readable,
      BioFifo.writable, bioFifoDepth, List.isEmpty]
    simp
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr8 hr3 hr4 hr1
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [execXyzzBlock0, execXyzzBlock, montRed4S2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop, BioFifo.push, BioFifo.writable,
      bioFifoDepth, hr8, hr3, hr4, hr1, F123Eq]
    repeat (first | constructor | rfl | trivial)

private theorem montRed4_s3_spec {fs : XyzzFastState}
    {s0 s1 rc6 s7 w0 w1 w2 w8 : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0328#32)
    (hr8 : fs.getR .x8 = s0) (hr9 : fs.getR .x9 = s1) (hr1 : fs.getR .x1 = rc6)
    (hr27 : fs.getR .x27 = w8) (hf0 : fs.f0.entries = [s7, w0, w1, w2])
    (hclks : clks.length = 13) :
    let w3 := s7 - s0 + s1 + rc6
    let rc7 := ((if w3 < rc6 then 1#32 else 0#32) +
      (((if s7 < s0 then 1#32 else 0#32) ^^^ 1#32) + if s7 - s0 + s1 < s1 then 1#32 else 0#32)) + w8
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x0328 montRed4S3Steps)
        ((blockPcs 0x0328 montRed4S3Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x0352#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x8 = s0 ∧ fs1.getR .x9 = s1 ∧ fs1.getR .x3 = fs.getR .x3 ∧
      fs1.getR .x4 = fs.getR .x4 ∧ fs1.getR .x13 = (s1 ^^^ 0xffffffff#32) ∧ fs1.getR .x1 = rc7 ∧
      fs1.getR .x5 = fs.getR .x5 ∧ fs1.getR .x6 = fs.getR .x6 ∧
      fs1.getR .x7 = fs.getR .x7 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x26 = fs.getR .x26 ∧
      fs1.f0.entries = [w0, w1, w2, w3] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x0328 montRed4S3Steps clks fs hpc
    (by simp [montRed4S3Steps, hclks]) rfl montRed4S3_chk
  have hpc1 := execXyzzBlock0_pc montRed4S3Steps 0x0328 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 montRed4S3Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x0328 montRed4S3Steps fs =
        (blockPcs 0x0328 montRed4S3Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, montRed4S3Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rw [← hObs]; apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [blockReady0, blockReady, montRed4S3Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.setR, fastOpReady, getFifo_0, setFifo_0,
      BioFifo.pop, BioFifo.readable, BioFifo.writable, bioFifoDepth, List.isEmpty]
    simp
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr8 hr9 hr1
    dsimp only [XyzzFastState.getR] at hr27
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [execXyzzBlock0, execXyzzBlock, montRed4S3Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.pop, BioFifo.push, BioFifo.writable,
      bioFifoDepth, hr8, hr9, hr1, hr27, F123Eq]
    repeat (first | constructor | rfl | trivial)

private theorem montRed4_s4_spec {fs : XyzzFastState}
    {s0 s2 nq1 rc7 t0 t1 : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0352#32)
    (hr8 : fs.getR .x8 = s0) (hr3 : fs.getR .x3 = s2) (hr13 : fs.getR .x13 = nq1)
    (hr1 : fs.getR .x1 = rc7) (hr5 : fs.getR .x5 = t0) (hr6 : fs.getR .x6 = t1)
    (hclks : clks.length = 13) :
    let w4 := t0 + rc7 + nq1 + s2 + s0
    let rc8 := (((if t0 + rc7 < rc7 then 1#32 else 0#32) +
      if t0 + rc7 + nq1 < nq1 then 1#32 else 0#32) +
      if t0 + rc7 + nq1 + s2 < s2 then 1#32 else 0#32) +
      if w4 < s0 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x0352 montRed4S4Steps)
        ((blockPcs 0x0352 montRed4S4Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x0378#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x9 = fs.getR .x9 ∧ fs1.getR .x3 = s2 ∧ fs1.getR .x4 = fs.getR .x4 ∧
      fs1.getR .x13 = (s2 ^^^ 0xffffffff#32) ∧ fs1.getR .x1 = rc8 ∧
      fs1.getR .x5 = w4 ∧ fs1.getR .x6 = t1 + rc8 ∧
      fs1.getR .x7 = fs.getR .x7 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.getR .x26 = fs.getR .x26 ∧ FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x0352 montRed4S4Steps clks fs hpc
    (by simp [montRed4S4Steps, hclks]) rfl montRed4S4_chk
    (by simp [blockReady0, blockReady, montRed4S4Steps, fastOpReady])
  have hpc1 := execXyzzBlock0_pc montRed4S4Steps 0x0352 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 montRed4S4Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x0352 montRed4S4Steps fs =
        (blockPcs 0x0352 montRed4S4Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, montRed4S4Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rwa [← hObs]
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr8 hr3 hr13 hr1 hr5 hr6
    dsimp only at hpc; subst pc0
    simp only [execXyzzBlock0, execXyzzBlock, montRed4S4Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hr8, hr3, hr13, hr1, hr5, hr6, FifosEq]
    repeat (first | constructor | rfl | trivial)

private theorem montRed4_s5_spec {fs : XyzzFastState}
    {s1 q3 nq2 rc8 w0 w1 w2 w3 w4 t1 t2 : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0378#32)
    (hr9 : fs.getR .x9 = s1) (hr4 : fs.getR .x4 = q3) (hr13 : fs.getR .x13 = nq2)
    (hr1 : fs.getR .x1 = rc8) (hr5 : fs.getR .x5 = w4) (hr6 : fs.getR .x6 = t1 + rc8)
    (hr7 : fs.getR .x7 = t2) (hf0 : fs.f0.entries = [w0, w1, w2, w3])
    (hclks : clks.length = 13) :
    let w5 := t1 + rc8 + nq2 + q3 + s1
    let rc9 := (((if t1 + rc8 < rc8 then 1#32 else 0#32) +
      if t1 + rc8 + nq2 < nq2 then 1#32 else 0#32) +
      if t1 + rc8 + nq2 + q3 < q3 then 1#32 else 0#32) +
      if w5 < s1 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x0378 montRed4S5Steps)
        ((blockPcs 0x0378 montRed4S5Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x039c#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x3 = fs.getR .x3 ∧ fs1.getR .x4 = q3 ∧
      fs1.getR .x13 = (q3 ^^^ 0xffffffff#32) ∧ fs1.getR .x1 = rc9 ∧
      fs1.getR .x6 = w5 ∧ fs1.getR .x7 = t2 + rc9 ∧
      fs1.getR .x12 = fs.getR .x12 ∧ fs1.getR .x26 = fs.getR .x26 ∧
      fs1.f0.entries = [w0, w1, w2, w3, w4] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x0378 montRed4S5Steps clks fs hpc
    (by simp [montRed4S5Steps, hclks]) rfl montRed4S5_chk
  have hpc1 := execXyzzBlock0_pc montRed4S5Steps 0x0378 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 montRed4S5Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x0378 montRed4S5Steps fs =
        (blockPcs 0x0378 montRed4S5Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, montRed4S5Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rw [← hObs]; apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [blockReady0, blockReady, montRed4S5Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.setR, fastOpReady, getFifo_0,
      BioFifo.writable, bioFifoDepth]
    simp
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr9 hr4 hr13 hr1 hr5 hr6 hr7
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [execXyzzBlock0, execXyzzBlock, montRed4S5Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.push, BioFifo.writable, bioFifoDepth,
      hr9, hr4, hr13, hr1, hr5, hr6, hr7, F123Eq]
    repeat (first | constructor | rfl | trivial)

private theorem montRed4_s6_spec {fs : XyzzFastState}
    {s2 nq3 rc9 w0 w1 w2 w3 w4 w5 t2 t3 : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x039c#32)
    (hr3 : fs.getR .x3 = s2) (hr13 : fs.getR .x13 = nq3) (hr1 : fs.getR .x1 = rc9)
    (hr6 : fs.getR .x6 = w5) (hr7 : fs.getR .x7 = t2 + rc9) (hr26 : fs.getR .x26 = t3)
    (hf0 : fs.f0.entries = [w0, w1, w2, w3, w4]) (hclks : clks.length = 9) :
    let w6 := t2 + rc9 + nq3 + s2
    let rc10 := ((if t2 + rc9 < rc9 then 1#32 else 0#32) +
      if t2 + rc9 + nq3 < nq3 then 1#32 else 0#32) +
      if w6 < s2 then 1#32 else 0#32
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x039c montRed4S6Steps)
        ((blockPcs 0x039c montRed4S6Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) fs clks fs1 ∧
      fs1.pc = 0x03b4#32 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x4 = fs.getR .x4 ∧ fs1.getR .x1 = rc10 ∧
      fs1.getR .x7 = w6 ∧ fs1.getR .x26 = t3 + rc10 ∧ fs1.getR .x12 = fs.getR .x12 ∧
      fs1.f0.entries = [w0, w1, w2, w3, w4, w5] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  have hRun := xyzzRun_block_anyClks 0x039c montRed4S6Steps clks fs hpc
    (by simp [montRed4S6Steps, hclks]) rfl montRed4S6_chk
  have hpc1 := execXyzzBlock0_pc montRed4S6Steps 0x039c fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 montRed4S6Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x039c montRed4S6Steps fs =
        (blockPcs 0x039c montRed4S6Steps).map fun pc =>
          { pc := pc, memClass := .none, status := some .stepped } := by
      simp only [blockObs0, blockObs, blockPcs, montRed4S6Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, List.map_cons, List.map_nil]
    rw [← hObs]; apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [blockReady0, blockReady, montRed4S6Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.setR, fastOpReady, getFifo_0,
      BioFifo.writable, bioFifoDepth]
    simp
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr3 hr13 hr1 hr6 hr7
    dsimp only [XyzzFastState.getR] at hr26
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [execXyzzBlock0, execXyzzBlock, montRed4S6Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.push, BioFifo.writable, bioFifoDepth,
      hr3, hr13, hr1, hr6, hr7, hr26, F123Eq]
    repeat (first | constructor | rfl | trivial)

private theorem montRed4_s7_spec {fs : XyzzFastState}
    {sp q3 rc10 w0 w1 w2 w3 w4 w5 w6 t3 : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x03b4#32)
    (hsp : fs.getR .x2 = sp) (hr4 : fs.getR .x4 = q3) (hr1 : fs.getR .x1 = rc10)
    (hr7 : fs.getR .x7 = w6) (hr26 : fs.getR .x26 = t3 + rc10)
    (hf0 : fs.f0.entries = [w0, w1, w2, w3, w4, w5])
    (hspAl : sp.toNat % 4 = 0) (hspHi : sp.toNat + 12 ≤ 0x1000)
    (hclks : clks.length = 10) :
    let u11b := t3 + rc10 + q3
    let w7 := u11b + 0xffffffff#32
    let c8 := ((if t3 + rc10 < rc10 then 1#32 else 0#32) + if u11b < q3 then 1#32 else 0#32) -
      (if u11b < 1#32 then 1#32 else 0#32)
    ∃ fs1 : XyzzFastState,
      XyzzRun (blockPcs 0x03b4 montRed4S7Steps)
        (((blockPcs 0x03b4 montRed4S7Steps).take 8).map (fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) ++
          [ { pc := 0x03ca#32
              memClass := classifyXyzzMemAccess (some (false, sp + 8#32, 4))
              status := some .stepped }
          , { pc := 0x03cc#32, memClass := .none, status := some .stepped } ]) fs clks fs1 ∧
      fs1.pc = 0x03d0#32 ∧ fs1.getR .x2 = sp ∧
      fs1.getR .x11 = fs.mem (BitVec.ofNat 10 (sp.toNat / 4 + 2)) ∧
      fs1.getR .x12 = fs.getR .x12 ∧ fs1.getR .x27 = c8 ∧
      fs1.f0.entries = [w0, w1, w2, w3, w4, w5, w6, w7] ∧ F123Eq fs1 fs ∧ fs1.mem = fs.mem := by
  have hEx := bv32_aligned_extract hspAl (off := 8) (by decide) (by omega)
  have hRun := xyzzRun_block_anyClks 0x03b4 montRed4S7Steps clks fs hpc
    (by simp [montRed4S7Steps, hclks]) rfl montRed4S7_chk
  have hpc1 := execXyzzBlock0_pc montRed4S7Steps 0x03b4 fs hpc (by decide) rfl
  refine ⟨execXyzzBlock0 montRed4S7Steps fs, ?_, hpc1, ?_⟩
  · have hObs : blockObs0 0x03b4 montRed4S7Steps fs =
        ((blockPcs 0x03b4 montRed4S7Steps).take 8).map (fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) ++
        [ { pc := 0x03ca#32
            memClass := classifyXyzzMemAccess (some (false, sp + 8#32, 4))
            status := some .stepped }
        , { pc := 0x03cc#32, memClass := .none, status := some .stepped } ] := by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _,
        _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockObs0, blockObs, blockPcs, montRed4S7Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        getFifo_0, setFifo_0, SReg.toReg, BioRegs.get, BioRegs.set, hsp, List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [← hObs]; apply hRun
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [blockReady0, blockReady, montRed4S7Steps, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.replicate, execXyzzOp, fastOpReady,
      XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0, SReg.toReg, BioRegs.get,
      BioRegs.set, BioFifo.push, BioFifo.writable, bioFifoDepth, hsp]
    exact ⟨trivial, by simp, trivial, trivial, trivial, trivial, trivial, by simp,
      ⟨hEx.1, hEx.2.1⟩, trivial, trivial⟩
  · rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0e, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hr4 hr1 hr7
    dsimp only [XyzzFastState.getR] at hr26
    dsimp only at hpc hf0; subst pc0 f0e
    simp only [execXyzzBlock0, execXyzzBlock, montRed4S7Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, getFifo_0, setFifo_0,
      SReg.toReg, BioRegs.get, BioRegs.set, BioFifo.push, BioFifo.writable, bioFifoDepth,
      hsp, hr4, hr1, hr7, hr26, hEx.2.2, F123Eq]
    repeat (first | constructor | rfl | trivial)

/-- **Exact `.Le14_mont_red4` (`0x02d4..0x03cc`, `84` steps) Contract:**
Pops `S[0..7]` from `FIFO0`, pushes `W[0..7]` to `FIFO0`, loads `a1 := mem[sp+8]`, and sets
`x27 := c8` with `W + c8 * 2^256 = montRed4 (S + 2^256 * (T + w8_prev))`. -/
theorem xyzz_montRed4_spec {fs : XyzzFastState} {sp t0 t1 t2 t3 w8 : BitVec 32}
    {sWs : List (BitVec 32)} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x02d4#32) (hsp : fs.getR .x2 = sp)
    (hr5 : fs.getR .x5 = t0) (hr6 : fs.getR .x6 = t1)
    (hr7 : fs.getR .x7 = t2) (hr26 : fs.getR .x26 = t3) (hr27 : fs.getR .x27 = w8)
    (hf0 : fs.f0.entries = sWs) (hsLen : sWs.length = 8) (hw8 : w8.toNat ≤ 1)
    (hspAl : sp.toNat % 4 = 0) (hspHi : sp.toNat + 12 ≤ 0x1000)
    (hclks : clks.length = 84) :
    let S := xyzzWordsVal sWs + 2 ^ 256 * (xyzzWordsVal [t0, t1, t2, t3] + w8.toNat)
    ∃ (fs' : XyzzFastState) (wWs : List (BitVec 32)),
      XyzzRun montRed4Pcs (montRed4Obs sp) fs clks fs' ∧
      wWs.length = 8 ∧
      xyzzWordsVal wWs + (fs'.getR .x27).toNat * 2 ^ 256 = montRed4 S ∧
      (fs'.getR .x27).toNat ≤ 2 ∧
      fs'.pc = 0x03d0#32 ∧ fs'.getR .x2 = sp ∧
      fs'.getR .x11 = fs.mem (BitVec.ofNat 10 (sp.toNat / 4 + 2)) ∧
      fs'.getR .x12 = fs.getR .x12 ∧
      fs'.f0.entries = wWs ∧ F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  intro S
  rcases list_eq_8 hsLen with ⟨s0, s1, s2, s3, s4, s5, s6, s7, hsEq⟩
  let c1 := clks.take 11; let c2 := (clks.drop 11).take 15
  let c3 := (clks.drop 26).take 13; let c4 := (clks.drop 39).take 13
  let c5 := (clks.drop 52).take 13; let c6 := (clks.drop 65).take 9
  let c7 := clks.drop 74
  have hSplit : clks = c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 := by
    calc clks = c1 ++ clks.drop 11 := (List.take_append_drop 11 clks).symm
      _ = c1 ++ c2 ++ clks.drop 26 := by rw [xyzz_drop_cut clks 11 15]; simp [c2]
      _ = c1 ++ c2 ++ c3 ++ clks.drop 39 := by rw [xyzz_drop_cut clks 26 13]; simp [c3]
      _ = c1 ++ c2 ++ c3 ++ c4 ++ clks.drop 52 := by rw [xyzz_drop_cut clks 39 13]; simp [c4]
      _ = c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ clks.drop 65 := by rw [xyzz_drop_cut clks 52 13]; simp [c5]
      _ = _ := by rw [xyzz_drop_cut clks 65 9]; simp [c6, c7]
  obtain ⟨fs1, h1, h1pc, h1sp, h1r8, h1r9, h1r3, h1r4, h1r1, h1r5, h1r6, h1r7, h1r12, h1r26, h1r27,
    h1f0, h1f, h1m⟩ := montRed4_s1_spec (clks := c1) hpc (hf0.trans hsEq) (by simp [c1, hclks])
  generalize hq3 : s0 + s3 = q3 at h1r4
  generalize hrc3 : (if q3 < s0 then (1#32 : BitVec 32) else 0#32) = rc3
  generalize hw0 : s1 + s4 + rc3 = w0
  generalize hrc4 : ((if w0 < rc3 then (1#32 : BitVec 32) else 0#32) +
    if s1 + s4 < s1 then 1#32 else 0#32) = rc4
  have h1r1' : fs1.getR .x1 = rc4 := by rw [← hrc4, ← hw0, ← hrc3, ← hq3]; exact h1r1
  have h1f0' : fs1.f0.entries = [s5, s6, s7, w0] := by rw [← hw0, ← hrc3, ← hq3]; exact h1f0
  obtain ⟨fs2, h2, h2pc, h2sp, h2r8, h2r9, h2r3, h2r4, h2r1, h2r5, h2r6, h2r7, h2r12, h2r26, h2r27,
    h2f0, h2f, h2m⟩ := montRed4_s2_spec (clks :=
      c2) h1pc h1r8 h1r3 h1r4 h1r1' h1f0' (by simp [c2, hclks])
  generalize hw1 : s2 + s5 + rc4 = w1
  generalize hrc5 : ((if w1 < rc4 then (1#32 : BitVec 32) else 0#32) +
    if s2 + s5 < s2 then 1#32 else 0#32) = rc5
  generalize hw2 : q3 + s6 + s0 + rc5 = w2
  generalize hrc6 : ((if w2 < rc5 then (1#32 : BitVec 32) else 0#32) +
    ((if q3 + s6 < q3 then 1#32 else 0#32) + if q3 + s6 + s0 < s0 then 1#32 else 0#32)) = rc6
  have h2r1' : fs2.getR .x1 = rc6 := by rw [← hrc6, ← hw2, ← hrc5, ← hw1]; exact h2r1
  have h2f0' : fs2.f0.entries = [s7, w0, w1, w2] := by rw [← hw2, ← hrc5, ← hw1]; exact h2f0
  obtain ⟨fs3, h3, h3pc, h3sp, h3r8, h3r9, h3r3, h3r4, h3r13, h3r1, h3r5, h3r6, h3r7, h3r12, h3r26,
    h3f0, h3f, h3m⟩ :=
    montRed4_s3_spec (clks := c3) h2pc h2r8 (h2r9.trans h1r9) h2r1' (h2r27.trans (h1r27.trans hr27))
      h2f0' (by simp [c3, hclks])
  generalize hw3 : s7 - s0 + s1 + rc6 = w3
  generalize hrc7 : (((if w3 < rc6 then (1#32 : BitVec 32) else 0#32) +
    (((if s7 < s0 then 1#32 else 0#32) ^^^ 1#32) + if s7 - s0 + s1 < s1 then 1#32 else 0#32)) +
      w8) = rc7
  have h3r1' : fs3.getR .x1 = rc7 := by rw [← hrc7, ← hw3]; exact h3r1
  have h3f0' : fs3.f0.entries = [w0, w1, w2, w3] := by rw [← hw3]; exact h3f0
  obtain ⟨fs4, h4, h4pc, h4sp, h4r9, h4r3, h4r4, h4r13, h4r1, h4r5, h4r6, h4r7, h4r12, h4r26,
    h4f, h4m⟩ :=
    montRed4_s4_spec (clks := c4) h3pc h3r8 (h3r3.trans h2r3) h3r13 h3r1'
      (h3r5.trans (h2r5.trans (h1r5.trans hr5))) (h3r6.trans (h2r6.trans (h1r6.trans hr6)))
      (by simp [c4, hclks])
  generalize hw4 : t0 + rc7 + (s1 ^^^ 0xffffffff#32) + s2 + s0 = w4
  generalize hrc8 : ((((if t0 + rc7 < rc7 then (1#32 : BitVec 32) else 0#32) +
    if t0 + rc7 + (s1 ^^^ 0xffffffff#32) < s1 ^^^ 0xffffffff#32 then 1#32 else 0#32) +
    if t0 + rc7 + (s1 ^^^ 0xffffffff#32) + s2 < s2 then 1#32 else 0#32) +
    if w4 < s0 then 1#32 else 0#32) = rc8
  have h4r1' : fs4.getR .x1 = rc8 := by rw [← hrc8, ← hw4]; exact h4r1
  have h4r5' : fs4.getR .x5 = w4 := by rw [← hw4]; exact h4r5
  have h4r6' : fs4.getR .x6 = t1 + rc8 := by rw [← hrc8, ← hw4]; exact h4r6
  obtain ⟨fs5, h5, h5pc, h5sp, h5r3, h5r4, h5r13, h5r1, h5r6, h5r7, h5r12, h5r26, h5f0, h5f, h5m⟩ :=
    montRed4_s5_spec (clks := c5) h4pc (h4r9.trans h3r9) (h4r4.trans (h3r4.trans h2r4)) h4r13 h4r1'
      h4r5' h4r6' (h4r7.trans (h3r7.trans (h2r7.trans (h1r7.trans hr7))))
      ((congrArg BioFifo.entries h4f.1).trans h3f0') (by simp [c5, hclks])
  generalize hw5 : t1 + rc8 + (s2 ^^^ 0xffffffff#32) + q3 + s1 = w5
  generalize hrc9 : ((((if t1 + rc8 < rc8 then (1#32 : BitVec 32) else 0#32) +
    if t1 + rc8 + (s2 ^^^ 0xffffffff#32) < s2 ^^^ 0xffffffff#32 then 1#32 else 0#32) +
    if t1 + rc8 + (s2 ^^^ 0xffffffff#32) + q3 < q3 then 1#32 else 0#32) +
    if w5 < s1 then 1#32 else 0#32) = rc9
  have h5r1' : fs5.getR .x1 = rc9 := by rw [← hrc9, ← hw5]; exact h5r1
  have h5r6' : fs5.getR .x6 = w5 := by rw [← hw5]; exact h5r6
  have h5r7' : fs5.getR .x7 = t2 + rc9 := by rw [← hrc9, ← hw5]; exact h5r7
  obtain ⟨fs6, h6, h6pc, h6sp, h6r4, h6r1, h6r7, h6r26, h6r12, h6f0, h6f, h6m⟩ :=
    montRed4_s6_spec (clks := c6) h5pc (h5r3.trans h4r3) h5r13 h5r1' h5r6' h5r7'
      (h5r26.trans (h4r26.trans (h3r26.trans (h2r26.trans (h1r26.trans hr26))))) h5f0
      (by simp [c6, hclks])
  generalize hw6 : t2 + rc9 + (q3 ^^^ 0xffffffff#32) + s2 = w6
  generalize hrc10 : (((if t2 + rc9 < rc9 then (1#32 : BitVec 32) else 0#32) +
    if t2 + rc9 + (q3 ^^^ 0xffffffff#32) < q3 ^^^ 0xffffffff#32 then 1#32 else 0#32) +
    if w6 < s2 then 1#32 else 0#32) = rc10
  have h6r1' : fs6.getR .x1 = rc10 := by rw [← hrc10, ← hw6]; exact h6r1
  have h6r7' : fs6.getR .x7 = w6 := by rw [← hw6]; exact h6r7
  have h6r26' : fs6.getR .x26 = t3 + rc10 := by rw [← hrc10, ← hw6]; exact h6r26
  obtain ⟨fs7, h7, h7pc, h7sp, h7r11, h7r12, h7r27, h7f0, h7f, h7m⟩ :=
    montRed4_s7_spec (clks := c7) h6pc
      (h6sp.trans (h5sp.trans (h4sp.trans (h3sp.trans (h2sp.trans (h1sp.trans hsp))))))
      (h6r4.trans h5r4) h6r1' h6r7' h6r26' h6f0 hspAl hspHi (by simp [c7, hclks])
  have hfull : XyzzRun montRed4Pcs (montRed4Obs sp) fs clks fs7 := by
    have h0 := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7
    rw [← hSplit] at h0
    have hPcsEq : blockPcs 0x02d4 montRed4S1Steps ++ blockPcs 0x02f8 montRed4S2Steps ++
        blockPcs 0x0328 montRed4S3Steps ++ blockPcs 0x0352 montRed4S4Steps ++
        blockPcs 0x0378 montRed4S5Steps ++ blockPcs 0x039c montRed4S6Steps ++
        blockPcs 0x03b4 montRed4S7Steps = montRed4Pcs := rfl
    have hObsEq :
        (blockPcs 0x02d4 montRed4S1Steps).map (fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) ++
        (blockPcs 0x02f8 montRed4S2Steps).map (fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) ++
        (blockPcs 0x0328 montRed4S3Steps).map (fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) ++
        (blockPcs 0x0352 montRed4S4Steps).map (fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) ++
        (blockPcs 0x0378 montRed4S5Steps).map (fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) ++
        (blockPcs 0x039c montRed4S6Steps).map (fun pc =>
          { pc := pc, memClass := .none, status := some .stepped }) ++
        (((blockPcs 0x03b4 montRed4S7Steps).take 8).map (fun pc =>
            { pc := pc, memClass := .none, status := some .stepped }) ++
          [ { pc := 0x03ca#32
              memClass := classifyXyzzMemAccess (some (false, sp + 8#32, 4))
              status := some .stepped }
          , { pc := 0x03cc#32, memClass := .none, status := some .stepped } ]) =
        montRed4Obs sp := by
      simp only [montRed4Obs, List.append_assoc]
    rwa [hPcsEq, hObsEq] at h0
  have hmod := montRed4_relational_exact (t3 := t3) hw8 hq3 hrc3 hw0 hrc4 hw1 hrc5 hw2 hrc6 hw3 hrc7
    hw4 hrc8 hw5 hrc9 hw6 hrc10
  dsimp only at hmod; rw [← hsEq] at hmod
  refine ⟨fs7, [w0, w1, w2, w3, w4, w5, w6, t3 + rc10 + q3 + 0xffffffff#32],
    hfull, hmod.1, by rw [h7r27]; exact hmod.2.1, by rw [h7r27]; exact hmod.2.2,
    h7pc, h7sp, by rw [h7r11, h6m, h5m, h4m, h3m, h2m, h1m],
    h7r12.trans (h6r12.trans (h5r12.trans (h4r12.trans (h3r12.trans (h2r12.trans h1r12))))),
    h7f0,
    ⟨h7f.1.trans (h6f.1.trans (h5f.1.trans (h4f.2.1.trans (h3f.1.trans (h2f.1.trans h1f.1))))),
     h7f.2.1.trans (h6f.2.1.trans (h5f.2.1.trans (h4f.2.2.1.trans (h3f.2.1.trans
       (h2f.2.1.trans h1f.2.1))))),
     h7f.2.2.trans (h6f.2.2.trans (h5f.2.2.trans (h4f.2.2.2.trans (h3f.2.2.trans
       (h2f.2.2.trans h1f.2.2)))))⟩,
    h7m.trans (h6m.trans (h5m.trans (h4m.trans (h3m.trans (h2m.trans h1m)))))⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
